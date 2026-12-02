//! `Sim` Boolean / RTL / Cello DNA / MCSP Synthesis Engine:
//! - Coupled Parallel Tempering (`R = 8` replicas) with Metropolis-Hastings replica exchange
//! - Rissanen Two-Part MDL (`L(D) + L(F | D)`) vs. Single-Part Tree Formula MDL (`fanout = 1`)
//! - Instantaneous 64-bit / 256-bit / 1024-bit Truth-Table Logical Equivalence Checking (`LEC`)
//! - Equivalence-Preserving Move Portfolio:
//!   1. Multi-topology `k = 3` cut resynthesis (`TOP_K` diverse realizations + uphill tunneling)
//!   2. Equational Boolean / De Morgan / NOR / Carry-XOR / MUX rewrites
//!   3. Cross-cone `LEC` dictionary wire-sharing & algebraic division
//!   4. General Conditioned Ashenhurst (`<= 2` cols) & 2-Wire Curtis (`<= 4` cols) chart decomposition
//!   5. `GF(2)` Multiplicative-Complexity (`AND` dictionary + `F2SpanBasis` + Boyar-Peralta shared XORs)

use crate::circuit::{GateOp, Netlist};
use crate::greedy_cut::{
    enumerate_3cuts, eval_cut_u8, is_in_transitive_fanout, replace_node_in_netlist, CutLibrary,
};
use crate::mdl::{MdlMode, MdlObjective, SynthesisBasis};
use crate::rng::{FxHashMap, Rng};
use crate::tt::{F2SpanBasis, TruthTable};

#[derive(Clone, Debug)]
pub struct SimSynthConfig {
    pub replicas: usize,
    pub t_min: f64,
    pub t_max: f64,
    pub steps: usize,
    pub swap_interval: usize,
    pub seed: u64,
}

impl Default for SimSynthConfig {
    fn default() -> Self {
        Self {
            replicas: 8,
            t_min: 0.08,
            t_max: 6.0,
            steps: 2400,
            swap_interval: 20,
            seed: 20261202,
        }
    }
}

#[derive(Clone, Debug)]
pub struct SimSynthResult {
    pub best_net: Netlist,
    pub accepted_moves: usize,
    pub uphill_accepted: usize,
    pub replica_swaps: usize,
}

pub fn run_sim_synthesis(
    initial: &Netlist,
    lib: &CutLibrary,
    expected_tts: &[TruthTable],
    cfg: &SimSynthConfig,
) -> SimSynthResult {
    let obj = lib.objective;
    let is_formula = matches!(obj.mode, MdlMode::SinglePartFormula);
    let lec_merge = !is_formula;

    let seed_net = initial.compact(lec_merge, is_formula);
    assert!(seed_net.verify_lec(expected_tts), "Initial circuit failed LEC!");

    let mut best_net = seed_net.clone();
    let mut best_energy = obj.energy(&best_net);

    // Geometric temperature ladder across R = 8 coupled replicas
    let r_count = cfg.replicas.max(2);
    let temps: Vec<f64> = (0..r_count)
        .map(|r| {
            let frac = (r as f64) / ((r_count - 1) as f64);
            cfg.t_min * (cfg.t_max / cfg.t_min).powf(frac)
        })
        .collect();

    let mut states: Vec<Netlist> = vec![seed_net; r_count];
    let mut energies: Vec<f64> = vec![best_energy; r_count];
    let mut rng = Rng::new(cfg.seed);

    let mut accepted_moves = 0usize;
    let mut uphill_accepted = 0usize;
    let mut replica_swaps = 0usize;

    // For CryptoMC (or small-input multi-output XOR-capable circuits), also run GF(2) bilinear PT
    if matches!(obj.basis, SynthesisBasis::CryptoMC) && !is_formula && initial.num_vars <= 6 {
        if let Some(mc_net) = anneal_crypto_mc(initial, expected_tts, cfg.seed ^ 0xA5A5_5A5A) {
            if mc_net.verify_lec(expected_tts) {
                let mc_e = obj.energy(&mc_net);
                if mc_e < best_energy {
                    best_energy = mc_e;
                    best_net = mc_net.clone();
                }
                // Inject into half the replicas to polish XOR sharing & depth
                for r in 0..(r_count / 2) {
                    states[r] = mc_net.clone();
                    energies[r] = mc_e;
                }
            }
        }
    }

    let total_iters = cfg.steps / r_count;
    for iter in 0..total_iters {
        for r in 0..r_count {
            let temp = temps[r];
            if let Some(cand) = propose_move(&states[r], lib, expected_tts, temp, &mut rng) {
                if !cand.verify_lec(expected_tts) {
                    continue;
                }
                let cand_e = obj.energy(&cand);
                let delta = cand_e - energies[r];
                let accept = if delta <= 1e-12 {
                    true
                } else {
                    rng.next_f64() < (-delta / temp).exp()
                };
                if accept {
                    if delta > 1e-6 {
                        uphill_accepted += 1;
                    }
                    accepted_moves += 1;
                    states[r] = cand;
                    energies[r] = cand_e;
                    if cand_e < best_energy - 1e-9 {
                        best_energy = cand_e;
                        best_net = states[r].clone();
                    }
                }
            }
        }

        // Coupled Parallel Tempering Replica Exchange
        if (iter + 1) % cfg.swap_interval == 0 {
            let parity = ((iter + 1) / cfg.swap_interval) & 1;
            let mut r = parity;
            while r + 1 < r_count {
                let beta_lo = 1.0 / temps[r];
                let beta_hi = 1.0 / temps[r + 1];
                let log_p = (beta_lo - beta_hi) * (energies[r] - energies[r + 1]);
                if log_p >= 0.0 || rng.next_f64() < log_p.exp() {
                    states.swap(r, r + 1);
                    energies.swap(r, r + 1);
                    replica_swaps += 1;
                }
                r += 2;
            }

            // Re-seed hottest or stagnant cold replica occasionally with best_net if drifted too far
            if energies[0] > best_energy + 6.0 {
                states[0] = best_net.clone();
                energies[0] = best_energy;
            }
        }
    }

    // Final cold deterministic polish pass on `best_net` using exact global energy (including cross-cone LEC sharing!)
    best_net = cold_global_polish(&best_net, lib, expected_tts);

    if is_formula {
        best_net = best_net.unroll_to_tree_formula();
    } else {
        best_net = best_net.compact(true, false);
    }
    assert!(
        best_net.verify_lec(expected_tts),
        "Final Sim circuit failed LEC!"
    );

    SimSynthResult {
        best_net,
        accepted_moves,
        uphill_accepted,
        replica_swaps,
    }
}

/// Cold zero-temperature valley polish over `best_net` using global `LEC` deduplication.
fn cold_global_polish(net: &Netlist, lib: &CutLibrary, expected_tts: &[TruthTable]) -> Netlist {
    let obj = lib.objective;
    let is_formula = matches!(obj.mode, MdlMode::SinglePartFormula);
    let lec_merge = !is_formula;

    let mut cur = net.compact(lec_merge, is_formula);
    let mut cur_e = obj.energy(&cur);

    for _pass in 0..24 {
        let mut improved = false;
        let live = cur.live_nodes();

        // 1. Check 1-gate cross-cone dictionary syntheses
        if !is_formula {
            if let Some(shrunk) = try_one_gate_dictionary_hit(&cur, &obj, expected_tts) {
                let e = obj.energy(&shrunk);
                if e < cur_e - 1e-6 {
                    cur = shrunk;
                    cur_e = e;
                    continue;
                }
            }
        }

        // 2. Check all `TOP_K` 3-cut candidates under full global multi-output energy!
        let cuts = enumerate_3cuts(&cur, 14);
        'node_loop: for &u in &live {
            if u >= cur.nodes.len() || !cur.nodes[u].is_gate() || u >= cuts.len() {
                continue;
            }
            for cut in &cuts[u] {
                if cut.len == 1 && cut.leaves[0] == u {
                    continue;
                }
                if cut
                    .as_slice()
                    .iter()
                    .any(|&leaf| is_in_transitive_fanout(&cur, u, leaf))
                {
                    continue;
                }
                let f_u8 = eval_cut_u8(&cur, u, cut);
                for cand_dag in &lib.table[f_u8 as usize] {
                    let mut trial = cur.clone();
                    let drv = cand_dag.instantiate(&mut trial, cut.as_slice(), is_formula);
                    if is_in_transitive_fanout(&trial, u, drv) {
                        continue;
                    }
                    let next = replace_node_in_netlist(&trial, u, drv, lec_merge, is_formula);
                    if !next.verify_lec(expected_tts) {
                        continue;
                    }
                    let e = obj.energy(&next);
                    if e < cur_e - 1e-6 {
                        cur = next;
                        cur_e = e;
                        improved = true;
                        break 'node_loop;
                    }
                }
            }
        }

        if !improved {
            break;
        }
    }
    cur
}

fn propose_move(
    net: &Netlist,
    lib: &CutLibrary,
    expected_tts: &[TruthTable],
    temp: f64,
    rng: &mut Rng,
) -> Option<Netlist> {
    let obj = lib.objective;
    let is_formula = matches!(obj.mode, MdlMode::SinglePartFormula);
    let roll = rng.next_f64();

    if roll < 0.34 {
        propose_cut_variant(net, lib, is_formula, temp, rng)
    } else if roll < 0.60 {
        propose_equational_rewrite(net, &obj, is_formula, rng)
    } else if roll < 0.84 {
        propose_chart_decomposition(net, lib, is_formula, rng)
    } else if !is_formula {
        propose_dictionary_sharing(net, lib, expected_tts, rng)
    } else {
        propose_cut_variant(net, lib, is_formula, temp, rng)
    }
}

/// Move 1: Sample a live gate `u`, a random `3`-feasible cut `C`, and one of `CutLibrary`'s
/// diverse realizations (weighted by temperature).
fn propose_cut_variant(
    net: &Netlist,
    lib: &CutLibrary,
    is_formula: bool,
    temp: f64,
    rng: &mut Rng,
) -> Option<Netlist> {
    let live: Vec<usize> = net
        .live_nodes()
        .into_iter()
        .filter(|&u| net.nodes[u].is_gate())
        .collect();
    if live.is_empty() {
        return None;
    }
    let u = live[rng.gen_range(live.len())];
    let cuts = enumerate_3cuts(net, 12);
    if u >= cuts.len() || cuts[u].len() <= 1 {
        return None;
    }
    let cut_idx = 1 + rng.gen_range(cuts[u].len() - 1);
    let cut = &cuts[u][cut_idx];
    if cut
        .as_slice()
        .iter()
        .any(|&leaf| is_in_transitive_fanout(net, u, leaf))
    {
        return None;
    }

    let f_u8 = eval_cut_u8(net, u, cut);
    let cands = &lib.table[f_u8 as usize];
    if cands.is_empty() {
        return None;
    }
    let idx = if temp < 0.25 || cands.len() == 1 {
        if cands.len() > 1 && rng.gen_bool(0.35) {
            1
        } else {
            0
        }
    } else {
        rng.gen_range(cands.len())
    };

    let mut trial = net.clone();
    let new_drv = cands[idx].instantiate(&mut trial, cut.as_slice(), is_formula);
    if is_in_transitive_fanout(&trial, u, new_drv) {
        return None;
    }
    Some(replace_node_in_netlist(
        &trial,
        u,
        new_drv,
        !is_formula,
        is_formula,
    ))
}

/// Move 2: Equational Boolean, De Morgan, NOR-absorption, Carry-XOR, and MUX rewrites.
fn propose_equational_rewrite(
    net: &Netlist,
    obj: &MdlObjective,
    is_formula: bool,
    rng: &mut Rng,
) -> Option<Netlist> {
    let live: Vec<usize> = net
        .live_nodes()
        .into_iter()
        .filter(|&u| net.nodes[u].is_gate())
        .collect();
    if live.is_empty() {
        return None;
    }
    let u = live[rng.gen_range(live.len())];
    let mut trial = net.clone();

    let add = |t: &mut Netlist, op: GateOp| -> usize {
        if is_formula {
            t.add_gate_raw(op)
        } else {
            t.add_gate(op)
        }
    };

    let new_drv: Option<usize> = match net.nodes[u] {
        GateOp::Nor2(a, b) => {
            // 1) NOR absorption bridge: nor(a, not(b)) <-> nor(a, nor(a, b))
            let mut opts = Vec::new();
            if let GateOp::Not(x) = net.nodes[b] {
                let w = add(&mut trial, GateOp::Nor2(a, x));
                opts.push(add(&mut trial, GateOp::Nor2(a, w)));
            }
            if let GateOp::Not(x) = net.nodes[a] {
                let w = add(&mut trial, GateOp::Nor2(b, x));
                opts.push(add(&mut trial, GateOp::Nor2(b, w)));
            }
            if let GateOp::Nor2(x, y) = net.nodes[b] {
                if x == a {
                    let ny = add(&mut trial, GateOp::Not(y));
                    opts.push(add(&mut trial, GateOp::Nor2(a, ny)));
                } else if y == a {
                    let nx = add(&mut trial, GateOp::Not(x));
                    opts.push(add(&mut trial, GateOp::Nor2(a, nx)));
                }
            }
            if let GateOp::Nor2(x, y) = net.nodes[a] {
                if x == b {
                    let ny = add(&mut trial, GateOp::Not(y));
                    opts.push(add(&mut trial, GateOp::Nor2(b, ny)));
                } else if y == b {
                    let nx = add(&mut trial, GateOp::Not(x));
                    opts.push(add(&mut trial, GateOp::Nor2(b, nx)));
                }
            }
            // 2) NOR distributivity: nor(nor(a, c), nor(b, c)) == c | (a & b)
            if let (GateOp::Nor2(x1, y1), GateOp::Nor2(x2, y2)) = (net.nodes[a], net.nodes[b]) {
                let shared = if x1 == x2 {
                    Some((x1, y1, y2))
                } else if x1 == y2 {
                    Some((x1, y1, x2))
                } else if y1 == x2 {
                    Some((y1, x1, y2))
                } else if y1 == y2 {
                    Some((y1, x1, x2))
                } else {
                    None
                };
                if let Some((c, p, q)) = shared {
                    let np = add(&mut trial, GateOp::Not(p));
                    let nq = add(&mut trial, GateOp::Not(q));
                    let pq = add(&mut trial, GateOp::Nor2(np, nq));
                    let nor_c_pq = add(&mut trial, GateOp::Nor2(c, pq));
                    opts.push(add(&mut trial, GateOp::Not(nor_c_pq)));
                }
            }
            if opts.is_empty() {
                None
            } else {
                Some(opts[rng.gen_range(opts.len())])
            }
        }
        GateOp::And2(a, b) => {
            let mut opts = Vec::new();
            // Associativity: (x & y) & b -> x & (y & b), y & (x & b)
            if let GateOp::And2(x, y) = net.nodes[a] {
                let yb = add(&mut trial, GateOp::And2(y, b));
                opts.push(add(&mut trial, GateOp::And2(x, yb)));
                let xb = add(&mut trial, GateOp::And2(x, b));
                opts.push(add(&mut trial, GateOp::And2(y, xb)));
            }
            if let GateOp::And2(x, y) = net.nodes[b] {
                let ax = add(&mut trial, GateOp::And2(a, x));
                opts.push(add(&mut trial, GateOp::And2(ax, y)));
                let ay = add(&mut trial, GateOp::And2(a, y));
                opts.push(add(&mut trial, GateOp::And2(ay, x)));
            }
            // Distributivity over OR or XOR
            if obj.allows_op(&GateOp::Or2(0, 0)) {
                if let GateOp::Or2(x, y) = net.nodes[b] {
                    let ax = add(&mut trial, GateOp::And2(a, x));
                    let ay = add(&mut trial, GateOp::And2(a, y));
                    opts.push(add(&mut trial, GateOp::Or2(ax, ay)));
                }
                if let GateOp::Or2(x, y) = net.nodes[a] {
                    let bx = add(&mut trial, GateOp::And2(b, x));
                    let by = add(&mut trial, GateOp::And2(b, y));
                    opts.push(add(&mut trial, GateOp::Or2(bx, by)));
                }
                // De Morgan: a & b -> ~(~a | ~b)
                if rng.gen_bool(0.25) {
                    let na = add(&mut trial, GateOp::Not(a));
                    let nb = add(&mut trial, GateOp::Not(b));
                    let o = add(&mut trial, GateOp::Or2(na, nb));
                    opts.push(add(&mut trial, GateOp::Not(o)));
                }
            }
            if obj.allows_op(&GateOp::Xor2(0, 0)) {
                if let GateOp::Xor2(x, y) = net.nodes[b] {
                    let ax = add(&mut trial, GateOp::And2(a, x));
                    let ay = add(&mut trial, GateOp::And2(a, y));
                    opts.push(add(&mut trial, GateOp::Xor2(ax, ay)));
                }
                if let GateOp::Xor2(x, y) = net.nodes[a] {
                    let bx = add(&mut trial, GateOp::And2(b, x));
                    let by = add(&mut trial, GateOp::And2(b, y));
                    opts.push(add(&mut trial, GateOp::Xor2(bx, by)));
                }
                // (x | y) & ~(x & y) -> x ^ y
                if let (GateOp::Or2(x1, y1), GateOp::Not(inner)) = (net.nodes[a], net.nodes[b]) {
                    if net.nodes[inner] == GateOp::And2(x1, y1).canonicalize() {
                        opts.push(add(&mut trial, GateOp::Xor2(x1, y1)));
                    }
                }
            }
            if opts.is_empty() {
                None
            } else {
                Some(opts[rng.gen_range(opts.len())])
            }
        }
        GateOp::Or2(a, b) => {
            let mut opts = Vec::new();
            // Associativity
            if let GateOp::Or2(x, y) = net.nodes[a] {
                let yb = add(&mut trial, GateOp::Or2(y, b));
                opts.push(add(&mut trial, GateOp::Or2(x, yb)));
                let xb = add(&mut trial, GateOp::Or2(x, b));
                opts.push(add(&mut trial, GateOp::Or2(y, xb)));
            }
            if let GateOp::Or2(x, y) = net.nodes[b] {
                let ax = add(&mut trial, GateOp::Or2(a, x));
                opts.push(add(&mut trial, GateOp::Or2(ax, y)));
            }
            // Factor common AND: (c & p) | (c & q) -> c & (p | q)
            if let (GateOp::And2(x1, y1), GateOp::And2(x2, y2)) = (net.nodes[a], net.nodes[b]) {
                let shared = if x1 == x2 {
                    Some((x1, y1, y2))
                } else if x1 == y2 {
                    Some((x1, y1, x2))
                } else if y1 == x2 {
                    Some((y1, x1, y2))
                } else if y1 == y2 {
                    Some((y1, x1, x2))
                } else {
                    None
                };
                if let Some((c, p, q)) = shared {
                    let pq = add(&mut trial, GateOp::Or2(p, q));
                    opts.push(add(&mut trial, GateOp::And2(c, pq)));
                }
                // Full-Adder Carry bridge: (x & y) | (c & (x | y)) <-> (x & y) | (c & (x ^ y))
                if obj.allows_op(&GateOp::Xor2(0, 0)) {
                    for (and_pair, other_pair) in [((x1, y1), (x2, y2)), ((x2, y2), (x1, y1))] {
                        let (px, py) = and_pair;
                        let (ox, oy) = other_pair;
                        if net.nodes[oy] == GateOp::Or2(px, py).canonicalize() {
                            let xxy = add(&mut trial, GateOp::Xor2(px, py));
                            let cx = add(&mut trial, GateOp::And2(ox, xxy));
                            let xy = add(&mut trial, GateOp::And2(px, py));
                            opts.push(add(&mut trial, GateOp::Or2(xy, cx)));
                        } else if net.nodes[ox] == GateOp::Or2(px, py).canonicalize() {
                            let xxy = add(&mut trial, GateOp::Xor2(px, py));
                            let cx = add(&mut trial, GateOp::And2(oy, xxy));
                            let xy = add(&mut trial, GateOp::And2(px, py));
                            opts.push(add(&mut trial, GateOp::Or2(xy, cx)));
                        }
                    }
                }
            }
            if opts.is_empty() {
                None
            } else {
                Some(opts[rng.gen_range(opts.len())])
            }
        }
        GateOp::Xor2(a, b) => {
            let mut opts = Vec::new();
            // Associativity
            if let GateOp::Xor2(x, y) = net.nodes[a] {
                let yb = add(&mut trial, GateOp::Xor2(y, b));
                opts.push(add(&mut trial, GateOp::Xor2(x, yb)));
                let xb = add(&mut trial, GateOp::Xor2(x, b));
                opts.push(add(&mut trial, GateOp::Xor2(y, xb)));
            }
            if let GateOp::Xor2(x, y) = net.nodes[b] {
                let ax = add(&mut trial, GateOp::Xor2(a, x));
                opts.push(add(&mut trial, GateOp::Xor2(ax, y)));
            }
            // Factor common AND over XOR + Bilinear Karatsuba identity:
            // (p & q) ^ (r & s) == ((p ^ r) & (q ^ s)) ^ (p & s) ^ (r & q)
            if let (GateOp::And2(x1, y1), GateOp::And2(x2, y2)) = (net.nodes[a], net.nodes[b]) {
                let shared = if x1 == x2 {
                    Some((x1, y1, y2))
                } else if x1 == y2 {
                    Some((x1, y1, x2))
                } else if y1 == x2 {
                    Some((y1, x1, y2))
                } else if y1 == y2 {
                    Some((y1, x1, x2))
                } else {
                    None
                };
                if let Some((c, p, q)) = shared {
                    let pq = add(&mut trial, GateOp::Xor2(p, q));
                    opts.push(add(&mut trial, GateOp::And2(c, pq)));
                } else if !is_formula {
                    let pr = add(&mut trial, GateOp::Xor2(x1, x2));
                    let qs = add(&mut trial, GateOp::Xor2(y1, y2));
                    let mid = add(&mut trial, GateOp::And2(pr, qs));
                    let ps = add(&mut trial, GateOp::And2(x1, y2));
                    let rq = add(&mut trial, GateOp::And2(x2, y1));
                    let t1 = add(&mut trial, GateOp::Xor2(mid, ps));
                    opts.push(add(&mut trial, GateOp::Xor2(t1, rq)));
                }
            }
            if opts.is_empty() {
                None
            } else {
                Some(opts[rng.gen_range(opts.len())])
            }
        }
        GateOp::Mux2(s, a, b) => {
            let mut opts = Vec::new();
            // mux(s, a, b) -> b ^ (s & (a ^ b)) or (s & a) | (~s & b)
            if obj.allows_op(&GateOp::Xor2(0, 0)) {
                let ab = add(&mut trial, GateOp::Xor2(a, b));
                let sab = add(&mut trial, GateOp::And2(s, ab));
                opts.push(add(&mut trial, GateOp::Xor2(b, sab)));
            }
            if obj.allows_op(&GateOp::Or2(0, 0)) {
                let ns = add(&mut trial, GateOp::Not(s));
                let sa = add(&mut trial, GateOp::And2(s, a));
                let nsb = add(&mut trial, GateOp::And2(ns, b));
                opts.push(add(&mut trial, GateOp::Or2(sa, nsb)));
            }
            if opts.is_empty() {
                None
            } else {
                Some(opts[rng.gen_range(opts.len())])
            }
        }
        GateOp::Not(a) => match net.nodes[a] {
            GateOp::And2(x, y) if obj.allows_op(&GateOp::Or2(0, 0)) => {
                let nx = add(&mut trial, GateOp::Not(x));
                let ny = add(&mut trial, GateOp::Not(y));
                Some(add(&mut trial, GateOp::Or2(nx, ny)))
            }
            GateOp::Or2(x, y) if obj.allows_op(&GateOp::And2(0, 0)) => {
                let nx = add(&mut trial, GateOp::Not(x));
                let ny = add(&mut trial, GateOp::Not(y));
                Some(add(&mut trial, GateOp::And2(nx, ny)))
            }
            _ => None,
        },
        _ => None,
    };

    let drv = new_drv?;
    if is_in_transitive_fanout(&trial, u, drv) {
        return None;
    }
    Some(replace_node_in_netlist(
        &trial,
        u,
        drv,
        !is_formula,
        is_formula,
    ))
}

/// Move 3: General Switching-Theory Chart Decomposition (Conditioned 1-Wire Ashenhurst
/// with `<= 2` distinct column functions + Disjoint 2-Wire Curtis with `<= 4` distinct column functions).
fn propose_chart_decomposition(
    net: &Netlist,
    lib: &CutLibrary,
    is_formula: bool,
    rng: &mut Rng,
) -> Option<Netlist> {
    let candidates: Vec<usize> = net
        .live_nodes()
        .into_iter()
        .filter(|&u| net.nodes[u].is_gate() && net.tts[u].support_mask().count_ones() >= 3)
        .collect();
    if candidates.is_empty() {
        return None;
    }

    // Prefer higher-support cones for decomposition
    let u = candidates[rng.gen_range(candidates.len())];
    let f_tt = net.tts[u];
    let sup_mask = f_tt.support_mask();
    let mut vars: Vec<u8> = (0..net.num_vars)
        .filter(|&v| ((sup_mask >> v) & 1) == 1)
        .collect();
    if vars.len() < 3 {
        return None;
    }
    rng.shuffle(&mut vars);

    // Choose shared conditioning set Z of size 0, 1, or 2 (0 always for formula mode unless small)
    let z_len = if is_formula {
        0
    } else if vars.len() >= 6 && rng.gen_bool(0.65) {
        2.min(vars.len() - 3)
    } else if vars.len() >= 5 && rng.gen_bool(0.35) {
        1
    } else {
        0
    };

    let z_vars = &vars[..z_len];
    let rem = &vars[z_len..];
    if rem.len() < 3 {
        return None;
    }

    // Split `rem` into free set A (size 1..=3) and bound set B (size >= 2)
    let a_max = 3.min(rem.len() - 2);
    let a_min = if z_len > 0 { 1 } else { 1 };
    let a_len = a_min + rng.gen_range(a_max - a_min + 1);
    let a_vars = &rem[..a_len];
    let b_vars = &rem[a_len..];

    if z_len + a_len + 1 > 5 || b_vars.len() < 2 {
        return None;
    }

    // Inspect chart columns across all assignments to Z:
    // Each column is the sub-truth-table on `a_vars` (`<= 8` bits -> fits in `u8`!).
    let num_z = 1usize << z_vars.len();
    let num_a = 1usize << a_vars.len();
    let num_b = 1usize << b_vars.len();

    let eval_point = |z_idx: usize, a_idx: usize, b_idx: usize| -> bool {
        let mut full_idx = 0usize;
        for (k, &v) in z_vars.iter().enumerate() {
            if ((z_idx >> k) & 1) == 1 {
                full_idx |= 1usize << (v as usize);
            }
        }
        for (k, &v) in a_vars.iter().enumerate() {
            if ((a_idx >> k) & 1) == 1 {
                full_idx |= 1usize << (v as usize);
            }
        }
        for (k, &v) in b_vars.iter().enumerate() {
            if ((b_idx >> k) & 1) == 1 {
                full_idx |= 1usize << (v as usize);
            }
        }
        f_tt.eval(full_idx)
    };

    // Case 1: Conditioned 1-Wire Ashenhurst (`<= 2` distinct columns per `z`!)
    let mut all_le_2 = true;
    let mut z_cols: Vec<Vec<u8>> = Vec::with_capacity(num_z);
    let mut col_idx_map: Vec<Vec<u8>> = Vec::with_capacity(num_z);

    for z_idx in 0..num_z {
        let mut uniq: Vec<u8> = Vec::with_capacity(4);
        let mut b_class: Vec<u8> = Vec::with_capacity(num_b);
        for b_idx in 0..num_b {
            let mut col = 0u8;
            for a_idx in 0..num_a {
                if eval_point(z_idx, a_idx, b_idx) {
                    col |= 1u8 << a_idx;
                }
            }
            if let Some(pos) = uniq.iter().position(|&c| c == col) {
                b_class.push(pos as u8);
            } else {
                let pos = uniq.len();
                uniq.push(col);
                b_class.push(pos as u8);
                if uniq.len() > 2 && z_len > 0 {
                    all_le_2 = false;
                    break;
                }
            }
        }
        if uniq.len() > 2 {
            all_le_2 = false;
        }
        z_cols.push(uniq);
        col_idx_map.push(b_class);
        if !all_le_2 && z_len > 0 {
            break;
        }
    }

    if all_le_2 {
        // Random polarity choice per z so active-low NOR wires are explored naturally!
        let mut flip_mask = 0u8;
        for z_idx in 0..num_z {
            if rng.gen_bool(0.5) {
                flip_mask |= 1u8 << z_idx;
            }
        }

        // Build `h` on `hb_vars = [z_vars, b_vars]`
        let mut hb_vars: Vec<u8> = Vec::with_capacity(z_vars.len() + b_vars.len());
        hb_vars.extend_from_slice(z_vars);
        hb_vars.extend_from_slice(b_vars);

        let h_local_tt = TruthTable::from_fn(hb_vars.len() as u8, |hb_idx| {
            let z_idx = hb_idx & ((1usize << z_vars.len()) - 1);
            let b_idx = hb_idx >> z_vars.len();
            let raw = col_idx_map[z_idx][b_idx] == 1;
            if ((flip_mask >> z_idx) & 1) == 1 {
                !raw
            } else {
                raw
            }
        });

        // Build `G` on `ga_vars = [z_vars, a_vars, h_wire]`
        let g_arity = z_vars.len() + a_vars.len() + 1;
        let g_local_tt = TruthTable::from_fn(g_arity as u8, |ga_idx| {
            let z_idx = ga_idx & ((1usize << z_vars.len()) - 1);
            let a_idx = (ga_idx >> z_vars.len()) & ((1usize << a_vars.len()) - 1);
            let h_bit = (ga_idx >> (z_vars.len() + a_vars.len())) & 1;
            let flipped = ((flip_mask >> z_idx) & 1) == 1;
            let cls = if flipped { 1 - h_bit } else { h_bit };
            let col = if cls < z_cols[z_idx].len() {
                z_cols[z_idx][cls]
            } else {
                z_cols[z_idx][0]
            };
            ((col >> a_idx) & 1) == 1
        });

        let mut trial = net.clone();
        let hb_leaves: Vec<usize> = hb_vars.iter().map(|&v| trial.input_id(v as usize)).collect();
        let h_id = synthesize_local_function(&mut trial, &h_local_tt, &hb_leaves, lib, is_formula, rng);

        let mut ga_leaves: Vec<usize> = Vec::with_capacity(g_arity);
        for &v in z_vars {
            ga_leaves.push(trial.input_id(v as usize));
        }
        for &v in a_vars {
            ga_leaves.push(trial.input_id(v as usize));
        }
        ga_leaves.push(h_id);

        let g_id = synthesize_local_function(&mut trial, &g_local_tt, &ga_leaves, lib, is_formula, rng);
        if is_in_transitive_fanout(&trial, u, g_id) {
            return None;
        }
        return Some(replace_node_in_netlist(
            &trial,
            u,
            g_id,
            !is_formula,
            is_formula,
        ));
    }

    // Case 2: Disjoint 2-Wire Curtis Decomposition (`z_len == 0`, `3` or `4` distinct columns on `b_vars`!)
    if z_len == 0 && !is_formula && z_cols[0].len() <= 4 && b_vars.len() >= 3 && a_vars.len() <= 3 {
        let uniq = &z_cols[0];
        let b_class = &col_idx_map[0];

        // Sample one of the 24 bijective 2-bit encodings `perm[0..4] \in {0,1,2,3}`!
        let mut perm = [0u8, 1u8, 2u8, 3u8];
        rng.shuffle(&mut perm);

        let h0_tt = TruthTable::from_fn(b_vars.len() as u8, |b_idx| {
            let code = perm[b_class[b_idx] as usize];
            (code & 1) == 1
        });
        let h1_tt = TruthTable::from_fn(b_vars.len() as u8, |b_idx| {
            let code = perm[b_class[b_idx] as usize];
            ((code >> 1) & 1) == 1
        });

        let mut inv_perm = [0usize; 4];
        for c in 0..uniq.len() {
            inv_perm[perm[c] as usize] = c;
        }

        let g_arity = a_vars.len() + 2;
        let g_tt = TruthTable::from_fn(g_arity as u8, |ga_idx| {
            let a_idx = ga_idx & ((1usize << a_vars.len()) - 1);
            let h0 = (ga_idx >> a_vars.len()) & 1;
            let h1 = (ga_idx >> (a_vars.len() + 1)) & 1;
            let code = h0 | (h1 << 1);
            let cls = inv_perm[code].min(uniq.len() - 1);
            ((uniq[cls] >> a_idx) & 1) == 1
        });

        let mut trial = net.clone();
        let b_leaves: Vec<usize> = b_vars.iter().map(|&v| trial.input_id(v as usize)).collect();
        let h0_id = synthesize_local_function(&mut trial, &h0_tt, &b_leaves, lib, false, rng);
        let h1_id = synthesize_local_function(&mut trial, &h1_tt, &b_leaves, lib, false, rng);

        let mut ga_leaves: Vec<usize> = a_vars.iter().map(|&v| trial.input_id(v as usize)).collect();
        ga_leaves.push(h0_id);
        ga_leaves.push(h1_id);

        let g_id = synthesize_local_function(&mut trial, &g_tt, &ga_leaves, lib, false, rng);
        if is_in_transitive_fanout(&trial, u, g_id) {
            return None;
        }
        return Some(replace_node_in_netlist(&trial, u, g_id, true, false));
    }

    // Fallback Shannon cofactor step on a random support variable `v_split` (especially useful in Formula mode!)
    let v_split = vars[0];
    let rest_vars = &vars[1..];
    if rest_vars.len() <= 5 {
        let f0 = TruthTable::from_fn(rest_vars.len() as u8, |r_idx| {
            let mut full = 0usize;
            for (k, &rv) in rest_vars.iter().enumerate() {
                if ((r_idx >> k) & 1) == 1 {
                    full |= 1usize << (rv as usize);
                }
            }
            f_tt.eval(full)
        });
        let f1 = TruthTable::from_fn(rest_vars.len() as u8, |r_idx| {
            let mut full = 1usize << (v_split as usize);
            for (k, &rv) in rest_vars.iter().enumerate() {
                if ((r_idx >> k) & 1) == 1 {
                    full |= 1usize << (rv as usize);
                }
            }
            f_tt.eval(full)
        });
        let mut trial = net.clone();
        let r_leaves: Vec<usize> = rest_vars
            .iter()
            .map(|&v| trial.input_id(v as usize))
            .collect();
        let d0 = synthesize_local_function(&mut trial, &f0, &r_leaves, lib, is_formula, rng);
        let d1 = synthesize_local_function(&mut trial, &f1, &r_leaves, lib, is_formula, rng);
        let s_id = trial.input_id(v_split as usize);
        let mux_id = emit_basis_mux(&mut trial, &lib.objective, s_id, d1, d0, is_formula);
        if !is_in_transitive_fanout(&trial, u, mux_id) {
            return Some(replace_node_in_netlist(
                &trial,
                u,
                mux_id,
                !is_formula,
                is_formula,
            ));
        }
    }

    None
}

/// Synthesize a `k`-variable `TruthTable` (`k == leaves.len()`) over node IDs `leaves`:
/// - Uses `CutLibrary` directly when active support `<= 3`!
/// - Uses recursive Ashenhurst (if 2-column split exists) or Shannon cofactoring when `k >= 4`!
fn synthesize_local_function(
    dst: &mut Netlist,
    local_tt: &TruthTable,
    leaves: &[usize],
    lib: &CutLibrary,
    is_formula: bool,
    rng: &mut Rng,
) -> usize {
    if local_tt.is_zero() {
        return Netlist::CONST0_ID;
    }
    if local_tt.is_one() {
        return Netlist::CONST1_ID;
    }

    // Prune unused leaves first!
    let sup = local_tt.support_mask();
    let k = leaves.len();
    if (sup.count_ones() as usize) < k {
        let mut active_indices = Vec::new();
        let mut active_leaves = Vec::new();
        for i in 0..k {
            if ((sup >> i) & 1) == 1 {
                active_indices.push(i);
                active_leaves.push(leaves[i]);
            }
        }
        let proj_tt = TruthTable::from_fn(active_indices.len() as u8, |p_idx| {
            let mut orig_idx = 0usize;
            for (bit, &orig_pos) in active_indices.iter().enumerate() {
                if ((p_idx >> bit) & 1) == 1 {
                    orig_idx |= 1usize << orig_pos;
                }
            }
            local_tt.eval(orig_idx)
        });
        return synthesize_local_function(dst, &proj_tt, &active_leaves, lib, is_formula, rng);
    }

    if k == 1 {
        return if local_tt.eval(0) {
            // ~l0
            if is_formula {
                dst.add_gate_raw(GateOp::Not(leaves[0]))
            } else {
                dst.add_gate(GateOp::Not(leaves[0]))
            }
        } else {
            leaves[0]
        };
    }

    if k <= 3 {
        // Pack into `u8` truth table over `(l0=0xAA, l1=0xCC, l2=0xF0)`
        let mut u8_tt = 0u8;
        for idx3 in 0..8usize {
            let mut idx_k = 0usize;
            for bit in 0..k {
                if ((idx3 >> bit) & 1) == 1 {
                    idx_k |= 1usize << bit;
                }
            }
            if local_tt.eval(idx_k) {
                u8_tt |= 1u8 << idx3;
            }
        }
        let cands = &lib.table[u8_tt as usize];
        let pick = if cands.len() > 1 && rng.gen_bool(0.25) {
            rng.gen_range(cands.len().min(3))
        } else {
            0
        };
        return cands[pick].instantiate(dst, leaves, is_formula);
    }

    // For `k >= 4`: check if a clean 2+`k-2` Ashenhurst 1-wire decomposition exists!
    for i in 0..k {
        for j in (i + 1)..k {
            let b_pair = [i, j];
            let a_rest: Vec<usize> = (0..k).filter(|&x| x != i && x != j).collect();
            let num_a = 1usize << a_rest.len();
            if num_a > 8 {
                continue;
            }
            let mut uniq: Vec<u8> = Vec::with_capacity(4);
            let mut cls = [0u8; 4];
            for b_idx in 0..4usize {
                let mut col = 0u8;
                for a_idx in 0..num_a {
                    let mut full = 0usize;
                    if (b_idx & 1) == 1 {
                        full |= 1usize << b_pair[0];
                    }
                    if ((b_idx >> 1) & 1) == 1 {
                        full |= 1usize << b_pair[1];
                    }
                    for (ab, &apos) in a_rest.iter().enumerate() {
                        if ((a_idx >> ab) & 1) == 1 {
                            full |= 1usize << apos;
                        }
                    }
                    if local_tt.eval(full) {
                        col |= 1u8 << a_idx;
                    }
                }
                if let Some(p) = uniq.iter().position(|&c| c == col) {
                    cls[b_idx] = p as u8;
                } else {
                    cls[b_idx] = uniq.len() as u8;
                    uniq.push(col);
                }
            }
            if uniq.len() <= 2 {
                let flip = rng.gen_bool(0.5);
                let h_tt = TruthTable::from_fn(2, |b_idx| {
                    let v = cls[b_idx] == 1;
                    if flip { !v } else { v }
                });
                let h_id = synthesize_local_function(
                    dst,
                    &h_tt,
                    &[leaves[i], leaves[j]],
                    lib,
                    is_formula,
                    rng,
                );
                let g_arity = a_rest.len() + 1;
                let g_tt = TruthTable::from_fn(g_arity as u8, |ga_idx| {
                    let a_idx = ga_idx & ((1usize << a_rest.len()) - 1);
                    let h_bit = (ga_idx >> a_rest.len()) & 1;
                    let c_idx = if flip { 1 - h_bit } else { h_bit };
                    let col = uniq[c_idx.min(uniq.len() - 1)];
                    ((col >> a_idx) & 1) == 1
                });
                let mut g_leaves: Vec<usize> = a_rest.iter().map(|&p| leaves[p]).collect();
                g_leaves.push(h_id);
                return synthesize_local_function(dst, &g_tt, &g_leaves, lib, is_formula, rng);
            }
        }
    }

    // Otherwise Shannon expand on random leaf `split_pos`
    let split_pos = rng.gen_range(k);
    let rest_pos: Vec<usize> = (0..k).filter(|&p| p != split_pos).collect();
    let rest_leaves: Vec<usize> = rest_pos.iter().map(|&p| leaves[p]).collect();
    let f0 = TruthTable::from_fn(rest_pos.len() as u8, |r_idx| {
        let mut full = 0usize;
        for (bit, &pos) in rest_pos.iter().enumerate() {
            if ((r_idx >> bit) & 1) == 1 {
                full |= 1usize << pos;
            }
        }
        local_tt.eval(full)
    });
    let f1 = TruthTable::from_fn(rest_pos.len() as u8, |r_idx| {
        let mut full = 1usize << split_pos;
        for (bit, &pos) in rest_pos.iter().enumerate() {
            if ((r_idx >> bit) & 1) == 1 {
                full |= 1usize << pos;
            }
        }
        local_tt.eval(full)
    });
    let d0 = synthesize_local_function(dst, &f0, &rest_leaves, lib, is_formula, rng);
    let d1 = synthesize_local_function(dst, &f1, &rest_leaves, lib, is_formula, rng);
    emit_basis_mux(dst, &lib.objective, leaves[split_pos], d1, d0, is_formula)
}

fn emit_basis_mux(
    dst: &mut Netlist,
    obj: &MdlObjective,
    s: usize,
    when_one: usize,
    when_zero: usize,
    raw: bool,
) -> usize {
    if when_one == when_zero {
        return when_one;
    }
    let is_complementary = dst.tts[when_one] == dst.tts[when_zero].bit_not();
    let mut add = |op: GateOp| -> usize {
        if raw {
            dst.add_gate_raw(op)
        } else {
            dst.add_gate(op)
        }
    };
    match obj.basis {
        SynthesisBasis::CelloNor => {
            // (s & a) | (~s & b) == nor(nor(s, b), nor(not(s), a))
            let ns = add(GateOp::Not(s));
            let m0 = add(GateOp::Nor2(s, when_zero));
            let m1 = add(GateOp::Nor2(ns, when_one));
            add(GateOp::Nor2(m0, m1))
        }
        SynthesisBasis::DigitalAreaMux => add(GateOp::Mux2(s, when_one, when_zero)),
        SynthesisBasis::CryptoMC => {
            let diff = add(GateOp::Xor2(when_one, when_zero));
            let masked = add(GateOp::And2(s, diff));
            add(GateOp::Xor2(when_zero, masked))
        }
        SynthesisBasis::DigitalArea | SynthesisBasis::DeMorgan => {
            if when_zero == Netlist::CONST0_ID {
                add(GateOp::And2(s, when_one))
            } else if when_one == Netlist::CONST1_ID {
                add(GateOp::Or2(s, when_zero))
            } else if when_one == Netlist::CONST0_ID {
                let ns = add(GateOp::Not(s));
                add(GateOp::And2(ns, when_zero))
            } else if is_complementary && obj.allows_op(&GateOp::Xor2(0, 0)) {
                add(GateOp::Xor2(s, when_zero))
            } else {
                let ns = add(GateOp::Not(s));
                let b1 = add(GateOp::And2(s, when_one));
                let b0 = add(GateOp::And2(ns, when_zero));
                add(GateOp::Or2(b1, b0))
            }
        }
    }
}

/// Move 4: Cross-cone Dictionary Sharing (`L(D) + L(F | D)`):
/// Checks if any gate `u` can be synthesized in 1 gate from existing upstream dictionary wires,
/// or decomposed via XOR/boolean cofactoring against an existing shared wire `w`!
fn propose_dictionary_sharing(
    net: &Netlist,
    lib: &CutLibrary,
    expected_tts: &[TruthTable],
    rng: &mut Rng,
) -> Option<Netlist> {
    if rng.gen_bool(0.45) {
        if let Some(hit) = try_one_gate_dictionary_hit(net, &lib.objective, expected_tts) {
            return Some(hit);
        }
    }

    let live = net.live_nodes();
    let gates: Vec<usize> = live
        .iter()
        .copied()
        .filter(|&u| net.nodes[u].is_gate())
        .collect();
    if gates.len() < 2 {
        return None;
    }

    let u = gates[rng.gen_range(gates.len())];
    let f_tt = net.tts[u];
    let f_sup = f_tt.support_mask().count_ones();

    // Pick a candidate upstream wire `w`
    let upstream: Vec<usize> = live
        .iter()
        .copied()
        .filter(|&w| w != u && w > 1 && !is_in_transitive_fanout(net, u, w))
        .collect();
    if upstream.is_empty() {
        return None;
    }
    let w = upstream[rng.gen_range(upstream.len())];
    let w_tt = net.tts[w];

    // 1) In XOR-capable bases: check if `f ^ w` drops variable support!
    if lib.objective.allows_op(&GateOp::Xor2(0, 0)) {
        let rem_tt = f_tt.bit_xor(&w_tt);
        if rem_tt.support_mask().count_ones() < f_sup && rem_tt.support_mask().count_ones() <= 4 {
            let mut trial = net.clone();
            let all_inputs: Vec<usize> = (0..(net.num_vars as usize))
                .map(|i| trial.input_id(i))
                .collect();
            let r_id = synthesize_local_function(&mut trial, &rem_tt, &all_inputs, lib, false, rng);
            let xor_id = trial.add_gate(GateOp::Xor2(w, r_id));
            if !is_in_transitive_fanout(&trial, u, xor_id) {
                return Some(replace_node_in_netlist(&trial, u, xor_id, true, false));
            }
        }
    }

    // 2) In CelloNor: check if `nor(w, r)` == `f` (when `f & w == 0`, i.e., `w => ~f`!)
    if matches!(lib.objective.basis, SynthesisBasis::CelloNor) && f_tt.bit_and(&w_tt).is_zero() {
        // Need `r` such that on `w == 0`, `r == ~f`! Choose `r = ~f & ~w = nor(f, w)`!
        let r_tt = f_tt.bit_nor(&w_tt);
        if r_tt.support_mask().count_ones() < f_sup && r_tt.support_mask().count_ones() <= 3 {
            let mut trial = net.clone();
            let all_inputs: Vec<usize> = (0..(net.num_vars as usize))
                .map(|i| trial.input_id(i))
                .collect();
            let r_id = synthesize_local_function(&mut trial, &r_tt, &all_inputs, lib, false, rng);
            let nor_id = trial.add_gate(GateOp::Nor2(w, r_id));
            if !is_in_transitive_fanout(&trial, u, nor_id) {
                return Some(replace_node_in_netlist(&trial, u, nor_id, true, false));
            }
        }
    }

    None
}

/// Fast exact `LEC` check whether any multi-gate cone `u` equals a 1-gate combination
/// (`NOT`, `NOR2`, `AND2`, `OR2`, `XOR2`) of ALREADY-EXISTING upstream wires in `net`!
fn try_one_gate_dictionary_hit(
    net: &Netlist,
    obj: &MdlObjective,
    expected_tts: &[TruthTable],
) -> Option<Netlist> {
    let live = net.live_nodes();
    let mut tt_index: FxHashMap<TruthTable, usize> = FxHashMap::default();
    for &w in &live {
        tt_index.entry(net.tts[w]).or_insert(w);
    }

    for &u in &live {
        if !net.nodes[u].is_gate() {
            continue;
        }
        let target = net.tts[u];

        // 1. Check NOT of an existing upstream wire
        let inv_tt = target.bit_not();
        if let Some(&w) = tt_index.get(&inv_tt) {
            if net.nodes[u] != GateOp::Not(w) && !is_in_transitive_fanout(net, u, w) {
                let mut trial = net.clone();
                let nid = trial.add_gate(GateOp::Not(w));
                let cand = replace_node_in_netlist(&trial, u, nid, true, false);
                if cand.verify_lec(expected_tts) && obj.energy(&cand) < obj.energy(net) - 1e-6 {
                    return Some(cand);
                }
            }
        }

        // 2. Check 2-input gate of existing upstream wires `(w1, w2)` that strictly reduces energy
        let fanins_u = net.nodes[u].fanins();
        for (idx1, &w1) in live.iter().enumerate() {
            if w1 == u || w1 <= 1 || is_in_transitive_fanout(net, u, w1) {
                continue;
            }
            for &w2 in &live[(idx1 + 1)..] {
                if w2 == u || w2 <= 1 || is_in_transitive_fanout(net, u, w2) {
                    continue;
                }
                if (fanins_u[0] == Some(w1) && fanins_u[1] == Some(w2))
                    || (fanins_u[0] == Some(w2) && fanins_u[1] == Some(w1))
                {
                    continue;
                }
                let t1 = &net.tts[w1];
                let t2 = &net.tts[w2];

                let match_op = if matches!(obj.basis, SynthesisBasis::CelloNor) {
                    if t1.bit_nor(t2) == target {
                        Some(GateOp::Nor2(w1, w2))
                    } else {
                        None
                    }
                } else {
                    if obj.allows_op(&GateOp::Xor2(0, 0)) && t1.bit_xor(t2) == target {
                        Some(GateOp::Xor2(w1, w2))
                    } else if obj.allows_op(&GateOp::And2(0, 0)) && t1.bit_and(t2) == target {
                        Some(GateOp::And2(w1, w2))
                    } else if obj.allows_op(&GateOp::Or2(0, 0)) && t1.bit_or(t2) == target {
                        Some(GateOp::Or2(w1, w2))
                    } else {
                        None
                    }
                };

                if let Some(op) = match_op {
                    let mut trial = net.clone();
                    let nid = trial.add_gate(op);
                    let cand = replace_node_in_netlist(&trial, u, nid, true, false);
                    if cand.verify_lec(expected_tts) && obj.energy(&cand) < obj.energy(net) - 1e-6 {
                        return Some(cand);
                    }
                }
            }
        }
    }
    None
}

// =========================================================================================
// Move 5: Cryptographic Multiplicative-Complexity (`{AND(10), XOR(1), NOT(1)}`)
// Coupled Parallel Tempering over Nonlinear `AND` Dictionary + `GF(2)` Span + Shared XORCSE
// =========================================================================================

#[derive(Clone)]
struct McReplica {
    // Each AND gate `k` (`0..num_ands`) has two linear combination bitmasks `(u_mask, v_mask)`
    // over `{1 (bit 0), x_0..x_{n-1} (bits 1..=n), g_0..g_{k-1} (bits n+1..n+1+k)}`.
    ands: Vec<(u32, u32)>,
    energy: f64,
}

/// Fast exact orthogonal ANF nonlinear subspace distance over `GF(2)` (`n <= 6`, `k_ands <= 7`).
/// Returns `0` IF AND ONLY IF all target truth tables lie 100% in `span(1, x_0..x_{n-1}, g_0..g_{k-1})`!
#[inline]
fn fast_anf_subspace_dist(
    num_vars: u8,
    base_words: &[u64],
    target_anfs: &[u64],
    ands: &[(u32, u32)],
) -> u32 {
    let n = num_vars as usize;
    let k_ands = ands.len();
    let wmask = TruthTable::word0_mask(num_vars);
    let mut wire_w = [0u64; 16];
    for (i, &bw) in base_words.iter().enumerate() {
        wire_w[i] = bw;
    }
    let mut g_anfs = [0u64; 8];
    for (k, &(um, vm)) in ands.iter().enumerate() {
        let avail = 1 + n + k;
        let mut lu = 0u64;
        let mut lv = 0u64;
        let mut u_tmp = um;
        while u_tmp != 0 {
            let b = u_tmp.trailing_zeros() as usize;
            if b < avail {
                lu ^= wire_w[b];
            }
            u_tmp &= u_tmp - 1;
        }
        let mut v_tmp = vm;
        while v_tmp != 0 {
            let b = v_tmp.trailing_zeros() as usize;
            if b < avail {
                lv ^= wire_w[b];
            }
            v_tmp &= v_tmp - 1;
        }
        let gw = (lu & lv) & wmask;
        wire_w[avail] = gw;
        let mut tt = TruthTable::zero(num_vars);
        tt.words[0] = gw;
        g_anfs[k] = tt.nonlinear_anf_u64();
    }

    let mut span = [0u64; 128];
    for (k, &ga) in g_anfs.iter().enumerate().take(k_ands) {
        let step = 1usize << k;
        for s in 0..step {
            span[s | step] = span[s] ^ ga;
        }
    }

    let span_len = 1usize << k_ands;
    let mut total_dist = 0u32;
    for &ta in target_anfs {
        let mut best = u32::MAX;
        for &sv in &span[..span_len] {
            let d = (sv ^ ta).count_ones();
            if d < best {
                best = d;
                if d == 0 {
                    break;
                }
            }
        }
        total_dist += best;
    }
    total_dist
}

fn eval_mc_state(
    num_vars: u8,
    base_tts: &[TruthTable],
    targets: &[TruthTable],
    ands: &[(u32, u32)],
) -> (u32, Vec<u64>, Vec<TruthTable>) {
    let n = num_vars as usize;
    let mut wire_tts: Vec<TruthTable> = Vec::with_capacity(1 + n + ands.len());
    wire_tts.extend_from_slice(base_tts); // [1, x0, ..., x_{n-1}]

    for (k, &(um, vm)) in ands.iter().enumerate() {
        let avail = 1 + n + k;
        let mut lu = TruthTable::zero(num_vars);
        let mut lv = TruthTable::zero(num_vars);
        for b in 0..avail {
            if ((um >> b) & 1) == 1 {
                lu = lu.bit_xor(&wire_tts[b]);
            }
            if ((vm >> b) & 1) == 1 {
                lv = lv.bit_xor(&wire_tts[b]);
            }
        }
        wire_tts.push(lu.bit_and(&lv));
    }

    let mut basis = F2SpanBasis::new(num_vars);
    for (idx, wt) in wire_tts.iter().enumerate() {
        basis.insert(*wt, idx);
    }

    let mut total_rem = 0u32;
    let mut out_masks = Vec::with_capacity(targets.len());
    for t in targets {
        let (rem, comb) = basis.reduce(*t);
        total_rem += rem.popcount();
        out_masks.push(comb);
    }
    (total_rem, out_masks, wire_tts)
}

/// Estimate / synthesize shared `XOR + NOT` count via Boyar-Peralta pair-sharing CSE!
fn estimate_linear_xor_cost(num_vars: u8, ands: &[(u32, u32)], out_masks: &[u64]) -> usize {
    let mut masks: Vec<u64> = Vec::with_capacity(ands.len() * 2 + out_masks.len());
    for &(u, v) in ands {
        masks.push((u & !1u32) as u64);
        masks.push((v & !1u32) as u64);
    }
    for &om in out_masks {
        masks.push(om & !1u64);
    }
    let _ = num_vars;

    // Count NOTs (constant `1` flips, deduplicated if exact mask + 1 reused)
    let mut inv_set: Vec<u64> = Vec::new();
    for &(u, v) in ands {
        if (u & 1) == 1 && (u & !1) != 0 && !inv_set.contains(&(u as u64)) {
            inv_set.push(u as u64);
        }
        if (v & 1) == 1 && (v & !1) != 0 && !inv_set.contains(&(v as u64)) {
            inv_set.push(v as u64);
        }
    }
    for &om in out_masks {
        if (om & 1) == 1 && (om & !1) != 0 && !inv_set.contains(&om) {
            inv_set.push(om);
        }
    }

    // Greedy pair-frequency CSE (Boyar-Peralta SLP compression)
    let mut active: Vec<u64> = masks
        .into_iter()
        .filter(|&m| m.count_ones() >= 2)
        .collect();
    active.sort_unstable();
    active.dedup();

    let mut xors = 0usize;
    let mut next_bit = 40usize;
    while next_bit < 63 {
        let mut best_pair = (0usize, 0usize, 0usize);
        for b1 in 1..next_bit {
            for b2 in (b1 + 1)..next_bit {
                let pair_mask = (1u64 << b1) | (1u64 << b2);
                let mut freq = 0usize;
                for &m in &active {
                    if (m & pair_mask) == pair_mask {
                        freq += 1;
                    }
                }
                if freq > best_pair.2 {
                    best_pair = (b1, b2, freq);
                }
            }
        }
        if best_pair.2 < 2 {
            break;
        }
        let pm = (1u64 << best_pair.0) | (1u64 << best_pair.1);
        let nb = 1u64 << next_bit;
        next_bit += 1;
        xors += 1;
        for m in &mut active {
            if (*m & pm) == pm {
                *m = (*m & !pm) | nb;
            }
        }
        active.retain(|&m| m.count_ones() >= 2);
        active.sort_unstable();
        active.dedup();
    }

    for m in active {
        xors += (m.count_ones() as usize).saturating_sub(1);
    }
    xors + inv_set.len()
}

/// Materialize an exact `rem == 0` `McReplica` into a genuine topological `Netlist`
/// using topological Boyar-Peralta shared `XOR` synthesis!
fn materialize_mc_netlist(
    template: &Netlist,
    ands: &[(u32, u32)],
    expected_tts: &[TruthTable],
) -> Option<Netlist> {
    let num_vars = template.num_vars;
    let n = num_vars as usize;
    let mut base_tts = Vec::with_capacity(1 + n);
    base_tts.push(TruthTable::one(num_vars));
    for i in 0..n {
        base_tts.push(TruthTable::var(num_vars, i as u8));
    }

    let (rem, out_masks, _) = eval_mc_state(num_vars, &base_tts, expected_tts, ands);
    if rem != 0 {
        return None;
    }

    let mut net = Netlist::new(
        &template.name,
        template.input_names.clone(),
        template.output_names.clone(),
    );

    // `basis_nodes[b]` maps basis index `b` (`0 -> Const1`, `1..=n -> Input`, `n+1.. -> g_k`) to Netlist ID
    let mut basis_nodes: Vec<usize> = Vec::with_capacity(1 + n + ands.len());
    basis_nodes.push(Netlist::CONST1_ID);
    for i in 0..n {
        basis_nodes.push(net.input_id(i));
    }

    // Track reusable XOR linear combinations `(pure_xor_mask -> node_id)` to share linear towers!
    let mut linear_pool: Vec<(u64, usize)> = Vec::new();
    for i in 0..n {
        linear_pool.push((1u64 << (1 + i), net.input_id(i)));
    }

    let build_linear = |net: &mut Netlist,
                        linear_pool: &mut Vec<(u64, usize)>,
                        full_mask: u64|
     -> usize {
        let const_flip = (full_mask & 1) == 1;
        let mut target_mask = full_mask & !1u64;
        if target_mask == 0 {
            return if const_flip {
                Netlist::CONST1_ID
            } else {
                Netlist::CONST0_ID
            };
        }

        // Greedily cover `target_mask` using largest subset matches already in `linear_pool`
        let mut terms: Vec<(u64, usize)> = Vec::new();
        while target_mask != 0 {
            let mut best_idx = None;
            let mut best_pop = 0u32;
            for (idx, &(pmask, _)) in linear_pool.iter().enumerate() {
                if (pmask & target_mask) == pmask {
                    let p = pmask.count_ones();
                    if p > best_pop {
                        best_pop = p;
                        best_idx = Some(idx);
                    }
                }
            }
            let (pmask, pid) = linear_pool[best_idx.unwrap()];
            terms.push((pmask, pid));
            target_mask &= !pmask;
        }

        let mut cur_mask = terms[0].0;
        let mut cur_id = terms[0].1;
        for &(tmask, tid) in &terms[1..] {
            cur_mask ^= tmask;
            cur_id = net.add_gate(GateOp::Xor2(cur_id, tid));
            if !linear_pool.iter().any(|&(m, _)| m == cur_mask) {
                linear_pool.push((cur_mask, cur_id));
            }
        }

        if const_flip {
            net.add_gate(GateOp::Not(cur_id))
        } else {
            cur_id
        }
    };

    // Pre-share frequent input XOR pairs (`x_i ^ x_j`) used across >= 2 masks (both AND inputs & outputs!)
    let input_bits_mask = ((1u64 << n) - 1) << 1;
    for _ in 0..6 {
        let mut best_in_pair = (0u64, 0usize, 0usize, 0usize);
        for i in 0..linear_pool.len() {
            for j in (i + 1)..linear_pool.len() {
                let m1 = linear_pool[i].0;
                let m2 = linear_pool[j].0;
                if (m1 & m2) != 0 || ((m1 | m2) & !input_bits_mask) != 0 {
                    continue;
                }
                let union = m1 | m2;
                if linear_pool.iter().any(|&(pm, _)| pm == union) {
                    continue;
                }
                let mut freq = 0usize;
                for &(um, vm) in ands {
                    if ((um as u64) & union) == union {
                        freq += 1;
                    }
                    if ((vm as u64) & union) == union {
                        freq += 1;
                    }
                }
                for &om in &out_masks {
                    if ((om & !1u64) & union) == union {
                        freq += 1;
                    }
                }
                if freq > best_in_pair.3 {
                    best_in_pair = (union, linear_pool[i].1, linear_pool[j].1, freq);
                }
            }
        }
        if best_in_pair.3 < 2 {
            break;
        }
        let nid = net.add_gate(GateOp::Xor2(best_in_pair.1, best_in_pair.2));
        linear_pool.push((best_in_pair.0, nid));
    }

    for (k, &(um, vm)) in ands.iter().enumerate() {
        let u_id = build_linear(&mut net, &mut linear_pool, um as u64);
        let v_id = build_linear(&mut net, &mut linear_pool, vm as u64);
        let g_id = net.add_gate(GateOp::And2(u_id, v_id));
        basis_nodes.push(g_id);
        let bit = 1u64 << (1 + n + k);
        linear_pool.push((bit, g_id));
    }

    // Refine shared XOR pairs across output masks before building outputs:
    // Find frequent 2-bit pairs shared by `>= 2` outputs not yet in `linear_pool`
    for _ in 0..8 {
        let mut best_pair = (0u64, 0usize, 0usize, 0usize);
        for i in 0..linear_pool.len() {
            for j in (i + 1)..linear_pool.len() {
                let m1 = linear_pool[i].0;
                let m2 = linear_pool[j].0;
                if (m1 & m2) != 0 {
                    continue;
                }
                let union = m1 | m2;
                if linear_pool.iter().any(|&(pm, _)| pm == union) {
                    continue;
                }
                let mut freq = 0usize;
                for &om in &out_masks {
                    if ((om & !1u64) & union) == union {
                        freq += 1;
                    }
                }
                if freq > best_pair.3 {
                    best_pair = (union, linear_pool[i].1, linear_pool[j].1, freq);
                }
            }
        }
        if best_pair.3 < 2 {
            break;
        }
        let nid = net.add_gate(GateOp::Xor2(best_pair.1, best_pair.2));
        linear_pool.push((best_pair.0, nid));
    }

    for &om in &out_masks {
        let oid = build_linear(&mut net, &mut linear_pool, om);
        net.outputs.push(oid);
    }

    let clean = net.compact(true, false);
    if clean.verify_lec(expected_tts) {
        Some(clean)
    } else {
        None
    }
}

/// Coupled Parallel Tempering (`R = 8` replicas) searching for minimal-`AND` + minimal-`XOR`
/// `GF(2)` algebraic circuits (`rem == 0` verified by exact `LEC`!).
fn anneal_crypto_mc(
    template: &Netlist,
    expected_tts: &[TruthTable],
    seed: u64,
) -> Option<Netlist> {
    let num_vars = template.num_vars;
    let n = num_vars as usize;
    let mut base_tts = Vec::with_capacity(1 + n);
    base_tts.push(TruthTable::one(num_vars));
    for i in 0..n {
        base_tts.push(TruthTable::var(num_vars, i as u8));
    }
    let base_words: Vec<u64> = base_tts.iter().map(|t| t.words[0]).collect();
    let target_anfs: Vec<u64> = expected_tts.iter().map(|t| t.nonlinear_anf_u64()).collect();

    let mut rng = Rng::new(seed);
    let mut best_valid: Option<(Netlist, f64)> = None;
    let obj = MdlObjective::crypto_mc();
    let mut prev_solved_ands: Option<Vec<(u32, u32)>> = None;

    // Sweep target `K` (`AND` budget) downward from 6 -> 5 -> 4!
    for &k_ands in &[6usize, 5, 4] {
        let r_count = 8usize;
        let temps: [f64; 8] = [0.15, 0.30, 0.55, 0.95, 1.55, 2.50, 4.00, 6.80];

        let make_random_ands = |rng: &mut Rng| -> Vec<(u32, u32)> {
            let mut ands = Vec::with_capacity(k_ands);
            for idx in 0..k_ands {
                let avail = 1 + n + idx;
                let b1 = 1 + rng.gen_range(avail - 1);
                let b2 = 1 + rng.gen_range(avail - 1);
                let u = (1u32 << b1) ^ if b2 != b1 && rng.gen_bool(0.45) { 1u32 << b2 } else { 0 };
                let c1 = 1 + rng.gen_range(avail - 1);
                let c2 = 1 + rng.gen_range(avail - 1);
                let v = (1u32 << c1) ^ if c2 != c1 && rng.gen_bool(0.45) { 1u32 << c2 } else { 0 };
                ands.push((u, v));
            }
            ands
        };

        let score_ands = |ands: &[(u32, u32)]| -> (u32, f64) {
            let dist = fast_anf_subspace_dist(num_vars, &base_words, &target_anfs, ands);
            if dist == 0 {
                let (rem, out_m, _) = eval_mc_state(num_vars, &base_tts, expected_tts, ands);
                if rem == 0 {
                    let xors = estimate_linear_xor_cost(num_vars, ands, &out_m);
                    // Negative bonus locks valid `LEC == 0` solutions below any `dist >= 1` state
                    // while cold replicas (`T = 0.12`) strictly optimize shared XOR count!
                    return (0, 10.0 * (k_ands as f64) - 12.0 + 0.55 * (xors as f64));
                }
            }
            let fanin_lits: usize = ands
                .iter()
                .map(|&(u, v)| (u.count_ones() + v.count_ones()) as usize)
                .sum();
            (
                dist,
                10.0 * (k_ands as f64) + 1.0 * (dist as f64) + 0.02 * (fanin_lits as f64),
            )
        };

        let restarts = if k_ands == 5 { 6usize } else { 2usize };
        let steps_per_k = match k_ands {
            6 => 14_000,
            5 => 40_000,
            _ => 10_000,
        };
        let mut found_exact_at_k = false;

        for restart in 0..restarts {
            let mut replicas: Vec<McReplica> = (0..r_count)
                .map(|r| {
                    let ands = if restart == 0 && r < 2 {
                        if let Some(ref prev) = prev_solved_ands {
                            let drop_idx = r % prev.len();
                            let mut pruned = Vec::with_capacity(k_ands);
                            for (old_i, &(u, v)) in prev.iter().enumerate() {
                                if old_i == drop_idx {
                                    continue;
                                }
                                let shift_mask = |m: u32| -> u32 {
                                    let bit_drop = 1 + n + drop_idx;
                                    let low = m & ((1u32 << bit_drop) - 1) & !1u32;
                                    let high = (m >> (bit_drop + 1)) << bit_drop;
                                    low | high
                                };
                                let avail = 1 + n + pruned.len();
                                let valid_mask = (1u32 << avail) - 2;
                                let mut nu = shift_mask(u) & valid_mask;
                                let mut nv = shift_mask(v) & valid_mask;
                                if nu == 0 {
                                    nu = 1u32 << (1 + (old_i % n));
                                }
                                if nv == 0 {
                                    nv = 1u32 << (1 + ((old_i + 1) % n));
                                }
                                pruned.push((nu, nv));
                            }
                            pruned
                        } else {
                            make_random_ands(&mut rng)
                        }
                    } else {
                        make_random_ands(&mut rng)
                    };
                    let (_, energy) = score_ands(&ands);
                    McReplica { ands, energy }
                })
                .collect();

            for step in 0..steps_per_k {
                for r in 0..r_count {
                    let temp = temps[r];
                    let mut cand_ands = replicas[r].ands.clone();
                    let g_idx = rng.gen_range(k_ands);
                    let avail = 1 + n + g_idx;

                    let roll = rng.next_f64();
                    if roll < 0.72 {
                        let bit = 1 + rng.gen_range(avail - 1);
                        if rng.gen_bool(0.5) {
                            cand_ands[g_idx].0 ^= 1u32 << bit;
                            if (cand_ands[g_idx].0 & !1u32) == 0 {
                                cand_ands[g_idx].0 = 1u32 << (1 + rng.gen_range(avail - 1));
                            }
                        } else {
                            cand_ands[g_idx].1 ^= 1u32 << bit;
                            if (cand_ands[g_idx].1 & !1u32) == 0 {
                                cand_ands[g_idx].1 = 1u32 << (1 + rng.gen_range(avail - 1));
                            }
                        }
                    } else if roll < 0.90 {
                        let b1 = 1 + rng.gen_range(avail - 1);
                        let b2 = 1 + rng.gen_range(avail - 1);
                        cand_ands[g_idx].0 ^= 1u32 << b1;
                        cand_ands[g_idx].1 ^= 1u32 << b2;
                        if (cand_ands[g_idx].0 & !1u32) == 0 {
                            cand_ands[g_idx].0 = 1u32 << b2;
                        }
                        if (cand_ands[g_idx].1 & !1u32) == 0 {
                            cand_ands[g_idx].1 = 1u32 << b1;
                        }
                    } else {
                        let b1 = 1 + rng.gen_range(avail - 1);
                        let b2 = 1 + rng.gen_range(avail - 1);
                        let c1 = 1 + rng.gen_range(avail - 1);
                        let c2 = 1 + rng.gen_range(avail - 1);
                        cand_ands[g_idx].0 = (1u32 << b1)
                            ^ if b2 != b1 && rng.gen_bool(0.5) {
                                1u32 << b2
                            } else {
                                0
                            };
                        cand_ands[g_idx].1 = (1u32 << c1)
                            ^ if c2 != c1 && rng.gen_bool(0.5) {
                                1u32 << c2
                            } else {
                                0
                            };
                    }

                    let (dist, cand_e) = score_ands(&cand_ands);
                    let delta = cand_e - replicas[r].energy;
                    if delta <= 0.0 || rng.next_f64() < (-delta / temp).exp() {
                        replicas[r].ands = cand_ands;
                        replicas[r].energy = cand_e;

                        if dist == 0 {
                            if let Some(mat) =
                                materialize_mc_netlist(template, &replicas[r].ands, expected_tts)
                            {
                                found_exact_at_k = true;
                                prev_solved_ands = Some(replicas[r].ands.clone());
                                let true_e = obj.energy(&mat);
                                if best_valid.as_ref().map(|x| true_e < x.1).unwrap_or(true) {
                                    best_valid = Some((mat, true_e));
                                }
                            }
                        }
                    }
                }

                if (step + 1) % 25 == 0 {
                    let parity = ((step + 1) / 25) & 1;
                    let mut r = parity;
                    while r + 1 < r_count {
                        let log_p = (1.0 / temps[r] - 1.0 / temps[r + 1])
                            * (replicas[r].energy - replicas[r + 1].energy);
                        if log_p >= 0.0 || rng.next_f64() < log_p.exp() {
                            replicas.swap(r, r + 1);
                        }
                        r += 2;
                    }
                }
            }

            if found_exact_at_k && k_ands == 6 {
                break;
            }
        }

        if !found_exact_at_k && k_ands <= 5 {
            break;
        }
    }

    best_valid.map(|x| x.0)
}
