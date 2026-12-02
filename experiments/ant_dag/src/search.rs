//! Search Algorithms over Exponent-Pair DAGs (`ExpDag`):
//! 1. Deterministic Greedy Baselines (`1-step strict`, `1-step plateau`, `2-step lookahead`)
//! 2. **Directed `Sim` Coupled Parallel Tempering** (`R = 8` replicas, Rissanen Two-Part MDL energy
//!    `E(G) = \theta(G) + \lambda_MDL * L_DAG(G)`, reconvergent diamond `Conv` invention,
//!    Stern-Brocot / Farey weight mutations, and MDL-gated Cold-Valley Exact Ridge Polish).
//! 3. Exact Bounded-Depth Lower Convex Hull Reference Solver (for exact optimality-gap verification).

use crate::dag::{DagOp, ExpDag, SeedKind};
use crate::objectives::Objective;
use crate::rat::Rat;
use std::collections::{HashMap, HashSet};

/// Fast deterministic SplitMix64 PRNG (zero external dependencies, 100% reproducible).
#[derive(Clone)]
pub struct Rng {
    state: u64,
}

impl Rng {
    pub fn new(seed: u64) -> Self {
        Self {
            state: seed.wrapping_add(0x9E37_79B9_7F4A_7C15),
        }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        let mut z = {
            self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
            self.state
        };
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    #[inline]
    pub fn gen_range(&mut self, n: usize) -> usize {
        debug_assert!(n > 0);
        (self.next_u64() % (n as u64)) as usize
    }

    #[inline]
    pub fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }

    #[inline]
    pub fn gen_bool(&mut self, p: f64) -> bool {
        self.next_f64() < p
    }
}

#[derive(Clone, Debug)]
pub struct SearchCertificate {
    pub dag: ExpDag,
    pub k: Rat,
    pub l: Rat,
    pub theta: Rat,
    pub theta_f64: f64,
    pub mdl_dag_bits: f64,
    pub mdl_tree_bits: f64,
    pub total_energy: f64,
    pub steps_evaluated: usize,
    pub replica_swaps_accepted: usize,
}

impl SearchCertificate {
    pub fn from_dag(
        dag: ExpDag,
        obj: &Objective,
        lambda_mdl: f64,
        steps_evaluated: usize,
        replica_swaps_accepted: usize,
    ) -> Self {
        let (k, l) = dag.root_coords();
        let k = k.clone();
        let l = l.clone();
        let theta = obj.eval_exact(&k, &l);
        let theta_f64 = theta.to_f64();
        let mdl_dag_bits = dag.mdl_dag_bits();
        let mdl_tree_bits = dag.mdl_tree_bits();
        let total_energy = theta_f64 + lambda_mdl * mdl_dag_bits;
        Self {
            dag,
            k,
            l,
            theta,
            theta_f64,
            mdl_dag_bits,
            mdl_tree_bits,
            total_energy,
            steps_evaluated,
            replica_swaps_accepted,
        }
    }
}

/// Enumerate all 1-step neighbor DAGs from `cur` using `{A, B, Seed-swap, Conv(Farey + Ridge)}`.
fn enumerate_1step_neighbors(cur: &ExpDag, seeds: &[SeedKind], obj: &Objective) -> Vec<ExpDag> {
    let mut out = Vec::new();
    let base_ops: Vec<DagOp> = cur.nodes.iter().map(|n| n.op.clone()).collect();
    let root = cur.root_id();

    // 1. Wrap root with A or B
    for op in [DagOp::A(root), DagOp::B(root)] {
        let mut ops = base_ops.clone();
        ops.push(op);
        if let Some(d) = ExpDag::build_canonical(&ops, ops.len() - 1) {
            out.push(d);
        }
    }

    // 2. Switch to any single allowed seed
    for &s in seeds {
        out.push(ExpDag::from_seed(s));
    }

    // 3. Convex combinations among all pairs of nodes currently in `cur` (plus seeds)
    let mut pool_ops = base_ops.clone();
    for &s in seeds {
        pool_ops.push(DagOp::Seed(s));
    }
    let n = pool_ops.len();
    let farey_weights = [
        Rat::new(1, 2),
        Rat::new(1, 3),
        Rat::new(2, 3),
        Rat::new(1, 4),
        Rat::new(3, 4),
        Rat::new(2, 5),
        Rat::new(3, 5),
    ];
    for i in 0..n {
        for j in (i + 1)..n {
            for w in &farey_weights {
                let mut ops = pool_ops.clone();
                ops.push(DagOp::Conv {
                    t: w.clone(),
                    left: i,
                    right: j,
                });
                if let Some(d) = ExpDag::build_canonical(&ops, ops.len() - 1) {
                    out.push(d);
                }
            }
            // Also check exact ridge weight if both i and j are in `cur.nodes`
            if i < cur.nodes.len() && j < cur.nodes.len() {
                if let Some(t_star) = obj.exact_ridge_weight(
                    &cur.nodes[i].k,
                    &cur.nodes[i].l,
                    &cur.nodes[j].k,
                    &cur.nodes[j].l,
                ) {
                    let mut ops = pool_ops.clone();
                    ops.push(DagOp::Conv {
                        t: t_star,
                        left: i,
                        right: j,
                    });
                    if let Some(d) = ExpDag::build_canonical(&ops, ops.len() - 1) {
                        out.push(d);
                    }
                }
            }
        }
    }
    out
}

/// Deterministic Greedy Search starting from `start_seed`:
/// - `allow_plateau = false`: strict descent (`theta_next < theta_cur`).
/// - `allow_plateau = true`: accepts ties (`theta_next <= theta_cur`) on unvisited `(k, l)` states.
/// - `lookahead_2 = true`: evaluates all 2-step compositions before committing!
pub fn run_greedy_search(
    start_seed: SeedKind,
    seeds: &[SeedKind],
    obj: &Objective,
    lambda_mdl: f64,
    allow_plateau: bool,
    lookahead_2: bool,
) -> SearchCertificate {
    let mut cur = ExpDag::from_seed(start_seed);
    let mut cur_theta = obj.eval_exact(&cur.root().k, &cur.root().l);
    let mut visited: HashSet<(Rat, Rat)> = HashSet::new();
    visited.insert((cur.root().k.clone(), cur.root().l.clone()));
    let mut evals = 1usize;

    for _step in 0..64 {
        let mut candidates = enumerate_1step_neighbors(&cur, seeds, obj);
        if lookahead_2 {
            let mut step2 = Vec::new();
            for c1 in &candidates {
                let n2 = enumerate_1step_neighbors(c1, seeds, obj);
                step2.extend(n2);
            }
            candidates.extend(step2);
        }
        evals += candidates.len();

        let mut best_next: Option<(ExpDag, Rat)> = None;
        for cand in candidates {
            let (ck, cl) = cand.root_coords();
            if visited.contains(&(ck.clone(), cl.clone())) {
                continue;
            }
            let c_theta = obj.eval_exact(ck, cl);
            let improves = if allow_plateau {
                c_theta <= cur_theta
            } else {
                c_theta < cur_theta
            };
            if improves {
                let take = match &best_next {
                    None => true,
                    Some((b_dag, b_th)) => {
                        c_theta < *b_th
                            || (c_theta == *b_th && cand.mdl_dag_bits() < b_dag.mdl_dag_bits())
                    }
                };
                if take {
                    best_next = Some((cand, c_theta));
                }
            }
        }

        match best_next {
            Some((nd, nth)) => {
                visited.insert((nd.root().k.clone(), nd.root().l.clone()));
                cur = nd;
                cur_theta = nth;
            }
            None => break,
        }
    }

    SearchCertificate::from_dag(cur, obj, lambda_mdl, evals, 0)
}

#[derive(Clone)]
pub struct SimPtConfig {
    pub num_replicas: usize,
    pub steps_per_replica: usize,
    pub swap_interval: usize,
    pub t_min: f64,
    pub t_max: f64,
    pub max_dag_nodes: usize,
    pub lambda_mdl: f64,
    pub seed: u64,
}

impl Default for SimPtConfig {
    fn default() -> Self {
        Self {
            num_replicas: 8,
            steps_per_replica: 12_000,
            swap_interval: 25,
            t_min: 1e-6,
            t_max: 0.08,
            max_dag_nodes: 24,
            lambda_mdl: 1e-6,
            seed: 42,
        }
    }
}

/// Perturb a rational convex weight `t in (0, 1)` along Stern-Brocot / Farey neighbors
/// (including both refinement AND coarsening so `Sim` can compress high-MDL fractions!).
fn mutate_conv_weight(t: &Rat, rng: &mut Rng) -> Rat {
    let (p, q) = match t {
        Rat::Small(n, d) if *n > 0 && *d > 1 && *d <= 1_000_000 => (*n, *d),
        _ => {
            // Project huge denominator back to a compact rational approximation first
            let f = t.to_f64().clamp(0.01, 0.99);
            let q = (rng.gen_range(24) + 2) as i128;
            let p = ((f * (q as f64)).round() as i128).clamp(1, q - 1);
            return Rat::new(p, q);
        }
    };

    match rng.gen_range(5) {
        0 => {
            // Small numerator step `(p +- 1) / q`
            let dp = if rng.gen_bool(0.5) { 1 } else { -1 };
            let np = (p + dp).clamp(1, q - 1);
            Rat::new(np, q)
        }
        1 => {
            // Farey-like denominator step `p / (q +- 1)` or `(p +- 1) / (q +- 1)`
            let dq = if rng.gen_bool(0.5) { 1 } else { -1 };
            let nq = (q + dq).max(2);
            let dp = (rng.gen_range(3) as i128) - 1;
            let np = (p + dp).clamp(1, nq - 1);
            Rat::new(np, nq)
        }
        2 => {
            // Dyadic Stern-Brocot refinement `(2p +- 1) / (2q)`
            if q <= 32_768 {
                let delta = if rng.gen_bool(0.5) { 1 } else { -1 };
                let np = (2 * p + delta).clamp(1, 2 * q - 1);
                Rat::new(np, 2 * q)
            } else {
                t.clone()
            }
        }
        3 => {
            // MDL Coarsening: round to low-denominator Farey fraction `q_small in 2..=16`!
            let f = (p as f64) / (q as f64);
            let qs = (rng.gen_range(15) + 2) as i128;
            let ps = ((f * (qs as f64)).round() as i128).clamp(1, qs - 1);
            Rat::new(ps, qs)
        }
        _ => {
            // Mediant with a random small fraction `a / b` (`(p + a) / (q + b)`)!
            let b = (rng.gen_range(8) + 2) as i128;
            let a = (rng.gen_range((b - 1) as usize) + 1) as i128;
            if q + b <= 100_000 {
                Rat::new(p + a, q + b)
            } else {
                t.clone()
            }
        }
    }
}

fn sample_initial_weight(rng: &mut Rng) -> Rat {
    let q = (rng.gen_range(11) + 2) as i128; // 2..=12
    let p = (rng.gen_range((q - 1) as usize) + 1) as i128;
    Rat::new(p, q)
}

/// Propose an ergodic MCMC mutation on `dag: &ExpDag`.
fn propose_dag_move(
    dag: &ExpDag,
    seeds: &[SeedKind],
    obj: &Objective,
    max_nodes: usize,
    rng: &mut Rng,
) -> Option<ExpDag> {
    let len = dag.nodes.len();
    let root = len - 1;
    let base_ops: Vec<DagOp> = dag.nodes.iter().map(|n| n.op.clone()).collect();

    let roll = rng.gen_range(100);

    if roll < 22 {
        // Move 1: Wrap root with unary `A` or `B`
        if len >= max_nodes {
            return None;
        }
        let op = if rng.gen_bool(0.62) {
            DagOp::A(root)
        } else {
            DagOp::B(root)
        };
        let mut ops = base_ops;
        ops.push(op);
        ExpDag::build_canonical(&ops, ops.len() - 1)
    } else if roll < 40 {
        // Move 2: Splice / insert unary `A` or `B` right after a chosen node `target`!
        // When `target` is a shared DAG node (`fanout >= 2`), splicing updates ALL parents at once!
        if len >= max_nodes {
            return None;
        }
        let target = rng.gen_range(len);
        let wrap_a = rng.gen_bool(0.65);
        let mut ops = Vec::with_capacity(len + 1);
        for (i, op) in base_ops.into_iter().enumerate() {
            let shifted_op = match op {
                DagOp::Seed(s) => DagOp::Seed(s),
                DagOp::A(u) => DagOp::A(if u > target { u + 1 } else if u == target { target + 1 } else { u }),
                DagOp::B(u) => DagOp::B(if u > target { u + 1 } else if u == target { target + 1 } else { u }),
                DagOp::Conv { t, left, right } => DagOp::Conv {
                    t,
                    left: if left > target { left + 1 } else if left == target { target + 1 } else { left },
                    right: if right > target { right + 1 } else if right == target { target + 1 } else { right },
                },
            };
            ops.push(shifted_op);
            if i == target {
                ops.push(if wrap_a { DagOp::A(target) } else { DagOp::B(target) });
            }
        }
        let new_root = ops.len() - 1;
        ExpDag::build_canonical(&ops, new_root)
    } else if roll < 56 {
        // Move 3: Unwrap / Delete a random non-seed node (compressing the DAG!)
        let non_seeds: Vec<usize> = (0..len)
            .filter(|&i| !matches!(dag.nodes[i].op, DagOp::Seed(_)))
            .collect();
        if non_seeds.is_empty() {
            return None;
        }
        let victim = non_seeds[rng.gen_range(non_seeds.len())];
        let replacement_child = match &dag.nodes[victim].op {
            DagOp::A(u) | DagOp::B(u) => *u,
            DagOp::Conv { left, right, .. } => {
                if rng.gen_bool(0.5) { *left } else { *right }
            }
            DagOp::Seed(_) => unreachable!(),
        };
        if victim == root {
            return ExpDag::build_canonical(&base_ops, replacement_child);
        }
        let mut ops = base_ops;
        let map_ref = |r: usize| if r == victim { replacement_child } else { r };
        for i in (victim + 1)..len {
            ops[i] = match &ops[i] {
                DagOp::Seed(s) => DagOp::Seed(*s),
                DagOp::A(u) => DagOp::A(map_ref(*u)),
                DagOp::B(u) => DagOp::B(map_ref(*u)),
                DagOp::Conv { t, left, right } => DagOp::Conv {
                    t: t.clone(),
                    left: map_ref(*left),
                    right: map_ref(*right),
                },
            };
        }
        ExpDag::build_canonical(&ops, root)
    } else if roll < 70 {
        // Move 4: Flip `A <-> B` or mutate `Seed`
        let idx = rng.gen_range(len);
        let mut ops = base_ops;
        match ops[idx] {
            DagOp::Seed(cur_s) => {
                if seeds.len() <= 1 {
                    // Fallback: wrap root
                    if len >= max_nodes {
                        return None;
                    }
                    ops.push(if rng.gen_bool(0.5) { DagOp::A(root) } else { DagOp::B(root) });
                    return ExpDag::build_canonical(&ops, ops.len() - 1);
                }
                let ns = seeds[rng.gen_range(seeds.len())];
                if ns == cur_s {
                    return None;
                }
                ops[idx] = DagOp::Seed(ns);
            }
            DagOp::A(u) => ops[idx] = DagOp::B(u),
            DagOp::B(u) => ops[idx] = DagOp::A(u),
            DagOp::Conv { ref t, left, right } => {
                let nt = mutate_conv_weight(t, rng);
                ops[idx] = DagOp::Conv { t: nt, left, right };
            }
        }
        ExpDag::build_canonical(&ops, root)
    } else if roll < 84 {
        // Move 5: Fork Reconvergent `Conv(t, left, right)` Diamond DAG!
        if len + 4 > max_nodes {
            return None;
        }
        let mut ops = base_ops;
        let sub_mode = rng.gen_range(3);
        let (u, v) = if sub_mode == 0 && len >= 2 {
            // Reconvergent diamond from two EXISTING nodes already in the DAG!
            let a = rng.gen_range(len);
            let mut b = rng.gen_range(len - 1);
            if b >= a {
                b += 1;
            }
            (a, b)
        } else if sub_mode == 1 {
            // Fork from an existing node `u` via `v = A(u)` or `B(u)` -> `Conv(t, u, A(u))`!
            let a = rng.gen_range(len);
            let forked = if rng.gen_bool(0.75) {
                DagOp::A(a)
            } else {
                DagOp::B(a)
            };
            ops.push(forked);
            (a, ops.len() - 1)
        } else {
            // Spawn a short new seed branch (0..=3 ops) and combine with an existing node!
            let s = seeds[rng.gen_range(seeds.len())];
            ops.push(DagOp::Seed(s));
            let mut b_tip = ops.len() - 1;
            let extra_steps = rng.gen_range(4);
            for _ in 0..extra_steps {
                if ops.len() + 1 >= max_nodes {
                    break;
                }
                let nop = if rng.gen_bool(0.65) {
                    DagOp::A(b_tip)
                } else {
                    DagOp::B(b_tip)
                };
                ops.push(nop);
                b_tip = ops.len() - 1;
            }
            let a = rng.gen_range(len);
            (a, b_tip)
        };

        // Pick weight: either Stern-Brocot initial rational, or exact ridge weight if both already evaluated
        let weight = if u < len && v < len && rng.gen_bool(0.45) {
            obj.exact_ridge_weight(
                &dag.nodes[u].k,
                &dag.nodes[u].l,
                &dag.nodes[v].k,
                &dag.nodes[v].l,
            )
            .unwrap_or_else(|| sample_initial_weight(rng))
        } else {
            sample_initial_weight(rng)
        };
        ops.push(DagOp::Conv {
            t: weight,
            left: u,
            right: v,
        });
        ExpDag::build_canonical(&ops, ops.len() - 1)
    } else if roll < 93 {
        // Move 6: Mutate an existing `Conv` node's weight (Stern-Brocot OR Exact Ridge Snap)
        let conv_indices: Vec<usize> = (0..len)
            .filter(|&i| matches!(dag.nodes[i].op, DagOp::Conv { .. }))
            .collect();
        if conv_indices.is_empty() {
            return None;
        }
        let idx = conv_indices[rng.gen_range(conv_indices.len())];
        let DagOp::Conv { ref t, left, right } = dag.nodes[idx].op else {
            unreachable!()
        };
        let new_t = if rng.gen_bool(0.25) {
            obj.exact_ridge_weight(
                &dag.nodes[left].k,
                &dag.nodes[left].l,
                &dag.nodes[right].k,
                &dag.nodes[right].l,
            )
            .unwrap_or_else(|| mutate_conv_weight(t, rng))
        } else {
            mutate_conv_weight(t, rng)
        };
        let mut ops = base_ops;
        ops[idx] = DagOp::Conv {
            t: new_t,
            left,
            right,
        };
        ExpDag::build_canonical(&ops, root)
    } else {
        // Move 7: Van der Corput Multi-Step Tunneling Macro (`BA`, `AB`, `BAA`, `BA^3`)!
        if len + 4 > max_nodes {
            return None;
        }
        let mut ops = base_ops;
        let mut tip = root;
        match rng.gen_range(4) {
            0 => {
                ops.push(DagOp::A(tip));
                tip = ops.len() - 1;
                ops.push(DagOp::B(tip));
            }
            1 => {
                ops.push(DagOp::B(tip));
                tip = ops.len() - 1;
                ops.push(DagOp::A(tip));
            }
            2 => {
                ops.push(DagOp::A(tip));
                tip = ops.len() - 1;
                ops.push(DagOp::A(tip));
                tip = ops.len() - 1;
                ops.push(DagOp::B(tip));
            }
            _ => {
                ops.push(DagOp::A(tip));
                tip = ops.len() - 1;
                ops.push(DagOp::A(tip));
                tip = ops.len() - 1;
                ops.push(DagOp::A(tip));
                tip = ops.len() - 1;
                ops.push(DagOp::B(tip));
            }
        }
        ExpDag::build_canonical(&ops, ops.len() - 1)
    }
}

/// MDL-Gated Cold-Valley Polish (`quench` on convex weights & local 1-step root wraps):
/// Strictly respects the exact Rissanen MDL energy `E(G) = theta(G) + lambda_mdl * L_DAG(G)`!
fn cold_valley_polish(dag: &ExpDag, obj: &Objective, lambda_mdl: f64) -> ExpDag {
    let mut best = dag.clone();
    let best_th = obj.eval_exact(&best.root().k, &best.root().l).to_f64();
    let mut best_e = best_th + lambda_mdl * best.mdl_dag_bits();

    // If root is `Conv(t, left, right)`, test both exact ridge weight `t*` AND all low-MDL Farey fractions `q <= 16`!
    let root = dag.root_id();
    if let DagOp::Conv { left, right, .. } = dag.nodes[root].op {
        let base_ops: Vec<DagOp> = dag.nodes.iter().map(|n| n.op.clone()).collect();
        let mut candidate_weights: Vec<Rat> = Vec::new();
        if let Some(t_star) = obj.exact_ridge_weight(
            &dag.nodes[left].k,
            &dag.nodes[left].l,
            &dag.nodes[right].k,
            &dag.nodes[right].l,
        ) {
            candidate_weights.push(t_star);
        }
        for q in 2..=16i128 {
            for p in 1..q {
                candidate_weights.push(Rat::new(p, q));
            }
        }
        for w in candidate_weights {
            let mut ops = base_ops.clone();
            ops[root] = DagOp::Conv {
                t: w,
                left,
                right,
            };
            if let Some(cand) = ExpDag::build_canonical(&ops, root) {
                let th = obj.eval_exact(&cand.root().k, &cand.root().l).to_f64();
                let e = th + lambda_mdl * cand.mdl_dag_bits();
                if e + 1e-15 < best_e {
                    best_e = e;
                    best = cand;
                }
            }
        }
    }
    best
}

/// Run **Directed `Sim` Coupled Parallel Tempering** over Exponent-Pair DAGs.
pub fn run_sim_parallel_tempering(
    seeds: &[SeedKind],
    obj: &Objective,
    cfg: &SimPtConfig,
) -> SearchCertificate {
    assert!(!seeds.is_empty());
    let r_cnt = cfg.num_replicas.max(2);
    let mut rng = Rng::new(cfg.seed);

    // Geometric temperature ladder `T_0 = t_min < T_1 < ... < T_{R-1} = t_max`
    let temps: Vec<f64> = (0..r_cnt)
        .map(|i| {
            let frac = (i as f64) / ((r_cnt - 1) as f64);
            cfg.t_min * (cfg.t_max / cfg.t_min).powf(frac)
        })
        .collect();

    let energy_of = |d: &ExpDag| -> f64 {
        let (rk, rl) = d.root_coords();
        obj.eval_f64(rk.to_f64(), rl.to_f64()) + cfg.lambda_mdl * d.mdl_dag_bits()
    };

    // Initialize replicas across available seeds
    let mut replicas: Vec<ExpDag> = (0..r_cnt)
        .map(|i| ExpDag::from_seed(seeds[i % seeds.len()]))
        .collect();
    let mut energies: Vec<f64> = replicas.iter().map(&energy_of).collect();

    let mut best_dag = replicas[0].clone();
    let mut best_energy = energies[0];
    for i in 1..r_cnt {
        if energies[i] < best_energy {
            best_energy = energies[i];
            best_dag = replicas[i].clone();
        }
    }

    let mut total_evals = r_cnt;
    let mut swaps_accepted = 0usize;

    for step in 0..cfg.steps_per_replica {
        for r in 0..r_cnt {
            if let Some(cand) =
                propose_dag_move(&replicas[r], seeds, obj, cfg.max_dag_nodes, &mut rng)
            {
                total_evals += 1;
                let ce = energy_of(&cand);
                let de = ce - energies[r];
                if de <= 0.0 || (-de / temps[r]).exp() > rng.next_f64() {
                    replicas[r] = cand;
                    energies[r] = ce;
                    if ce + 1e-15 < best_energy {
                        let polished = cold_valley_polish(&replicas[r], obj, cfg.lambda_mdl);
                        let pe = energy_of(&polished);
                        if pe <= ce {
                            replicas[r] = polished.clone();
                            energies[r] = pe;
                        }
                        if energies[r] < best_energy {
                            // Exact rational tie-breaking / verification
                            let exact_new = obj.eval_exact(&replicas[r].root().k, &replicas[r].root().l).to_f64()
                                + cfg.lambda_mdl * replicas[r].mdl_dag_bits();
                            let exact_old = obj.eval_exact(&best_dag.root().k, &best_dag.root().l).to_f64()
                                + cfg.lambda_mdl * best_dag.mdl_dag_bits();
                            if exact_new < exact_old - 1e-16 {
                                best_energy = exact_new;
                                best_dag = replicas[r].clone();
                            }
                        }
                    }
                }
            }
        }

        // Replica-exchange Metropolis swap between adjacent temperature chains
        if (step + 1) % cfg.swap_interval == 0 {
            let parity = (step / cfg.swap_interval) % 2;
            let mut i = parity;
            while i + 1 < r_cnt {
                let beta_i = 1.0 / temps[i];
                let beta_j = 1.0 / temps[i + 1];
                // Log acceptance `(beta_i - beta_j) * (E_j - E_i)` (note `beta_i > beta_j`, if `E_j < E_i` always swap!)
                let log_acc = (beta_i - beta_j) * (energies[i + 1] - energies[i]);
                if log_acc >= 0.0 || log_acc.exp() > rng.next_f64() {
                    replicas.swap(i, i + 1);
                    energies.swap(i, i + 1);
                    swaps_accepted += 1;
                }
                i += 2;
            }
        }
    }

    best_dag = cold_valley_polish(&best_dag, obj, cfg.lambda_mdl);
    SearchCertificate::from_dag(best_dag, obj, cfg.lambda_mdl, total_evals, swaps_accepted)
}

/// Exact Bounded-Depth Lower Convex Hull Reference Solver:
/// Exhaustively generates all reachable pure `{A, B}` DAGs up to `max_depth`, extracts the
/// exact 2D Pareto Lower Convex Hull in `(k, l)` space using exact rational cross-products,
/// and evaluates both pure vertices and exact convex-hull ridge intersections!
pub struct ExactHullReference {
    pub total_pure_pairs: usize,
    pub hull_vertices: Vec<ExpDag>,
}

impl ExactHullReference {
    pub fn build(seeds: &[SeedKind], max_depth: usize) -> Self {
        let mut seen: HashMap<(Rat, Rat), ExpDag> = HashMap::new();
        let mut frontier: Vec<ExpDag> = Vec::new();
        for &s in seeds {
            let d = ExpDag::from_seed(s);
            let key = (d.root().k.clone(), d.root().l.clone());
            seen.insert(key, d.clone());
            frontier.push(d);
        }

        for _depth in 0..max_depth {
            let mut nxt = Vec::new();
            for d in &frontier {
                let base_ops: Vec<DagOp> = d.nodes.iter().map(|n| n.op.clone()).collect();
                let root = d.root_id();
                for op in [DagOp::A(root), DagOp::B(root)] {
                    let mut ops = base_ops.clone();
                    ops.push(op);
                    if let Some(nd) = ExpDag::build_canonical(&ops, ops.len() - 1) {
                        let key = (nd.root().k.clone(), nd.root().l.clone());
                        if !seen.contains_key(&key) {
                            seen.insert(key, nd.clone());
                            nxt.push(nd);
                        }
                    }
                }
            }
            frontier = nxt;
        }

        let total_pure_pairs = seen.len();
        let mut all_dags: Vec<ExpDag> = seen.into_values().collect();
        all_dags.sort_by(|a, b| {
            a.root()
                .k
                .cmp(&b.root().k)
                .then_with(|| a.root().l.cmp(&b.root().l))
        });

        // Monotone Andrew lower hull with exact `Rat` cross-product `(x2-x1)*(y3-y1) - (y2-y1)*(x3-x1) > 0`
        let mut lower_hull: Vec<ExpDag> = Vec::new();
        for d in all_dags {
            // Skip points strictly dominated in `l` at equal `k`
            if let Some(last) = lower_hull.last() {
                if last.root().k == d.root().k && last.root().l <= d.root().l {
                    continue;
                }
            }
            while lower_hull.len() >= 2 {
                let p1 = lower_hull[lower_hull.len() - 2].root();
                let p2 = lower_hull[lower_hull.len() - 1].root();
                let p3 = d.root();
                let dx1 = p2.k.sub(&p1.k);
                let dy1 = p2.l.sub(&p1.l);
                let dx2 = p3.k.sub(&p1.k);
                let dy2 = p3.l.sub(&p1.l);
                let cross = dx1.mul(&dy2).sub(&dy1.mul(&dx2));
                if cross > Rat::ZERO {
                    break;
                }
                lower_hull.pop();
            }
            lower_hull.push(d);
        }

        // Keep strictly monotone Pareto front (`l` strictly decreasing as `k` increases)
        let mut pareto: Vec<ExpDag> = Vec::new();
        for d in lower_hull {
            if pareto
                .last()
                .map_or(true, |prev| d.root().l < prev.root().l)
            {
                pareto.push(d);
            }
        }

        Self {
            total_pure_pairs,
            hull_vertices: pareto,
        }
    }

    /// Merge two DAGs `d1, d2` under `Conv(t, root1, root2)` with full hash-consed node sharing!
    pub fn merge_conv(d1: &ExpDag, d2: &ExpDag, t: Rat) -> Option<ExpDag> {
        let mut ops: Vec<DagOp> = d1.nodes.iter().map(|n| n.op.clone()).collect();
        let r1 = d1.root_id();
        let offset = ops.len();
        for node in &d2.nodes {
            let shifted = match &node.op {
                DagOp::Seed(s) => DagOp::Seed(*s),
                DagOp::A(u) => DagOp::A(u + offset),
                DagOp::B(u) => DagOp::B(u + offset),
                DagOp::Conv { t, left, right } => DagOp::Conv {
                    t: t.clone(),
                    left: left + offset,
                    right: right + offset,
                },
            };
            ops.push(shifted);
        }
        let r2 = ops.len() - 1;
        ops.push(DagOp::Conv {
            t,
            left: r1,
            right: r2,
        });
        ExpDag::build_canonical(&ops, ops.len() - 1)
    }

    pub fn exact_optimum(&self, obj: &Objective) -> SearchCertificate {
        let mut best_dag = self.hull_vertices[0].clone();
        let mut best_theta = obj.eval_exact(&best_dag.root().k, &best_dag.root().l);

        for v in &self.hull_vertices[1..] {
            let th = obj.eval_exact(&v.root().k, &v.root().l);
            if th < best_theta
                || (th == best_theta && v.mdl_dag_bits() < best_dag.mdl_dag_bits())
            {
                best_theta = th;
                best_dag = v.clone();
            }
        }

        for i in 0..self.hull_vertices.len().saturating_sub(1) {
            let v1 = &self.hull_vertices[i];
            let v2 = &self.hull_vertices[i + 1];
            if let Some(t_star) = obj.exact_ridge_weight(
                &v1.root().k,
                &v1.root().l,
                &v2.root().k,
                &v2.root().l,
            ) {
                if let Some(cdag) = Self::merge_conv(v1, v2, t_star) {
                    let th = obj.eval_exact(&cdag.root().k, &cdag.root().l);
                    if th < best_theta {
                        best_theta = th;
                        best_dag = cdag;
                    }
                }
            }
        }

        SearchCertificate::from_dag(best_dag, obj, 0.0, self.total_pure_pairs, 0)
    }
}
