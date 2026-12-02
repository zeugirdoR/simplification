//! `ABC`-style `k = 3` Feasible Cut Enumeration, Exact Precomputed 3-Input Subcircuit Library
//! (`SmallDag` over all 256 `u8` truth tables per gate basis), and Greedy Local Cut Rewriting.

use crate::circuit::{GateOp, Netlist};
use crate::mdl::{MdlMode, MdlObjective, SynthesisBasis};
use crate::rng::{FxHashMap, FxHashSet};

/// Self-contained 3-input mini-DAG (`id 0 = Const0, 1 = Const1, 2 = l0, 3 = l1, 4 = l2`,
/// `id >= 5` = internal gates `gates[id - 5]`).
#[derive(Clone, Debug)]
pub struct SmallDag {
    pub gates: Vec<GateOp>,
    pub out_id: usize,
    pub tt: u8,
    pub dag_cost: f64,
    pub tree_cost: f64,
    pub depth: u8,
}

impl SmallDag {
    /// Instantiate this 3-input `SmallDag` into `dst` using leaf node IDs `leaves` (`len <= 3`).
    pub fn instantiate(&self, dst: &mut Netlist, leaves: &[usize], raw_tree: bool) -> usize {
        let mut map = [Netlist::CONST0_ID; 32];
        map[0] = Netlist::CONST0_ID;
        map[1] = Netlist::CONST1_ID;
        map[2] = leaves.first().copied().unwrap_or(Netlist::CONST0_ID);
        map[3] = leaves.get(1).copied().unwrap_or(Netlist::CONST0_ID);
        map[4] = leaves.get(2).copied().unwrap_or(Netlist::CONST0_ID);

        for (i, &op) in self.gates.iter().enumerate() {
            let mapped = match op {
                GateOp::Not(a) => GateOp::Not(map[a]),
                GateOp::Nor2(a, b) => GateOp::Nor2(map[a], map[b]),
                GateOp::And2(a, b) => GateOp::And2(map[a], map[b]),
                GateOp::Or2(a, b) => GateOp::Or2(map[a], map[b]),
                GateOp::Xor2(a, b) => GateOp::Xor2(map[a], map[b]),
                GateOp::Mux2(s, a, b) => GateOp::Mux2(map[s], map[a], map[b]),
                _ => unreachable!(),
            };
            map[5 + i] = if raw_tree {
                dst.add_gate_raw(mapped)
            } else {
                dst.add_gate(mapped)
            };
        }
        map[self.out_id]
    }
}

/// Exact 3-input subcircuit library storing up to `TOP_K = 6` diverse minimal/near-minimal
/// realizations for all 256 3-input Boolean truth tables (`0..=255`).
pub struct CutLibrary {
    pub objective: MdlObjective,
    pub table: Vec<Vec<SmallDag>>,
}

impl CutLibrary {
    pub const TOP_K: usize = 6;

    pub fn build(objective: MdlObjective) -> Self {
        let mut table: Vec<Vec<SmallDag>> = (0..256).map(|_| Vec::new()).collect();

        // Seed constants and 3 variables: l0 = 0xAA, l1 = 0xCC, l2 = 0xF0
        let seeds: [(usize, u8); 5] = [
            (0, 0x00),
            (1, 0xFF),
            (2, 0xAA),
            (3, 0xCC),
            (4, 0xF0),
        ];
        for (id, tt) in seeds {
            table[tt as usize].push(SmallDag {
                gates: Vec::new(),
                out_id: id,
                tt,
                dag_cost: 0.0,
                tree_cost: 0.0,
                depth: 0,
            });
        }

        let is_formula = matches!(objective.mode, MdlMode::SinglePartFormula);

        // Iterative DAG synthesis over 5 rounds (discovers all optimal 3-input NOR/Area/MC/DeMorgan circuits)
        for _round in 0..5 {
            let snapshot = table.clone();
            let mut changed = false;

            // 1. Unary NOT
            for t_a in 0..256usize {
                for da in snapshot[t_a].iter().take(3) {
                    if da.gates.len() >= 10 {
                        continue;
                    }
                    if da.out_id >= 5 && matches!(da.gates[da.out_id - 5], GateOp::Not(_)) {
                        continue;
                    }
                    let tt_out = !da.tt;
                    if let Some(cand) = Self::combine_unary(&objective, da, tt_out) {
                        if Self::try_insert(&mut table[tt_out as usize], cand, is_formula) {
                            changed = true;
                        }
                    }
                }
            }

            // 2. Binary gates
            let bin_kinds: &[u8] = match objective.basis {
                SynthesisBasis::CelloNor => &[0],            // Nor2
                SynthesisBasis::DigitalArea => &[1, 2, 3],   // And2, Or2, Xor2
                SynthesisBasis::DigitalAreaMux => &[1, 2, 3], // And2, Or2, Xor2 (+ Mux below)
                SynthesisBasis::CryptoMC => &[1, 3],         // And2, Xor2
                SynthesisBasis::DeMorgan => &[1, 2],         // And2, Or2
            };

            for t_a in 0..256usize {
                if snapshot[t_a].is_empty() {
                    continue;
                }
                for t_b in t_a..256usize {
                    if snapshot[t_b].is_empty() {
                        continue;
                    }
                    if t_a == t_b {
                        continue;
                    }
                    for da in snapshot[t_a].iter().take(2) {
                        for db in snapshot[t_b].iter().take(2) {
                            if da.gates.len() + db.gates.len() >= 11 {
                                continue;
                            }
                            for &kind in bin_kinds {
                                let tt_out = match kind {
                                    0 => !(da.tt | db.tt),
                                    1 => da.tt & db.tt,
                                    2 => da.tt | db.tt,
                                    3 => da.tt ^ db.tt,
                                    _ => unreachable!(),
                                };
                                // Quick lower-bound prune before merging mini-DAGs
                                let min_possible = da.dag_cost.max(db.dag_cost) + 0.25;
                                if let Some(best_cur) = table[tt_out as usize].first() {
                                    let ref_cost = if is_formula {
                                        best_cur.tree_cost
                                    } else {
                                        best_cur.dag_cost
                                    };
                                    if !is_formula
                                        && table[tt_out as usize].len() >= Self::TOP_K
                                        && min_possible > ref_cost + 1.5
                                    {
                                        continue;
                                    }
                                }
                                if let Some(cand) = Self::combine_binary(&objective, da, db, kind, tt_out) {
                                    if Self::try_insert(&mut table[tt_out as usize], cand, is_formula) {
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                }
            }

            // 3. Optional Mux2 for DigitalAreaMux
            if matches!(objective.basis, SynthesisBasis::DigitalAreaMux) {
                let sel_tts = [0xAAusize, 0xCCusize, 0xF0usize];
                for &t_s in &sel_tts {
                    let ds = &snapshot[t_s][0];
                    for t_a in 0..256usize {
                        if snapshot[t_a].is_empty() {
                            continue;
                        }
                        for t_b in 0..256usize {
                            if t_a == t_b || snapshot[t_b].is_empty() {
                                continue;
                            }
                            let da = &snapshot[t_a][0];
                            let db = &snapshot[t_b][0];
                            if da.gates.len() + db.gates.len() >= 9 {
                                continue;
                            }
                            let tt_out = (ds.tt & da.tt) | ((!ds.tt) & db.tt);
                            if let Some(cand) = Self::combine_mux(&objective, ds, da, db, tt_out) {
                                if Self::try_insert(&mut table[tt_out as usize], cand, is_formula) {
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }

            if !changed {
                break;
            }
        }

        // Guarantee 100% coverage of any straggler truth table via Shannon expansion
        for tt in 0..256u16 {
            if table[tt as usize].is_empty() {
                let fallback = Self::shannon_fallback(&objective, &table, tt as u8);
                table[tt as usize].push(fallback);
            }
        }

        Self { objective, table }
    }

    fn combine_unary(obj: &MdlObjective, da: &SmallDag, tt_out: u8) -> Option<SmallDag> {
        let mut gates = da.gates.clone();
        let op = GateOp::Not(da.out_id);
        let new_id = 5 + gates.len();
        gates.push(op);
        let c = obj.single_gate_cost(&op);
        Some(SmallDag {
            gates,
            out_id: new_id,
            tt: tt_out,
            dag_cost: da.dag_cost + c,
            tree_cost: da.tree_cost + c,
            depth: da.depth + 1,
        })
    }

    fn combine_binary(
        obj: &MdlObjective,
        da: &SmallDag,
        db: &SmallDag,
        kind: u8,
        tt_out: u8,
    ) -> Option<SmallDag> {
        let mut gates: Vec<GateOp> = Vec::with_capacity(da.gates.len() + db.gates.len() + 1);
        let mut strash: FxHashMap<GateOp, usize> = FxHashMap::default();

        let mut map_a = [0usize; 24];
        for i in 0..5 {
            map_a[i] = i;
        }
        for (idx, &op) in da.gates.iter().enumerate() {
            let m_op = Self::remap_mini_op(op, &map_a).canonicalize();
            let id = if let Some(&eid) = strash.get(&m_op) {
                eid
            } else {
                let nid = 5 + gates.len();
                gates.push(m_op);
                strash.insert(m_op, nid);
                nid
            };
            map_a[5 + idx] = id;
        }

        let mut map_b = [0usize; 24];
        for i in 0..5 {
            map_b[i] = i;
        }
        for (idx, &op) in db.gates.iter().enumerate() {
            let m_op = Self::remap_mini_op(op, &map_b).canonicalize();
            let id = if let Some(&eid) = strash.get(&m_op) {
                eid
            } else {
                let nid = 5 + gates.len();
                gates.push(m_op);
                strash.insert(m_op, nid);
                nid
            };
            map_b[5 + idx] = id;
        }

        let ua = map_a[da.out_id];
        let ub = map_b[db.out_id];
        if ua == ub {
            return None;
        }
        let root_op = match kind {
            0 => GateOp::Nor2(ua, ub),
            1 => GateOp::And2(ua, ub),
            2 => GateOp::Or2(ua, ub),
            3 => GateOp::Xor2(ua, ub),
            _ => unreachable!(),
        }
        .canonicalize();

        let out_id = if let Some(&eid) = strash.get(&root_op) {
            eid
        } else {
            let nid = 5 + gates.len();
            gates.push(root_op);
            nid
        };
        if gates.len() > 14 {
            return None;
        }

        let dag_cost: f64 = gates.iter().map(|g| obj.single_gate_cost(g)).sum();
        let tree_cost = da.tree_cost + db.tree_cost + obj.single_gate_cost(&root_op);
        let depth = da.depth.max(db.depth) + 1;

        Some(SmallDag {
            gates,
            out_id,
            tt: tt_out,
            dag_cost,
            tree_cost,
            depth,
        })
    }

    fn combine_mux(
        obj: &MdlObjective,
        ds: &SmallDag,
        da: &SmallDag,
        db: &SmallDag,
        tt_out: u8,
    ) -> Option<SmallDag> {
        let mut gates: Vec<GateOp> = Vec::with_capacity(da.gates.len() + db.gates.len() + 1);
        let mut strash: FxHashMap<GateOp, usize> = FxHashMap::default();

        let import = |src: &SmallDag,
                      gates: &mut Vec<GateOp>,
                      strash: &mut FxHashMap<GateOp, usize>|
         -> usize {
            let mut m = [0usize; 24];
            for i in 0..5 {
                m[i] = i;
            }
            for (idx, &op) in src.gates.iter().enumerate() {
                let mop = Self::remap_mini_op(op, &m).canonicalize();
                let id = if let Some(&eid) = strash.get(&mop) {
                    eid
                } else {
                    let nid = 5 + gates.len();
                    gates.push(mop);
                    strash.insert(mop, nid);
                    nid
                };
                m[5 + idx] = id;
            }
            m[src.out_id]
        };

        let us = import(ds, &mut gates, &mut strash);
        let ua = import(da, &mut gates, &mut strash);
        let ub = import(db, &mut gates, &mut strash);
        let root_op = GateOp::Mux2(us, ua, ub);
        let out_id = 5 + gates.len();
        gates.push(root_op);
        if gates.len() > 14 {
            return None;
        }
        let dag_cost: f64 = gates.iter().map(|g| obj.single_gate_cost(g)).sum();
        let tree_cost = ds.tree_cost + da.tree_cost + db.tree_cost + obj.single_gate_cost(&root_op);
        let depth = ds.depth.max(da.depth).max(db.depth) + 1;
        Some(SmallDag {
            gates,
            out_id,
            tt: tt_out,
            dag_cost,
            tree_cost,
            depth,
        })
    }

    fn shannon_fallback(obj: &MdlObjective, table: &[Vec<SmallDag>], tt: u8) -> SmallDag {
        // Expand on l2 (0xF0): tt = (l2 & f1) | (~l2 & f0)
        let lo = tt & 0x0F;
        let hi = (tt >> 4) & 0x0F;
        let f0 = lo | (lo << 4); // independent of l2
        let f1 = hi | (hi << 4); // independent of l2
        let d0 = &table[f0 as usize][0];
        let d1 = &table[f1 as usize][0];
        let dl2 = &table[0xF0][0];

        match obj.basis {
            SynthesisBasis::CelloNor => {
                // nor(nor(l2, d0), nor(not(l2), d1))
                let nl2 = Self::combine_unary(obj, dl2, 0x0F).unwrap();
                let m0 = Self::combine_binary(obj, dl2, d0, 0, !(dl2.tt | d0.tt)).unwrap();
                let m1 = Self::combine_binary(obj, &nl2, d1, 0, !(nl2.tt | d1.tt)).unwrap();
                Self::combine_binary(obj, &m0, &m1, 0, tt).unwrap()
            }
            SynthesisBasis::CryptoMC => {
                // d0 ^ (l2 & (d0 ^ d1))
                let dx = Self::combine_binary(obj, d0, d1, 3, d0.tt ^ d1.tt).unwrap();
                let da = Self::combine_binary(obj, dl2, &dx, 1, dl2.tt & dx.tt).unwrap();
                Self::combine_binary(obj, d0, &da, 3, tt).unwrap()
            }
            _ => {
                let nl2 = Self::combine_unary(obj, dl2, 0x0F).unwrap();
                let a1 = Self::combine_binary(obj, dl2, d1, 1, dl2.tt & d1.tt).unwrap();
                let a0 = Self::combine_binary(obj, &nl2, d0, 1, nl2.tt & d0.tt).unwrap();
                Self::combine_binary(obj, &a1, &a0, 2, tt).unwrap()
            }
        }
    }

    #[inline]
    fn remap_mini_op(op: GateOp, m: &[usize; 24]) -> GateOp {
        match op {
            GateOp::Not(a) => GateOp::Not(m[a]),
            GateOp::Nor2(a, b) => GateOp::Nor2(m[a], m[b]),
            GateOp::And2(a, b) => GateOp::And2(m[a], m[b]),
            GateOp::Or2(a, b) => GateOp::Or2(m[a], m[b]),
            GateOp::Xor2(a, b) => GateOp::Xor2(m[a], m[b]),
            GateOp::Mux2(s, a, b) => GateOp::Mux2(m[s], m[a], m[b]),
            other => other,
        }
    }

    fn try_insert(list: &mut Vec<SmallDag>, cand: SmallDag, is_formula: bool) -> bool {
        let key = |d: &SmallDag| -> f64 {
            if is_formula {
                d.tree_cost + 0.01 * (d.depth as f64)
            } else {
                d.dag_cost + 0.01 * (d.depth as f64)
            }
        };
        let cand_score = key(&cand);

        // Deduplicate structurally identical gate sequences
        for existing in list.iter() {
            if existing.out_id == cand.out_id && existing.gates == cand.gates {
                return false;
            }
        }

        if let Some(best) = list.first() {
            if cand_score > key(best) + 2.05 && list.len() >= Self::TOP_K {
                return false;
            }
        }

        list.push(cand);
        list.sort_by(|a, b| key(a).partial_cmp(&key(b)).unwrap());
        if list.len() > Self::TOP_K {
            list.truncate(Self::TOP_K);
        }
        list.iter()
            .any(|d| (key(d) - cand_score).abs() < 1e-12 && d.gates.len() <= 14)
    }
}

#[derive(Clone, Debug)]
pub struct Cut3 {
    pub len: u8,
    pub leaves: [usize; 3],
}

impl Cut3 {
    pub fn single(u: usize) -> Self {
        Self {
            len: 1,
            leaves: [u, 0, 0],
        }
    }

    pub fn as_slice(&self) -> &[usize] {
        &self.leaves[..(self.len as usize)]
    }

    pub fn merge(&self, other: &Self) -> Option<Self> {
        let mut out = [0usize; 6];
        let mut n = 0usize;
        for &x in self.as_slice() {
            out[n] = x;
            n += 1;
        }
        for &y in other.as_slice() {
            if !out[..n].contains(&y) {
                if n >= 3 {
                    return None;
                }
                out[n] = y;
                n += 1;
            }
        }
        out[..n].sort_unstable();
        let mut leaves = [0usize; 3];
        leaves[..n].copy_from_slice(&out[..n]);
        Some(Self {
            len: n as u8,
            leaves,
        })
    }
}

/// Enumerate `k = 3` feasible cuts for all live nodes in `net` (up to `max_cuts` per node).
pub fn enumerate_3cuts(net: &Netlist, max_cuts: usize) -> Vec<Vec<Cut3>> {
    let mut cuts: Vec<Vec<Cut3>> = vec![Vec::new(); net.nodes.len()];
    let live = net.live_nodes();

    for &u in &live {
        let mut list = vec![Cut3::single(u)];
        match net.nodes[u] {
            GateOp::Const0 | GateOp::Const1 | GateOp::Input(_) => {}
            GateOp::Not(a) => {
                for ca in &cuts[a] {
                    if list.len() >= max_cuts {
                        break;
                    }
                    if !list.iter().any(|c| c.as_slice() == ca.as_slice()) {
                        list.push(ca.clone());
                    }
                }
            }
            GateOp::Nor2(a, b)
            | GateOp::And2(a, b)
            | GateOp::Or2(a, b)
            | GateOp::Xor2(a, b) => {
                'outer: for ca in &cuts[a] {
                    for cb in &cuts[b] {
                        if let Some(m) = ca.merge(cb) {
                            if !list.iter().any(|c| c.as_slice() == m.as_slice()) {
                                list.push(m);
                                if list.len() >= max_cuts {
                                    break 'outer;
                                }
                            }
                        }
                    }
                }
            }
            GateOp::Mux2(s, a, b) => {
                'outer_m: for cs in cuts[s].iter().take(4) {
                    for ca in cuts[a].iter().take(4) {
                        if let Some(sa) = cs.merge(ca) {
                            for cb in cuts[b].iter().take(4) {
                                if let Some(m) = sa.merge(cb) {
                                    if !list.iter().any(|c| c.as_slice() == m.as_slice()) {
                                        list.push(m);
                                        if list.len() >= max_cuts {
                                            break 'outer_m;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        cuts[u] = list;
    }
    cuts
}

/// Evaluate the exact local `u8` truth table (`0..=255`) of node `root` as a function of
/// `cut` leaves `(l0 -> 0xAA, l1 -> 0xCC, l2 -> 0xF0)`.
pub fn eval_cut_u8(net: &Netlist, root: usize, cut: &Cut3) -> u8 {
    let mut memo: FxHashMap<usize, u8> = FxHashMap::default();
    memo.insert(Netlist::CONST0_ID, 0x00);
    memo.insert(Netlist::CONST1_ID, 0xFF);
    let pats = [0xAAu8, 0xCCu8, 0xF0u8];
    for (i, &leaf) in cut.as_slice().iter().enumerate() {
        memo.insert(leaf, pats[i]);
    }

    fn dfs(net: &Netlist, u: usize, memo: &mut FxHashMap<usize, u8>) -> u8 {
        if let Some(&v) = memo.get(&u) {
            return v;
        }
        let val = match net.nodes[u] {
            GateOp::Const0 => 0x00,
            GateOp::Const1 => 0xFF,
            GateOp::Input(_) => 0x00, // unreachable if `cut` is a valid cut of `root`
            GateOp::Not(a) => !dfs(net, a, memo),
            GateOp::Nor2(a, b) => !(dfs(net, a, memo) | dfs(net, b, memo)),
            GateOp::And2(a, b) => dfs(net, a, memo) & dfs(net, b, memo),
            GateOp::Or2(a, b) => dfs(net, a, memo) | dfs(net, b, memo),
            GateOp::Xor2(a, b) => dfs(net, a, memo) ^ dfs(net, b, memo),
            GateOp::Mux2(s, a, b) => {
                let sv = dfs(net, s, memo);
                (sv & dfs(net, a, memo)) | ((!sv) & dfs(net, b, memo))
            }
        };
        memo.insert(u, val);
        val
    }

    dfs(net, root, &mut memo)
}

/// Replace node `target_node` in `net` with `new_driver` (guaranteed upstream of `target_node`),
/// rebuilding topological DAG cleanly.
pub fn replace_node_in_netlist(
    net: &Netlist,
    target_node: usize,
    new_driver: usize,
    lec_merge: bool,
    raw_keep: bool,
) -> Netlist {
    if target_node == new_driver {
        return net.compact(lec_merge, raw_keep);
    }
    let mut cloned = net.clone();
    // Redirect all references to `target_node` -> `new_driver`
    for i in 0..cloned.nodes.len() {
        if i == target_node {
            continue;
        }
        cloned.nodes[i] = match cloned.nodes[i] {
            GateOp::Not(a) => GateOp::Not(if a == target_node { new_driver } else { a }),
            GateOp::Nor2(a, b) => GateOp::Nor2(
                if a == target_node { new_driver } else { a },
                if b == target_node { new_driver } else { b },
            ),
            GateOp::And2(a, b) => GateOp::And2(
                if a == target_node { new_driver } else { a },
                if b == target_node { new_driver } else { b },
            ),
            GateOp::Or2(a, b) => GateOp::Or2(
                if a == target_node { new_driver } else { a },
                if b == target_node { new_driver } else { b },
            ),
            GateOp::Xor2(a, b) => GateOp::Xor2(
                if a == target_node { new_driver } else { a },
                if b == target_node { new_driver } else { b },
            ),
            GateOp::Mux2(s, a, b) => GateOp::Mux2(
                if s == target_node { new_driver } else { s },
                if a == target_node { new_driver } else { a },
                if b == target_node { new_driver } else { b },
            ),
            other => other,
        };
    }
    for out in &mut cloned.outputs {
        if *out == target_node {
            *out = new_driver;
        }
    }
    cloned.compact(lec_merge, raw_keep)
}

/// Check if `anc` is in the transitive fanout of `target` (including `anc == target`),
/// preventing any cycle when wiring `anc` into `target`.
pub fn is_in_transitive_fanout(net: &Netlist, target: usize, anc: usize) -> bool {
    if target == anc {
        return true;
    }
    // Check if `target` is reachable from `anc`'s fanins:
    let mut stack = vec![anc];
    let mut vis = FxHashSet::default();
    while let Some(u) = stack.pop() {
        if u == target {
            return true;
        }
        if !vis.insert(u) {
            continue;
        }
        for fin in net.nodes[u].fanins().into_iter().flatten() {
            stack.push(fin);
        }
    }
    false
}

/// `ABC`-style Greedy Local `k = 3` Cut Rewriting:
/// When `enable_fraig = true` (default for fair `ABC resyn2 / fraig` comparison), performs
/// exact functional truth-table FRAIG sweeping (`lec_merge = true`) on initialization and
/// after every `k = 3` cut replacement, evaluating all `TOP_K` library realizations with
/// strict zero-temperature (`T = 0`) descent.
pub fn greedy_cut_rewrite_with_mode(
    initial: &Netlist,
    lib: &CutLibrary,
    expected_tts: &[crate::tt::TruthTable],
    enable_fraig: bool,
) -> Netlist {
    let raw_mode = matches!(lib.objective.mode, MdlMode::SinglePartFormula);
    let lec_merge = enable_fraig && !raw_mode;
    let mut cur = initial.compact(lec_merge, raw_mode);
    assert!(cur.verify_lec(expected_tts), "Initial circuit failed LEC!");
    let mut cur_energy = lib.objective.energy(&cur);

    for _pass in 0..24 {
        let mut improved_in_pass = false;
        let live = cur.live_nodes();

        for &u in &live {
            if u >= cur.nodes.len() || !cur.nodes[u].is_gate() {
                continue;
            }
            let cuts = enumerate_3cuts(&cur, 14);
            if u >= cuts.len() {
                continue;
            }

            let mut best_next: Option<(Netlist, f64)> = None;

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
                let cand_slice = if lec_merge {
                    &lib.table[f_u8 as usize][..]
                } else {
                    &lib.table[f_u8 as usize][..1]
                };

                for cand_dag in cand_slice {
                    let mut trial = cur.clone();
                    let new_drv = cand_dag.instantiate(&mut trial, cut.as_slice(), raw_mode);
                    if is_in_transitive_fanout(&trial, u, new_drv) {
                        continue;
                    }
                    let cand = replace_node_in_netlist(&trial, u, new_drv, lec_merge, raw_mode);
                    if !cand.verify_lec(expected_tts) {
                        continue;
                    }
                    let e = lib.objective.energy(&cand);
                    let threshold = best_next.as_ref().map(|x| x.1).unwrap_or(cur_energy);
                    let min_delta = if lec_merge { 1e-6 } else { 0.15 };
                    if e < threshold - min_delta {
                        best_next = Some((cand, e));
                    }
                }
            }

            if let Some((next_net, next_e)) = best_next {
                cur = next_net;
                cur_energy = next_e;
                improved_in_pass = true;
                break; // Restart topological scan on updated DAG
            }
        }

        if !improved_in_pass {
            break;
        }
    }

    if raw_mode {
        cur = cur.unroll_to_tree_formula();
    } else if lec_merge {
        cur = cur.compact(true, false);
    }
    assert!(cur.verify_lec(expected_tts), "Greedy cut output failed LEC!");
    cur
}

/// Default un-handicapped `Greedy + FRAIG` (`lec_merge = true`) baseline.
pub fn greedy_cut_rewrite(
    initial: &Netlist,
    lib: &CutLibrary,
    expected_tts: &[crate::tt::TruthTable],
) -> Netlist {
    greedy_cut_rewrite_with_mode(initial, lib, expected_tts, true)
}
