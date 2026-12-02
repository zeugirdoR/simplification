//! Hash-Consed Exponent-Pair DAG (`ExpDag`) with exact rational coordinates,
//! bottom-up canonicalization (`quench`), convexity invariant verification,
//! and Two-Part Rissanen MDL description length (`L_DAG` vs `L_tree`).

use crate::rat::Rat;
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SeedKind {
    /// Trivial pair `(0, 1)`
    P0,
    /// Bourgain (2017) decoupling pair `(13/84, 55/84)` (J. Amer. Math. Soc. 30)
    Bourg,
    /// Huxley (2005) Bombieri-Iwaniec pair `(32/205, 269/410)` (Proc. LMS 90)
    Hux,
    /// Huxley-Watt (1988) pair `(2/13, 35/52)` (Proc. LMS 57)
    HW,
    /// Heath-Brown (2017) Vinogradov mean-value k-th derivative pair (`m >= 3`, ANTEDB Thm 5.17):
    /// `p_m = 2 / ((m - 1)^2 * (m + 2))`, `q_m = 1 - (3m - 2) / (m * (m - 1) * (m + 2))`
    HB(u32),
}

impl SeedKind {
    pub fn coords(self) -> (Rat, Rat) {
        match self {
            SeedKind::P0 => (Rat::ZERO, Rat::ONE),
            SeedKind::Bourg => (Rat::new(13, 84), Rat::new(55, 84)),
            SeedKind::Hux => (Rat::new(32, 205), Rat::new(269, 410)),
            SeedKind::HW => (Rat::new(2, 13), Rat::new(35, 52)),
            SeedKind::HB(m) => {
                assert!(m >= 3, "Heath-Brown exponent pair requires m >= 3");
                let mm = m as i128;
                let p_den = (mm - 1) * (mm - 1) * (mm + 2);
                let p = Rat::new(2, p_den);
                let q_sub_num = 3 * mm - 2;
                let q_sub_den = mm * (mm - 1) * (mm + 2);
                let q = Rat::ONE.sub(&Rat::new(q_sub_num, q_sub_den));
                (p, q)
            }
        }
    }

    pub fn name(self) -> String {
        match self {
            SeedKind::P0 => "P0".to_string(),
            SeedKind::Bourg => "Bourg".to_string(),
            SeedKind::Hux => "Hux".to_string(),
            SeedKind::HW => "HW".to_string(),
            SeedKind::HB(m) => format!("HB_{}", m),
        }
    }

    pub fn citation(self) -> &'static str {
        match self {
            SeedKind::P0 => "Trivial exponent pair (0, 1)",
            SeedKind::Bourg => "Bourgain (2017), J. Amer. Math. Soc. 30, (13/84, 55/84)",
            SeedKind::Hux => "Huxley (2005), Proc. London Math. Soc. 90, (32/205, 269/410)",
            SeedKind::HW => "Huxley & Watt (1988), Proc. London Math. Soc. 57, (2/13, 35/52)",
            SeedKind::HB(_) => "Heath-Brown (2017), Proc. Steklov Inst. Math. 296 / ANTEDB Thm 5.17",
        }
    }

    /// Rissanen MDL axiom bit cost.
    pub fn mdl_bits(self) -> f64 {
        match self {
            SeedKind::P0 => 1.0,
            SeedKind::Bourg | SeedKind::Hux | SeedKind::HW => 3.0,
            SeedKind::HB(m) => 3.0 + (m as f64).log2(),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum DagOp {
    Seed(SeedKind),
    /// Weyl differencing `A(k, l) = (k / (2k + 2), (k + l + 1) / (2k + 2))`
    A(usize),
    /// Van der Corput / Poisson `B(k, l) = (l - 1/2, k + 1/2)`
    B(usize),
    /// Exact rational convex combination `(1 - t) * P(left) + t * P(right)` with `0 < t < 1`
    Conv {
        t: Rat,
        left: usize,
        right: usize,
    },
}

#[derive(Clone, Debug)]
pub struct DagNode {
    pub op: DagOp,
    pub k: Rat,
    pub l: Rat,
}

#[inline]
pub fn apply_a(k: &Rat, l: &Rat) -> (Rat, Rat) {
    let two = Rat::from_i64(2);
    let den = two.mul(k).add(&two);
    let nk = k.div(&den);
    let nl = k.add(l).add(&Rat::ONE).div(&den);
    (nk, nl)
}

#[inline]
pub fn apply_b(k: &Rat, l: &Rat) -> (Rat, Rat) {
    (l.sub(&Rat::HALF), k.add(&Rat::HALF))
}

#[inline]
pub fn apply_conv(t: &Rat, k1: &Rat, l1: &Rat, k2: &Rat, l2: &Rat) -> (Rat, Rat) {
    let one_minus_t = Rat::ONE.sub(t);
    let nk = one_minus_t.mul(k1).add(&t.mul(k2));
    let nl = one_minus_t.mul(l1).add(&t.mul(l2));
    (nk, nl)
}

/// Canonicalized, hash-consed Exponent-Pair DAG whose root is always `nodes.len() - 1`.
#[derive(Clone, Debug)]
pub struct ExpDag {
    pub nodes: Vec<DagNode>,
}

impl ExpDag {
    pub fn from_seed(seed: SeedKind) -> Self {
        let (k, l) = seed.coords();
        Self {
            nodes: vec![DagNode {
                op: DagOp::Seed(seed),
                k,
                l,
            }],
        }
    }

    #[inline]
    pub fn root_id(&self) -> usize {
        self.nodes.len() - 1
    }

    #[inline]
    pub fn root(&self) -> &DagNode {
        self.nodes.last().expect("ExpDag is never empty")
    }

    #[inline]
    pub fn root_coords(&self) -> (&Rat, &Rat) {
        let r = self.root();
        (&r.k, &r.l)
    }

    /// Build a canonicalized, garbage-collected, hash-consed `ExpDag` from an arbitrary
    /// topological list of `DagOp`s and a designated `root` index.
    pub fn build_canonical(raw_ops: &[DagOp], root: usize) -> Option<Self> {
        if raw_ops.is_empty() || root >= raw_ops.len() {
            return None;
        }
        // Step 1: Mark reachable nodes from `root`
        let mut reachable = vec![false; raw_ops.len()];
        reachable[root] = true;
        for i in (0..=root).rev() {
            if !reachable[i] {
                continue;
            }
            match &raw_ops[i] {
                DagOp::Seed(_) => {}
                DagOp::A(u) | DagOp::B(u) => {
                    if *u >= i {
                        return None; // Must be strictly acyclic topological order!
                    }
                    reachable[*u] = true;
                }
                DagOp::Conv { left, right, .. } => {
                    if *left >= i || *right >= i {
                        return None;
                    }
                    reachable[*left] = true;
                    reachable[*right] = true;
                }
            }
        }

        // Step 2: Bottom-up canonicalize (`quench`) + hash-cons (both by op AND by exact `(k, l)` value!)
        // Wait: deduplicating by `DagOp` preserves distinct derivations while merging identical subexpressions!
        let mut remap = vec![0usize; raw_ops.len()];
        let mut nodes: Vec<DagNode> = Vec::with_capacity(raw_ops.len());
        let mut memo_op: HashMap<DagOp, usize> = HashMap::new();
        let mut memo_coords: HashMap<(Rat, Rat), usize> = HashMap::new();

        let intern = |op: DagOp,
                      k: Rat,
                      l: Rat,
                      nodes: &mut Vec<DagNode>,
                      memo_op: &mut HashMap<DagOp, usize>,
                      memo_coords: &mut HashMap<(Rat, Rat), usize>|
         -> usize {
            if let Some(&existing) = memo_op.get(&op) {
                return existing;
            }
            if let Some(&existing_c) = memo_coords.get(&(k.clone(), l.clone())) {
                return existing_c;
            }
            let id = nodes.len();
            memo_op.insert(op.clone(), id);
            memo_coords.insert((k.clone(), l.clone()), id);
            nodes.push(DagNode { op, k, l });
            id
        };

        for i in 0..=root {
            if !reachable[i] {
                continue;
            }
            let new_id = match &raw_ops[i] {
                DagOp::Seed(s) => {
                    let (k, l) = s.coords();
                    intern(DagOp::Seed(*s), k, l, &mut nodes, &mut memo_op, &mut memo_coords)
                }
                DagOp::A(u) => {
                    let cu = remap[*u];
                    let uk = nodes[cu].k.clone();
                    let ul = nodes[cu].l.clone();
                    // Quench: A(0, 1) == (0, 1)
                    if uk.is_zero() && ul == Rat::ONE {
                        cu
                    } else {
                        let (nk, nl) = apply_a(&uk, &ul);
                        // Guard against exploding bit-lengths (> 256 bits) during random MCMC walks
                        if nk.den_bit_len() > 220 || nl.den_bit_len() > 220 {
                            return None;
                        }
                        intern(DagOp::A(cu), nk, nl, &mut nodes, &mut memo_op, &mut memo_coords)
                    }
                }
                DagOp::B(u) => {
                    let cu = remap[*u];
                    // Quench 1: Involution B(B(x)) -> x
                    if let DagOp::B(inner) = nodes[cu].op {
                        inner
                    } else {
                        let uk = nodes[cu].k.clone();
                        let ul = nodes[cu].l.clone();
                        // Quench 2: Symmetry line l - k == 1/2 is fixed point of B!
                        if ul.sub(&uk) == Rat::HALF {
                            cu
                        } else {
                            let (nk, nl) = apply_b(&uk, &ul);
                            intern(DagOp::B(cu), nk, nl, &mut nodes, &mut memo_op, &mut memo_coords)
                        }
                    }
                }
                DagOp::Conv { t, left, right } => {
                    let mut cl = remap[*left];
                    let mut cr = remap[*right];
                    if cl == cr || *t <= Rat::ZERO {
                        cl
                    } else if *t >= Rat::ONE {
                        cr
                    } else {
                        let mut ct = t.clone();
                        if cl > cr {
                            std::mem::swap(&mut cl, &mut cr);
                            ct = Rat::ONE.sub(&ct);
                        }
                        let k1 = nodes[cl].k.clone();
                        let l1 = nodes[cl].l.clone();
                        let k2 = nodes[cr].k.clone();
                        let l2 = nodes[cr].l.clone();
                        if k1 == k2 && l1 == l2 {
                            cl
                        } else {
                            let (nk, nl) = apply_conv(&ct, &k1, &l1, &k2, &l2);
                            if nk.den_bit_len() > 220 || nl.den_bit_len() > 220 {
                                return None;
                            }
                            intern(
                                DagOp::Conv {
                                    t: ct,
                                    left: cl,
                                    right: cr,
                                },
                                nk,
                                nl,
                                &mut nodes,
                                &mut memo_op,
                                &mut memo_coords,
                            )
                        }
                    }
                }
            };
            remap[i] = new_id;
        }

        let final_root = remap[root];
        // Second pass: strip any nodes that became dead due to `quench` reductions (e.g. `B(B(x)) -> x`)
        if final_root + 1 != nodes.len() || !Self::all_used(&nodes, final_root) {
            let stripped_ops: Vec<DagOp> = nodes.into_iter().map(|n| n.op).collect();
            return Self::strip_unreachable(&stripped_ops, final_root);
        }

        Some(Self { nodes })
    }

    fn all_used(nodes: &[DagNode], root: usize) -> bool {
        let mut used = vec![false; nodes.len()];
        used[root] = true;
        for i in (0..=root).rev() {
            if !used[i] {
                return false;
            }
            match &nodes[i].op {
                DagOp::Seed(_) => {}
                DagOp::A(u) | DagOp::B(u) => used[*u] = true,
                DagOp::Conv { left, right, .. } => {
                    used[*left] = true;
                    used[*right] = true;
                }
            }
        }
        true
    }

    fn strip_unreachable(raw_ops: &[DagOp], root: usize) -> Option<Self> {
        let mut used = vec![false; root + 1];
        used[root] = true;
        for i in (0..=root).rev() {
            if !used[i] {
                continue;
            }
            match &raw_ops[i] {
                DagOp::Seed(_) => {}
                DagOp::A(u) | DagOp::B(u) => used[*u] = true,
                DagOp::Conv { left, right, .. } => {
                    used[*left] = true;
                    used[*right] = true;
                }
            }
        }
        let mut remap = vec![0usize; root + 1];
        let mut nodes: Vec<DagNode> = Vec::new();
        for i in 0..=root {
            if !used[i] {
                continue;
            }
            let op = match &raw_ops[i] {
                DagOp::Seed(s) => DagOp::Seed(*s),
                DagOp::A(u) => DagOp::A(remap[*u]),
                DagOp::B(u) => DagOp::B(remap[*u]),
                DagOp::Conv { t, left, right } => DagOp::Conv {
                    t: t.clone(),
                    left: remap[*left],
                    right: remap[*right],
                },
            };
            let (k, l) = match &op {
                DagOp::Seed(s) => s.coords(),
                DagOp::A(u) => apply_a(&nodes[*u].k, &nodes[*u].l),
                DagOp::B(u) => apply_b(&nodes[*u].k, &nodes[*u].l),
                DagOp::Conv { t, left, right } => {
                    apply_conv(t, &nodes[*left].k, &nodes[*left].l, &nodes[*right].k, &nodes[*right].l)
                }
            };
            remap[i] = nodes.len();
            nodes.push(DagNode { op, k, l });
        }
        Some(Self { nodes })
    }

    /// Reference counts (fanout) of every node in the DAG.
    pub fn fanouts(&self) -> Vec<usize> {
        let mut ref_cnt = vec![0usize; self.nodes.len()];
        for node in &self.nodes {
            match &node.op {
                DagOp::Seed(_) => {}
                DagOp::A(u) | DagOp::B(u) => ref_cnt[*u] += 1,
                DagOp::Conv { left, right, .. } => {
                    ref_cnt[*left] += 1;
                    ref_cnt[*right] += 1;
                }
            }
        }
        ref_cnt
    }

    /// Number of shared internal subexpressions (`fanout >= 2`).
    pub fn num_shared_nodes(&self) -> usize {
        self.fanouts().into_iter().filter(|&c| c >= 2).count()
    }

    pub fn has_conv(&self) -> bool {
        self.nodes.iter().any(|n| matches!(n.op, DagOp::Conv { .. }))
    }

    /// Two-Part Rissanen MDL description length `L_DAG(G)` in bits:
    /// Counts each unique node in the deduplicated DAG ONCE, plus `\log_2(|V| + 1)` bits
    /// per additional shared pointer reference (`fanout - 1`).
    pub fn mdl_dag_bits(&self) -> f64 {
        let ptr_bits = ((self.nodes.len() as f64) + 1.0).log2();
        let fanouts = self.fanouts();
        let mut total = 0.0;
        for (i, node) in self.nodes.iter().enumerate() {
            let node_bits = match &node.op {
                DagOp::Seed(s) => s.mdl_bits(),
                DagOp::A(_) | DagOp::B(_) => 2.0,
                DagOp::Conv { t, .. } => 2.5 + t.mdl_bits(),
            };
            let extra_refs = fanouts[i].saturating_sub(1) as f64;
            total += node_bits + extra_refs * ptr_bits;
        }
        total
    }

    /// Unshared Tree description length `L_tree(G)` in bits (if expanded without DAG sharing).
    pub fn mdl_tree_bits(&self) -> f64 {
        let mut sub_bits = vec![0.0f64; self.nodes.len()];
        for (i, node) in self.nodes.iter().enumerate() {
            sub_bits[i] = match &node.op {
                DagOp::Seed(s) => s.mdl_bits(),
                DagOp::A(u) | DagOp::B(u) => 2.0 + sub_bits[*u],
                DagOp::Conv { t, left, right } => 2.5 + t.mdl_bits() + sub_bits[*left] + sub_bits[*right],
            };
        }
        *sub_bits.last().unwrap_or(&0.0)
    }

    pub fn tree_node_count(&self) -> usize {
        let mut cnt = vec![0usize; self.nodes.len()];
        for (i, node) in self.nodes.iter().enumerate() {
            cnt[i] = match &node.op {
                DagOp::Seed(_) => 1,
                DagOp::A(u) | DagOp::B(u) => 1 + cnt[*u],
                DagOp::Conv { left, right, .. } => 1 + cnt[*left] + cnt[*right],
            };
        }
        *cnt.last().unwrap_or(&0)
    }

    /// Pure nested mathematical expression string (parsable directly by Python verifier).
    pub fn to_expr_string(&self) -> String {
        let mut exprs = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            let s = match &node.op {
                DagOp::Seed(sk) => sk.name(),
                DagOp::A(u) => format!("A({})", exprs[*u]),
                DagOp::B(u) => format!("B({})", exprs[*u]),
                DagOp::Conv { t, left, right } => {
                    format!("Conv({}, {}, {})", t, exprs[*left], exprs[*right])
                }
            };
            exprs.push(s);
        }
        exprs.pop().unwrap_or_default()
    }

    /// Compact Rissanen Two-Part MDL `let`-bound DAG certificate showing shared auxiliary nodes `v_k`!
    pub fn to_let_dag_string(&self) -> String {
        let fanouts = self.fanouts();
        let mut names: Vec<String> = Vec::with_capacity(self.nodes.len());
        let mut bindings: Vec<String> = Vec::new();
        let mut var_idx = 1usize;

        for (i, node) in self.nodes.iter().enumerate() {
            let rhs = match &node.op {
                DagOp::Seed(sk) => sk.name(),
                DagOp::A(u) => format!("A({})", names[*u]),
                DagOp::B(u) => format!("B({})", names[*u]),
                DagOp::Conv { t, left, right } => {
                    format!("Conv({}, {}, {})", t, names[*left], names[*right])
                }
            };
            // Bind non-seed shared nodes (`fanout >= 2`) as auxiliary lemmas `v1, v2, ...`
            if fanouts[i] >= 2 && !matches!(node.op, DagOp::Seed(_)) && i + 1 < self.nodes.len() {
                let vname = format!("v{}", var_idx);
                var_idx += 1;
                bindings.push(format!("let {} = {}", vname, rhs));
                names.push(vname);
            } else {
                names.push(rhs);
            }
        }
        let root_expr = names.pop().unwrap_or_default();
        if bindings.is_empty() {
            root_expr
        } else {
            format!("{}; {}", bindings.join("; "), root_expr)
        }
    }

    /// Verify exact rational coordinates and convexity invariants on EVERY node of the DAG:
    /// `0 <= k <= 1/2 <= l <= 1` and `k + l <= 1`.
    pub fn verify_all_invariants(&self) -> Result<(), String> {
        if self.nodes.is_empty() {
            return Err("Empty ExpDag".to_string());
        }
        for (i, node) in self.nodes.iter().enumerate() {
            let (ek, el) = match &node.op {
                DagOp::Seed(s) => s.coords(),
                DagOp::A(u) => {
                    if *u >= i {
                        return Err(format!("Cycle/forward ref at node {}: A({})", i, u));
                    }
                    apply_a(&self.nodes[*u].k, &self.nodes[*u].l)
                }
                DagOp::B(u) => {
                    if *u >= i {
                        return Err(format!("Cycle/forward ref at node {}: B({})", i, u));
                    }
                    apply_b(&self.nodes[*u].k, &self.nodes[*u].l)
                }
                DagOp::Conv { t, left, right } => {
                    if *left >= i || *right >= i {
                        return Err(format!("Cycle/forward ref at node {}: Conv({}, {})", i, left, right));
                    }
                    if *t <= Rat::ZERO || *t >= Rat::ONE {
                        return Err(format!("Invalid convex weight t={} at node {}", t, i));
                    }
                    apply_conv(
                        t,
                        &self.nodes[*left].k,
                        &self.nodes[*left].l,
                        &self.nodes[*right].k,
                        &self.nodes[*right].l,
                    )
                }
            };
            if ek != node.k || el != node.l {
                return Err(format!(
                    "Coordinate mismatch at node {}: stored ({}, {}) != exact ({}, {})",
                    i, node.k, node.l, ek, el
                ));
            }
            if node.k < Rat::ZERO || node.k > Rat::HALF {
                return Err(format!("k out of [0, 1/2] at node {}: k={}", i, node.k));
            }
            if node.l < Rat::HALF || node.l > Rat::ONE {
                return Err(format!("l out of [1/2, 1] at node {}: l={}", i, node.l));
            }
            if node.k.add(&node.l) > Rat::ONE {
                return Err(format!("k + l > 1 at node {}: k={}, l={}", i, node.k, node.l));
            }
        }
        Ok(())
    }
}
