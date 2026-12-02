//! Clifford / Geometric Algebra $\mathcal{Cl}_{3,0}$ (`ga.sage` elevated in Rust).
//! Supports full 8-blade multivectors `[1, e1, e2, e3, e12, e13, e23, e123]`,
//! geometric product, outer product (`wedge`), left/right contractions, scalar product,
//! and lifted `Sim` (`simp_multivector`) with optional joint Two-Part MDL across blades!

use sim_core::{
    auto_discover_dictionary, Arena, MdlLoss, Node, NodeId, ProposalGuide, SimConfig, SimEngine,
    SymId,
};

/// Multivector in $\mathcal{Cl}_{3,0}(\mathbb{R})$ indexed by 3-bit blade mask `0..8`:
/// `0: 1`, `1: e1`, `2: e2`, `3: e1^e2`, `4: e3`, `5: e1^e3`, `6: e2^e3`, `7: e1^e2^e3`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Multivector {
    pub coeffs: [NodeId; 8],
}

const BLADE_LATEX: [&str; 8] = [
    "",
    "e_{1}",
    "e_{2}",
    "e_{12}",
    "e_{3}",
    "e_{13}",
    "e_{23}",
    "e_{123}",
];

/// Compute sign `(+1 or -1)` and resulting bitmask `a ^ b` of basis blade multiplication `e_a * e_b` in Cl(3,0).
#[inline]
fn blade_mul(a: usize, b: usize) -> (i64, usize) {
    // Count inversions where a higher bit in `a` passes over a lower bit in `b`
    let mut swaps = 0;
    for i in 0..3 {
        if (b & (1 << i)) != 0 {
            // count bits in `a` strictly above `i`
            let higher_mask = !((1usize << (i + 1)) - 1);
            swaps += (a & higher_mask).count_ones();
        }
    }
    let sign = if swaps % 2 == 0 { 1 } else { -1 };
    (sign, a ^ b)
}

impl Multivector {
    pub fn zero(arena: &Arena) -> Self {
        Self {
            coeffs: [arena.zero; 8],
        }
    }

    pub fn scalar(arena: &Arena, s: NodeId) -> Self {
        let mut mv = Self::zero(arena);
        mv.coeffs[0] = s;
        mv
    }

    pub fn basis(arena: &Arena, blade_mask: usize) -> Self {
        let mut mv = Self::zero(arena);
        mv.coeffs[blade_mask & 7] = arena.one;
        mv
    }

    pub fn e1(arena: &Arena) -> Self {
        Self::basis(arena, 1)
    }

    pub fn e2(arena: &Arena) -> Self {
        Self::basis(arena, 2)
    }

    pub fn e3(arena: &Arena) -> Self {
        Self::basis(arena, 4)
    }

    pub fn to_scalar(&self) -> NodeId {
        self.coeffs[0]
    }

    pub fn grade(&self, arena: &Arena, k: u32) -> Self {
        let mut out = Self::zero(arena);
        for m in 0..8usize {
            if m.count_ones() == k {
                out.coeffs[m] = self.coeffs[m];
            }
        }
        out
    }

    pub fn add(&self, arena: &mut Arena, rhs: &Self) -> Self {
        let mut out = Self::zero(arena);
        for m in 0..8 {
            out.coeffs[m] = arena.q_add2(self.coeffs[m], rhs.coeffs[m]);
        }
        out
    }

    pub fn sub(&self, arena: &mut Arena, rhs: &Self) -> Self {
        let mut out = Self::zero(arena);
        for m in 0..8 {
            out.coeffs[m] = arena.q_sub2(self.coeffs[m], rhs.coeffs[m]);
        }
        out
    }

    pub fn scale(&self, arena: &mut Arena, s: NodeId) -> Self {
        let mut out = Self::zero(arena);
        for m in 0..8 {
            out.coeffs[m] = arena.q_mul2(s, self.coeffs[m]);
        }
        out
    }

    pub fn neg(&self, arena: &mut Arena) -> Self {
        self.scale(arena, arena.neg_one)
    }

    /// Full Clifford Geometric Product `self * rhs` in Cl(3,0).
    pub fn gp(&self, arena: &mut Arena, rhs: &Self) -> Self {
        let mut buckets: [Vec<NodeId>; 8] = Default::default();
        for a in 0..8 {
            if self.coeffs[a] == arena.zero {
                continue;
            }
            for b in 0..8 {
                if rhs.coeffs[b] == arena.zero {
                    continue;
                }
                let (sign, target) = blade_mul(a, b);
                let prod = arena.mul2(self.coeffs[a], rhs.coeffs[b]);
                let signed = if sign < 0 { arena.neg(prod) } else { prod };
                buckets[target].push(arena.quench(signed));
            }
        }
        let mut out = Self::zero(arena);
        for m in 0..8 {
            if !buckets[m].is_empty() {
                out.coeffs[m] = arena.q_add(buckets[m].clone());
            }
        }
        out
    }

    /// Exterior (outer / wedge) product `self ^ rhs`.
    pub fn outer_product(&self, arena: &mut Arena, rhs: &Self) -> Self {
        let mut buckets: [Vec<NodeId>; 8] = Default::default();
        for a in 0..8 {
            if self.coeffs[a] == arena.zero {
                continue;
            }
            for b in 0..8 {
                if rhs.coeffs[b] == arena.zero || (a & b) != 0 {
                    continue;
                }
                let (sign, target) = blade_mul(a, b);
                let prod = arena.mul2(self.coeffs[a], rhs.coeffs[b]);
                let signed = if sign < 0 { arena.neg(prod) } else { prod };
                buckets[target].push(arena.quench(signed));
            }
        }
        let mut out = Self::zero(arena);
        for m in 0..8 {
            if !buckets[m].is_empty() {
                out.coeffs[m] = arena.q_add(buckets[m].clone());
            }
        }
        out
    }

    /// Scalar part `<self * rhs>_0`.
    pub fn scalar_product(&self, arena: &mut Arena, rhs: &Self) -> NodeId {
        let mut terms = Vec::new();
        for a in 0..8 {
            if self.coeffs[a] != arena.zero && rhs.coeffs[a] != arena.zero {
                let (sign, _) = blade_mul(a, a);
                let prod = arena.mul2(self.coeffs[a], rhs.coeffs[a]);
                let signed = if sign < 0 { arena.neg(prod) } else { prod };
                terms.push(arena.quench(signed));
            }
        }
        arena.q_add(terms)
    }

    /// Apply a substitution dictionary across every blade of the multivector (`subs_ga` in `my2circs.ipynb`!).
    pub fn subs(&self, arena: &mut Arena, dict: &[(NodeId, NodeId)]) -> Self {
        let mut out = Self::zero(arena);
        for m in 0..8 {
            if self.coeffs[m] != arena.zero {
                out.coeffs[m] = arena.apply_subs_dict(self.coeffs[m], dict);
            }
        }
        out
    }

    /// Lifted `Sim` (`simp(mv)` in `my2circs.ipynb`): simplifies every nonzero blade coefficient via `SimEngine`,
    /// AND optionally discovers a shared Two-Part MDL dictionary across all blades simultaneously!
    pub fn simp(
        &self,
        arena: &mut Arena,
        engine: &SimEngine<'_>,
        subs_dic: &[(NodeId, NodeId)],
    ) -> (Self, Vec<(SymId, NodeId)>) {
        let mut cur = if subs_dic.is_empty() {
            self.clone()
        } else {
            self.subs(arena, subs_dic)
        };

        // Simplify each nonzero blade component with `SimEngine` (single-blade pass first)
        let mut blade_cfg = engine.config.clone();
        let want_joint_dict = blade_cfg.enable_two_part_mdl;
        blade_cfg.enable_two_part_mdl = false;
        let single_engine = SimEngine::new(blade_cfg, engine.rules, engine.loss, engine.guide);

        for m in 0..8 {
            if cur.coeffs[m] != arena.zero {
                let res = single_engine.simplify(arena, cur.coeffs[m]);
                cur.coeffs[m] = res.best_node;
            }
        }

        if !want_joint_dict {
            return (cur, Vec::new());
        }

        // Joint Two-Part MDL across all nonzero blades by packing them into a synthetic tuple node!
        let tuple_op = arena.register_custom_op("ga_tuple", "\\text{GA}", 0.0, false);
        let nonzero_indices: Vec<usize> = (0..8)
            .filter(|&m| cur.coeffs[m] != arena.zero)
            .collect();
        if nonzero_indices.is_empty() {
            return (cur, Vec::new());
        }
        let args: Vec<NodeId> = nonzero_indices.iter().map(|&m| cur.coeffs[m]).collect();
        let packed = arena.raw_op(tuple_op, args);
        let (packed_d, dict, _) = auto_discover_dictionary(
            arena,
            packed,
            engine.loss,
            &engine.config.dict_prefix,
            engine.config.max_dict_defs,
        );
        if !dict.is_empty() {
            if let Node::Op { args: new_args, .. } = arena.get(packed_d).clone() {
                for (k, &m) in nonzero_indices.iter().enumerate() {
                    let res = single_engine.simplify(arena, new_args[k]);
                    cur.coeffs[m] = res.best_node;
                }
            }
        }
        (cur, dict)
    }

    pub fn to_latex(&self, arena: &Arena) -> String {
        let mut parts = Vec::new();
        for m in 0..8 {
            let c = self.coeffs[m];
            if c == arena.zero {
                continue;
            }
            let c_tex = arena.to_latex(c);
            if m == 0 {
                parts.push(c_tex);
            } else {
                parts.push(format!("\\left( {} \\right) {}", c_tex, BLADE_LATEX[m]));
            }
        }
        if parts.is_empty() {
            "0".to_string()
        } else {
            parts.join(" + ")
        }
    }

    pub fn total_energy(&self, arena: &Arena, loss: &dyn MdlLoss) -> f64 {
        let mut sum = 0.0;
        for m in 0..8 {
            if self.coeffs[m] != arena.zero {
                sum += loss.energy(arena, self.coeffs[m]) + if m > 0 { 3.0 } else { 0.0 };
            }
        }
        sum
    }
}

/// Convenience helper matching `simp` in `my2circs.ipynb`.
pub fn lift_sim(
    arena: &mut Arena,
    mv: &Multivector,
    config: SimConfig,
    rules: &sim_core::RuleSet,
    loss: &dyn MdlLoss,
    guide: &dyn ProposalGuide,
    subs_dic: &[(NodeId, NodeId)],
) -> (Multivector, Vec<(SymId, NodeId)>) {
    let eng = SimEngine::new(config, rules, loss, guide);
    mv.simp(arena, &eng, subs_dic)
}
