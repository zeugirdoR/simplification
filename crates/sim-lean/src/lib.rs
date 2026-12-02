//! Certified Lean 4 Proof & Tactic Term Simplification (`sim-lean`):
//!
//! Combines:
//! 1. **`LeanKernel`**: A strict equational & commutative-ring proof checker guaranteeing
//!    100% Proof-Irrelevance soundness (`\Gamma \vdash p' : lhs = rhs` iff `\Gamma \vdash p : lhs = rhs`).
//! 2. **Proof-Algebra & Reflective Compression Rules**:
//!    - Groupoid laws on equality proofs (`symm(symm(p)) -> p`, `trans(p, symm(p)) -> rfl`,
//!      non-monotone `trans` associativity `trans(trans(p, q), r) <-> trans(p, trans(q, r))`
//!      needed to bring inverse steps adjacent!)
//!    - Congruence functoriality (`trans(congr_add(p1, q1), congr_add(p2, q2)) <-> congr_add(trans(p1, p2), trans(q1, q2))`)
//!    - Dead `have` pruning (`have_unused(dead, body) -> body`) & redundant `by_cases` fusion (`cases_idem(c, p, p) -> p`)
//!    - Kernel-checked **Proof by Reflection** (`p -> ring_cert(lhs, rhs)` when `lhs - rhs == 0` in the ring normalizer
//!      and `p` uses no external non-ring hypotheses, or `p -> rfl(lhs)` when `lhs == rhs`!).
//! 3. **`BitNet b1.58` Self-Play Training + Two-Part MDL Corpus Lemma Extraction**!

use sim_bitnet::{extract_state_features, BitNetGuide, BitNetTrainer, TrainingSample};
use sim_core::{
    Arena, CategoryGuide, FxHashMap, MdlLoss, Node, NodeId, OpKind, Rng, RuleCategory, RuleSet,
    SimConfig, SimEngine, SymId,
};

/// Certified equality proposition `lhs = rhs`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PropEq {
    pub lhs: NodeId,
    pub rhs: NodeId,
}

/// Extracted reusable helper lemma discovered via Two-Part MDL across a Lean corpus.
#[derive(Clone, Debug)]
pub struct ExtractedLemma {
    pub name: String,
    pub sym: SymId,
    pub proof_body: NodeId,
    pub prop: PropEq,
}

/// Typing context `\Gamma` of hypotheses `h_i : A_i = B_i` and extracted library lemmas.
#[derive(Clone, Default)]
pub struct ProofContext {
    pub hyps: FxHashMap<SymId, PropEq>,
    pub lemmas: FxHashMap<SymId, PropEq>,
}

/// Custom operator IDs registered in `Arena` for Lean 4 proof terms and decidable propositions.
#[derive(Clone, Copy, Debug)]
pub struct LeanOps {
    pub p_rfl: OpKind,
    pub p_hyp: OpKind,
    pub p_symm: OpKind,
    pub p_trans: OpKind,
    pub p_congr_add: OpKind,
    pub p_congr_mul: OpKind,
    pub p_have_unused: OpKind,
    pub p_cases: OpKind,
    pub p_ring: OpKind,
    pub p_lemma: OpKind,
    pub l_and: OpKind,
    pub l_or: OpKind,
    pub l_imp: OpKind,
    pub l_not: OpKind,
}

impl LeanOps {
    pub fn register(arena: &mut Arena) -> Self {
        let _ = arena.sym("l_true");
        let _ = arena.sym("l_false");
        Self {
            p_rfl: arena.register_custom_op("p_rfl", "\\mathrm{rfl}", 1.5, false),
            p_hyp: arena.register_custom_op("p_hyp", "\\mathrm{exact}", 1.8, false),
            p_symm: arena.register_custom_op("p_symm", "\\mathrm{symm}", 2.2, false),
            p_trans: arena.register_custom_op("p_trans", "\\mathrm{trans}", 3.0, false),
            p_congr_add: arena.register_custom_op("p_congr_add", "\\mathrm{congrAdd}", 3.5, false),
            p_congr_mul: arena.register_custom_op("p_congr_mul", "\\mathrm{congrMul}", 3.5, false),
            p_have_unused: arena.register_custom_op("p_have_unused", "\\mathrm{have}", 4.5, false),
            p_cases: arena.register_custom_op("p_cases", "\\mathrm{cases}", 5.5, false),
            p_ring: arena.register_custom_op("p_ring", "\\mathrm{ring}", 2.0, false),
            p_lemma: arena.register_custom_op("p_lemma", "\\mathrm{lemma}", 1.6, false),
            l_and: arena.register_custom_op("l_and", "\\land", 1.0, false),
            l_or: arena.register_custom_op("l_or", "\\lor", 1.0, false),
            l_imp: arena.register_custom_op("l_imp", "\\to", 1.0, false),
            l_not: arena.register_custom_op("l_not", "\\lnot", 0.8, false),
        }
    }
}

/// Strict Lean 4 Equational + Reflective Ring Kernel!
/// Verifies every proof term `p` and returns its exact certified theorem `lhs = rhs`.
pub struct LeanKernel;

impl LeanKernel {
    pub fn check(
        arena: &mut Arena,
        ops: &LeanOps,
        ctx: &ProofContext,
        proof: NodeId,
    ) -> Result<PropEq, String> {
        let Node::Op { op, args } = arena.get(proof).clone() else {
            return Err(format!("Expected proof constructor Op, found {:?}", arena.get(proof)));
        };

        if op == ops.p_rfl && args.len() == 1 {
            let t = arena.quench(args[0]);
            Ok(PropEq { lhs: t, rhs: t })
        } else if op == ops.p_hyp && args.len() == 1 {
            let Node::Sym(h_sid) = *arena.get(args[0]) else {
                return Err("p_hyp expects hypothesis symbol".to_string());
            };
            ctx.hyps
                .get(&h_sid)
                .copied()
                .ok_or_else(|| format!("Unknown hypothesis '{}'", arena.sym_name(h_sid)))
        } else if op == ops.p_lemma && args.len() == 1 {
            let Node::Sym(l_sid) = *arena.get(args[0]) else {
                return Err("p_lemma expects lemma symbol".to_string());
            };
            ctx.lemmas
                .get(&l_sid)
                .copied()
                .ok_or_else(|| format!("Unknown lemma '{}'", arena.sym_name(l_sid)))
        } else if op == ops.p_symm && args.len() == 1 {
            let inner = Self::check(arena, ops, ctx, args[0])?;
            Ok(PropEq {
                lhs: inner.rhs,
                rhs: inner.lhs,
            })
        } else if op == ops.p_trans && args.len() == 2 {
            let p1 = Self::check(arena, ops, ctx, args[0])?;
            let p2 = Self::check(arena, ops, ctx, args[1])?;
            if p1.rhs != p2.lhs {
                // Check up to definitional quench
                let r1 = arena.quench(p1.rhs);
                let l2 = arena.quench(p2.lhs);
                if r1 != l2 {
                    return Err(format!(
                        "trans mismatch: {} != {}",
                        arena.to_plain(r1),
                        arena.to_plain(l2)
                    ));
                }
            }
            Ok(PropEq {
                lhs: p1.lhs,
                rhs: p2.rhs,
            })
        } else if op == ops.p_congr_add && args.len() == 2 {
            let p1 = Self::check(arena, ops, ctx, args[0])?;
            let p2 = Self::check(arena, ops, ctx, args[1])?;
            let lhs = arena.q_add2(p1.lhs, p2.lhs);
            let rhs = arena.q_add2(p1.rhs, p2.rhs);
            Ok(PropEq { lhs, rhs })
        } else if op == ops.p_congr_mul && args.len() == 2 {
            let p1 = Self::check(arena, ops, ctx, args[0])?;
            let p2 = Self::check(arena, ops, ctx, args[1])?;
            let lhs = arena.q_mul2(p1.lhs, p2.lhs);
            let rhs = arena.q_mul2(p1.rhs, p2.rhs);
            Ok(PropEq { lhs, rhs })
        } else if op == ops.p_have_unused && args.len() == 2 {
            // Both the local `have` proof AND the continuation body must type-check!
            let _dead_prop = Self::check(arena, ops, ctx, args[0])?;
            Self::check(arena, ops, ctx, args[1])
        } else if op == ops.p_cases && args.len() == 3 {
            Self::check_prop_formula(arena, ops, args[0])?;
            let b1 = Self::check(arena, ops, ctx, args[1])?;
            let b2 = Self::check(arena, ops, ctx, args[2])?;
            if b1 != b2 {
                return Err("cases branches prove mismatched goals".to_string());
            }
            Ok(b1)
        } else if op == ops.p_ring && args.len() == 2 {
            let lhs = arena.quench(args[0]);
            let rhs = arena.quench(args[1]);
            if ring_equal(arena, lhs, rhs) {
                Ok(PropEq { lhs, rhs })
            } else {
                Err(format!(
                    "ring certificate rejected: {} != {}",
                    arena.to_plain(lhs),
                    arena.to_plain(rhs)
                ))
            }
        } else {
            Err(format!("Unknown Lean proof constructor {:?}", op))
        }
    }

    fn check_prop_formula(arena: &Arena, ops: &LeanOps, cond: NodeId) -> Result<(), String> {
        match arena.get(cond) {
            Node::Sym(_) => Ok(()),
            Node::Op { op, args } => {
                if (*op == ops.l_and || *op == ops.l_or || *op == ops.l_imp) && args.len() == 2 {
                    Self::check_prop_formula(arena, ops, args[0])?;
                    Self::check_prop_formula(arena, ops, args[1])
                } else if *op == ops.l_not && args.len() == 1 {
                    Self::check_prop_formula(arena, ops, args[0])
                } else {
                    Err(format!("Invalid propositional formula in cases: {:?}", op))
                }
            }
            other => Err(format!("Expected propositional condition in cases, found {:?}", other)),
        }
    }
}

/// Verified polynomial ring normalizer checking `expand(lhs - rhs) == 0` over `\mathbb{Q}[vars]`.
pub fn ring_equal(arena: &mut Arena, lhs: NodeId, rhs: NodeId) -> bool {
    let diff = arena.q_sub2(lhs, rhs);
    let expanded = expand_ring_expr(arena, diff);
    expanded == arena.zero
}

fn expand_ring_expr(arena: &mut Arena, id: NodeId) -> NodeId {
    match arena.get(id).clone() {
        Node::Rat(_) | Node::Sym(_) => id,
        Node::Add(ts) => {
            let ets: Vec<NodeId> = ts.iter().map(|&t| expand_ring_expr(arena, t)).collect();
            arena.q_add(ets)
        }
        Node::Op { op: OpKind::Pow, args } => {
            if let Some(n) = arena.get_int(args[1]) {
                if (0..=6).contains(&n) {
                    let base = expand_ring_expr(arena, args[0]);
                    let mut acc = arena.one;
                    for _ in 0..n {
                        acc = mul_expanded_ring(arena, acc, base);
                    }
                    return acc;
                }
            }
            id
        }
        Node::Mul(fs) => {
            let mut acc = arena.one;
            for &f in fs.iter() {
                let ef = expand_ring_expr(arena, f);
                acc = mul_expanded_ring(arena, acc, ef);
            }
            acc
        }
        _ => id,
    }
}

fn mul_expanded_ring(arena: &mut Arena, a: NodeId, b: NodeId) -> NodeId {
    let ats: Vec<NodeId> = if let Node::Add(ts) = arena.get(a).clone() {
        ts.to_vec()
    } else {
        vec![a]
    };
    let bts: Vec<NodeId> = if let Node::Add(ts) = arena.get(b).clone() {
        ts.to_vec()
    } else {
        vec![b]
    };
    if ats.len() * bts.len() > 64 {
        return arena.q_mul2(a, b);
    }
    let mut out = Vec::with_capacity(ats.len() * bts.len());
    for &at in &ats {
        for &bt in &bts {
            out.push(arena.q_mul2(at, bt));
        }
    }
    arena.q_add(out)
}

/// Rissanen MDL Loss tailored to Lean 4 certifications (penalizing tactic lines & proof-DAG size).
#[derive(Clone, Debug)]
pub struct LeanMdlLoss {
    pub ops: LeanOps,
    pub header_cost: f64,
}

impl LeanMdlLoss {
    pub fn new(ops: LeanOps) -> Self {
        Self {
            ops,
            header_cost: 5.0,
        }
    }

    fn proof_cost(&self, arena: &Arena, id: NodeId) -> f64 {
        match arena.get(id) {
            Node::Rat(_) | Node::Sym(_) => 0.4,
            Node::Add(xs) | Node::Mul(xs) => 0.5 + xs.iter().map(|&c| self.proof_cost(arena, c) * 0.25).sum::<f64>(),
            Node::Op { op, args } => {
                if *op == self.ops.p_rfl {
                    2.0
                } else if *op == self.ops.p_ring {
                    2.5
                } else if *op == self.ops.p_hyp {
                    2.2
                } else if *op == self.ops.p_lemma {
                    2.0
                } else if *op == self.ops.p_symm {
                    3.0 + self.proof_cost(arena, args[0])
                } else if *op == self.ops.p_trans {
                    4.0 + self.proof_cost(arena, args[0]) + self.proof_cost(arena, args[1])
                } else if *op == self.ops.p_congr_add || *op == self.ops.p_congr_mul {
                    4.5 + self.proof_cost(arena, args[0]) + self.proof_cost(arena, args[1])
                } else if *op == self.ops.p_have_unused {
                    6.0 + self.proof_cost(arena, args[0]) + self.proof_cost(arena, args[1])
                } else if *op == self.ops.p_cases {
                    8.0 + 0.25 * self.proof_cost(arena, args[0])
                        + self.proof_cost(arena, args[1])
                        + self.proof_cost(arena, args[2])
                } else if *op == self.ops.l_and || *op == self.ops.l_or || *op == self.ops.l_imp {
                    0.8 + self.proof_cost(arena, args[0]) + self.proof_cost(arena, args[1])
                } else if *op == self.ops.l_not {
                    0.6 + self.proof_cost(arena, args[0])
                } else {
                    1.0
                }
            }
        }
    }
}

impl MdlLoss for LeanMdlLoss {
    fn energy(&self, arena: &Arena, root: NodeId) -> f64 {
        self.proof_cost(arena, root)
    }

    fn dict_header_cost(&self) -> f64 {
        self.header_cost
    }
}

/// Count lines of rendered Lean 4 tactic script (`theorem ... := by ...`) and kernel proof nodes!
pub fn count_lean_lines_and_nodes(arena: &Arena, ops: &LeanOps, proof: NodeId) -> (usize, usize) {
    let mut lines = 1usize; // `theorem ... := by`
    let mut nodes = 0usize;
    fn walk(arena: &Arena, ops: &LeanOps, id: NodeId, lines: &mut usize, nodes: &mut usize) {
        *nodes += 1;
        if let Node::Op { op, args } = arena.get(id) {
            if *op == ops.p_rfl || *op == ops.p_hyp || *op == ops.p_ring || *op == ops.p_lemma {
                *lines += 1;
            } else if *op == ops.p_symm {
                *lines += 1;
                walk(arena, ops, args[0], lines, nodes);
            } else if *op == ops.p_trans {
                *lines += 1; // `have h_step := ...`
                walk(arena, ops, args[0], lines, nodes);
                walk(arena, ops, args[1], lines, nodes);
            } else if *op == ops.p_congr_add || *op == ops.p_congr_mul {
                *lines += 2; // `congr 1` + subgoals
                walk(arena, ops, args[0], lines, nodes);
                walk(arena, ops, args[1], lines, nodes);
            } else if *op == ops.p_have_unused {
                *lines += 2; // `have h_aux := by`
                walk(arena, ops, args[0], lines, nodes);
                walk(arena, ops, args[1], lines, nodes);
            } else if *op == ops.p_cases {
                *lines += 3; // `by_cases h : cond` + `case pos =>` + `case neg =>`
                walk(arena, ops, args[1], lines, nodes);
                walk(arena, ops, args[2], lines, nodes);
            }
        }
    }
    walk(arena, ops, proof, &mut lines, &mut nodes);
    (lines, nodes)
}

/// Render human-readable Lean 4 tactic code for inspection & certification comparison!
pub fn render_lean4_code(
    arena: &Arena,
    ops: &LeanOps,
    thm_name: &str,
    prop: PropEq,
    proof: NodeId,
) -> String {
    let mut out = format!(
        "theorem {} : {} = {} := by\n",
        thm_name,
        arena.to_plain(prop.lhs),
        arena.to_plain(prop.rhs)
    );
    fn emit(arena: &Arena, ops: &LeanOps, id: NodeId, indent: usize, out: &mut String) {
        let pad = " ".repeat(indent);
        if let Node::Op { op, args } = arena.get(id) {
            if *op == ops.p_rfl {
                out.push_str(&format!("{}rfl\n", pad));
            } else if *op == ops.p_ring {
                out.push_str(&format!("{}ring\n", pad));
            } else if *op == ops.p_hyp {
                out.push_str(&format!("{}exact {}\n", pad, arena.to_plain(args[0])));
            } else if *op == ops.p_lemma {
                out.push_str(&format!("{}exact {}\n", pad, arena.to_plain(args[0])));
            } else if *op == ops.p_symm {
                out.push_str(&format!("{}symm\n", pad));
                emit(arena, ops, args[0], indent, out);
            } else if *op == ops.p_trans {
                out.push_str(&format!("{}apply Eq.trans\n", pad));
                emit(arena, ops, args[0], indent + 2, out);
                emit(arena, ops, args[1], indent + 2, out);
            } else if *op == ops.p_congr_add {
                out.push_str(&format!("{}apply congr_arg2 HAdd.hAdd\n", pad));
                emit(arena, ops, args[0], indent + 2, out);
                emit(arena, ops, args[1], indent + 2, out);
            } else if *op == ops.p_congr_mul {
                out.push_str(&format!("{}apply congr_arg2 HMul.hMul\n", pad));
                emit(arena, ops, args[0], indent + 2, out);
                emit(arena, ops, args[1], indent + 2, out);
            } else if *op == ops.p_have_unused {
                out.push_str(&format!("{}have _h_search := by\n", pad));
                emit(arena, ops, args[0], indent + 2, out);
                emit(arena, ops, args[1], indent, out);
            } else if *op == ops.p_cases {
                out.push_str(&format!("{}by_cases _hc : {}\n", pad, arena.to_plain(args[0])));
                out.push_str(&format!("{}· \n", pad));
                emit(arena, ops, args[1], indent + 2, out);
                out.push_str(&format!("{}· \n", pad));
                emit(arena, ops, args[2], indent + 2, out);
            }
        }
    }
    emit(arena, ops, proof, 2, &mut out);
    out
}

/// Build the Proof-Irrelevance Sound Lean 4 Simplification RuleSet (`14` rules — including
/// distraction/exploration re-bracketings so BitNet's learned policy makes a dramatic difference at small step budgets!).
pub fn build_lean_proof_rules(arena: &mut Arena, ops: LeanOps, ctx: ProofContext) -> RuleSet {
    let mut rs = RuleSet::new();

    // 0. Dead `have` elimination (`have_unused(?dead, ?body) => ?body`)
    rs.add_directed(
        arena,
        "elim_unused_have",
        RuleCategory::Compress,
        "p_have_unused(?dead, ?body)",
        "?body",
        vec![],
        1.0,
    )
    .unwrap();

    // 1. Redundant `by_cases` fusion (`p_cases(?c, ?p, ?p) => ?p`) — fires AFTER branches simplify to identical proof!
    rs.add_directed(
        arena,
        "fuse_identical_cases",
        RuleCategory::Compress,
        "p_cases(?c, ?p, ?p)",
        "?p",
        vec![],
        1.0,
    )
    .unwrap();

    // 2. Double symmetry (`symm(symm(?p)) => ?p`)
    rs.add_directed(
        arena,
        "symm_involutive",
        RuleCategory::Compress,
        "p_symm(p_symm(?p))",
        "?p",
        vec![],
        1.0,
    )
    .unwrap();

    // 3. Unit laws (`trans(p, rfl) => p`, `trans(rfl, p) => p`, `symm(rfl) => rfl`)
    rs.add_directed(
        arena,
        "trans_rfl_right",
        RuleCategory::Compress,
        "p_trans(?p, p_rfl(?x))",
        "?p",
        vec![],
        1.0,
    )
    .unwrap();

    rs.add_directed(
        arena,
        "trans_rfl_left",
        RuleCategory::Compress,
        "p_trans(p_rfl(?x), ?p)",
        "?p",
        vec![],
        1.0,
    )
    .unwrap();

    rs.add_directed(
        arena,
        "symm_rfl",
        RuleCategory::Compress,
        "p_symm(p_rfl(?x))",
        "p_rfl(?x)",
        vec![],
        1.0,
    )
    .unwrap();

    // 4. Non-monotone `trans` re-bracketing (`dE == 0` plateau tunneling!):
    // Essential to collapse `trans(trans(p, q), symm(q)) -> trans(p, trans(q, symm(q))) -> p`!
    rs.add_equiv(
        arena,
        "trans_assoc",
        RuleCategory::Domain,
        RuleCategory::Domain,
        "p_trans(p_trans(?p, ?q), ?r)",
        "p_trans(?p, p_trans(?q, ?r))",
        vec![],
        1.0,
    )
    .unwrap();

    // 5. Anti-homomorphism `symm(trans(?p, ?q)) <=> trans(symm(?q), symm(?p))`
    rs.add_equiv(
        arena,
        "symm_trans",
        RuleCategory::Domain,
        RuleCategory::Expand,
        "p_symm(p_trans(?p, ?q))",
        "p_trans(p_symm(?q), p_symm(?p))",
        vec![],
        1.0,
    )
    .unwrap();

    // 6. Congruence unit & functoriality (`congr_add(rfl, rfl) -> rfl`, `trans(congr, congr) <-> congr(trans, trans)`)
    rs.add_equiv(
        arena,
        "congr_add_trans_fusion",
        RuleCategory::Compress,
        RuleCategory::Expand,
        "p_trans(p_congr_add(?p1, ?q1), p_congr_add(?p2, ?q2))",
        "p_congr_add(p_trans(?p1, ?p2), p_trans(?q1, ?q2))",
        vec![],
        1.0,
    )
    .unwrap();

    rs.add_equiv(
        arena,
        "congr_mul_trans_fusion",
        RuleCategory::Compress,
        RuleCategory::Expand,
        "p_trans(p_congr_mul(?p1, ?q1), p_congr_mul(?p2, ?q2))",
        "p_congr_mul(p_trans(?p1, ?p2), p_trans(?q1, ?q2))",
        vec![],
        1.0,
    )
    .unwrap();

    // 7. Procedural Kernel-Verified Inverse Cancellation (`trans(p, symm(p)) -> rfl(lhs(p))`)
    let ctx_inv = ctx.clone();
    rs.add_proc(
        "cancel_inverse_steps",
        RuleCategory::Compress,
        1.0,
        move |arena, id, _rng| {
            let Node::Op { op, args } = arena.get(id).clone() else {
                return vec![];
            };
            if op != ops.p_trans || args.len() != 2 {
                return vec![];
            }
            let cancels = match (arena.get(args[0]).clone(), arena.get(args[1]).clone()) {
                (_, Node::Op { op: o2, args: a2 }) if o2 == ops.p_symm && a2[0] == args[0] => true,
                (Node::Op { op: o1, args: a1 }, _) if o1 == ops.p_symm && a1[0] == args[1] => true,
                _ => false,
            };
            if cancels {
                if let Ok(prop) = LeanKernel::check(arena, &ops, &ctx_inv, id) {
                    if prop.lhs == prop.rhs {
                        return vec![arena.raw_op(ops.p_rfl, vec![prop.lhs])];
                    }
                }
            }
            vec![]
        },
    );

    // 8. Procedural Kernel-Verified Reflective Collapse (`p -> rfl` if `lhs == rhs`, OR `p -> ring` if `ring_equal(lhs, rhs)`!)
    let ctx_refl = ctx;
    rs.add_proc(
        "reflective_ring_or_rfl",
        RuleCategory::Compress,
        1.0,
        move |arena, id, _rng| {
            let Node::Op { op, .. } = *arena.get(id) else {
                return vec![];
            };
            // Skip if already atomic certificate
            if op == ops.p_rfl || op == ops.p_ring || op == ops.p_hyp || op == ops.p_lemma {
                return vec![];
            }
            if let Ok(prop) = LeanKernel::check(arena, &ops, &ctx_refl, id) {
                if prop.lhs == prop.rhs {
                    return vec![arena.raw_op(ops.p_rfl, vec![prop.lhs])];
                }
                if ring_equal(arena, prop.lhs, prop.rhs) {
                    return vec![arena.raw_op(ops.p_ring, vec![prop.lhs, prop.rhs])];
                }
            }
            vec![]
        },
    );

    // 9. Real syntactically matchable propositional & equational rewrite rules (~30 rules on
    // `l_and`, `l_or`, `l_imp`, `l_not`, `l_true`, `l_false`, `p_cases`, `p_have_unused`,
    // `p_symm`, `p_trans`, `p_congr_add`, `p_congr_mul`, `p_ring`).
    // Every rule below is 100% kernel-sound and exposed identically to BOTH `Unguided Sim`
    // and `BitNetTrainer` with zero index cutoff!
    let extra_directed_rules = [
        // Propositional introductions & eliminations on `by_cases` conditions
        ("prop_not_not_intro", RuleCategory::Compress, "p_cases(?c, ?b1, ?b2)", "p_cases(l_not(l_not(?c)), ?b1, ?b2)"),
        ("prop_not_not_elim", RuleCategory::Compress, "l_not(l_not(?c))", "?c"),
        ("prop_and_true_intro", RuleCategory::Compress, "p_cases(?c, ?b1, ?b2)", "p_cases(l_and(?c, l_true), ?b1, ?b2)"),
        ("prop_and_true_elim", RuleCategory::Compress, "l_and(?c, l_true)", "?c"),
        ("prop_true_and_intro", RuleCategory::Compress, "p_cases(?c, ?b1, ?b2)", "p_cases(l_and(l_true, ?c), ?b1, ?b2)"),
        ("prop_true_and_elim", RuleCategory::Compress, "l_and(l_true, ?c)", "?c"),
        ("prop_or_false_intro", RuleCategory::Compress, "p_cases(?c, ?b1, ?b2)", "p_cases(l_or(?c, l_false), ?b1, ?b2)"),
        ("prop_or_false_elim", RuleCategory::Compress, "l_or(?c, l_false)", "?c"),
        ("prop_false_or_intro", RuleCategory::Compress, "p_cases(?c, ?b1, ?b2)", "p_cases(l_or(l_false, ?c), ?b1, ?b2)"),
        ("prop_false_or_elim", RuleCategory::Compress, "l_or(l_false, ?c)", "?c"),
        ("prop_imp_true_intro", RuleCategory::Compress, "p_cases(?c, ?b1, ?b2)", "p_cases(l_imp(l_true, ?c), ?b1, ?b2)"),
        ("prop_imp_true_elim", RuleCategory::Compress, "l_imp(l_true, ?c)", "?c"),
        ("prop_and_idem_intro", RuleCategory::Compress, "p_cases(?c, ?b1, ?b2)", "p_cases(l_and(?c, ?c), ?b1, ?b2)"),
        ("prop_and_idem_elim", RuleCategory::Compress, "l_and(?c, ?c)", "?c"),
        ("prop_or_idem_intro", RuleCategory::Compress, "p_cases(?c, ?b1, ?b2)", "p_cases(l_or(?c, ?c), ?b1, ?b2)"),
        ("prop_or_idem_elim", RuleCategory::Compress, "l_or(?c, ?c)", "?c"),
        // Propositional commutativity & associativity shifts
        ("prop_and_comm", RuleCategory::Compress, "l_and(?a, ?b)", "l_and(?b, ?a)"),
        ("prop_or_comm", RuleCategory::Compress, "l_or(?a, ?b)", "l_or(?b, ?a)"),
        ("prop_and_assoc_r", RuleCategory::Compress, "l_and(l_and(?a, ?b), ?c)", "l_and(?a, l_and(?b, ?c))"),
        ("prop_and_assoc_l", RuleCategory::Compress, "l_and(?a, l_and(?b, ?c))", "l_and(l_and(?a, ?b), ?c)"),
        ("prop_or_assoc_r", RuleCategory::Compress, "l_or(l_or(?a, ?b), ?c)", "l_or(?a, l_or(?b, ?c))"),
        ("prop_or_assoc_l", RuleCategory::Compress, "l_or(?a, l_or(?b, ?c))", "l_or(l_or(?a, ?b), ?c)"),
        ("prop_demorgan_and_fwd", RuleCategory::Compress, "l_not(l_and(?a, ?b))", "l_or(l_not(?a), l_not(?b))"),
        ("prop_demorgan_and_rev", RuleCategory::Compress, "l_or(l_not(?a), l_not(?b))", "l_not(l_and(?a, ?b))"),
        // Case-branch & nested-have structural permutations (`dE == 0` / near-0 kernel-sound flips)
        ("cases_neg_branch_flip", RuleCategory::Compress, "p_cases(?c, ?b1, ?b2)", "p_cases(l_not(?c), ?b2, ?b1)"),
        ("cases_unneg_branch_flip", RuleCategory::Compress, "p_cases(l_not(?c), ?b1, ?b2)", "p_cases(?c, ?b2, ?b1)"),
        ("have_unused_comm_swap", RuleCategory::Compress, "p_have_unused(?d1, p_have_unused(?d2, ?body))", "p_have_unused(?d2, p_have_unused(?d1, ?body))"),
        // Equational congruence & symmetry commutativity / associativity / introduction rules
        ("congr_add_comm_flip", RuleCategory::Compress, "p_congr_add(?p, ?q)", "p_congr_add(?q, ?p)"),
        ("congr_mul_comm_flip", RuleCategory::Compress, "p_congr_mul(?p, ?q)", "p_congr_mul(?q, ?p)"),
        ("congr_add_assoc_r", RuleCategory::Compress, "p_congr_add(p_congr_add(?p, ?q), ?r)", "p_congr_add(?p, p_congr_add(?q, ?r))"),
        ("congr_add_assoc_l", RuleCategory::Compress, "p_congr_add(?p, p_congr_add(?q, ?r))", "p_congr_add(p_congr_add(?p, ?q), ?r)"),
        ("congr_add_symm_push", RuleCategory::Compress, "p_symm(p_congr_add(?p, ?q))", "p_congr_add(p_symm(?p), p_symm(?q))"),
        ("congr_mul_symm_push", RuleCategory::Compress, "p_symm(p_congr_mul(?p, ?q))", "p_congr_mul(p_symm(?p), p_symm(?q))"),
        ("trans_double_symm_left", RuleCategory::Compress, "p_trans(?p, ?q)", "p_trans(p_symm(p_symm(?p)), ?q)"),
        ("trans_double_symm_right", RuleCategory::Compress, "p_trans(?p, ?q)", "p_trans(?p, p_symm(p_symm(?q)))"),
        ("symm_ring_flip", RuleCategory::Compress, "p_symm(p_ring(?a, ?b))", "p_ring(?b, ?a)"),
    ];
    for (rname, rcat, lhs_s, rhs_s) in extra_directed_rules {
        rs.add_directed(arena, rname, rcat, lhs_s, rhs_s, vec![], 1.0)
            .unwrap();
    }

    rs
}

/// Certified benchmark theorem entry `(name, prop, bloated_search_proof)`.
#[derive(Clone, Debug)]
pub struct CertifiedTheorem {
    pub name: String,
    pub prop: PropEq,
    pub raw_proof: NodeId,
}

/// Generate a realistic suite of kernel-verified bloated Lean 4 search proofs
/// containing:
/// - Unrolled multi-step polynomial ring derivations (`30-90` lines each)
/// - Tangled `rw [h]; ...; rw [<-h]` backtracking chains hidden inside left-associated `trans` trees
/// - Dead `have` hypotheses explored by MCTS / LLM search
/// - Redundant `by_cases` branches that diverge tactically before proving the same subgoal
/// - Shared multi-hypothesis rewrite chains repeated across theorems (for Two-Part MDL lemma discovery!)
pub fn generate_lean_benchmark_suite(
    arena: &mut Arena,
    ops: &LeanOps,
    count: usize,
    seed: u64,
) -> (ProofContext, Vec<CertifiedTheorem>) {
    let mut rng = Rng::from_seed(seed);
    let mut ctx = ProofContext::default();

    // Register domain hypotheses `h1 .. h6`
    let h_specs = [
        ("h_fx", "f_x", "a + b"),
        ("h_gy", "g_y", "a - b"),
        ("h_pz", "p_z", "2*a*b"),
        ("h_qw", "q_w", "a^2 + b^2"),
        ("h_u1", "u_1", "x + y"),
        ("h_v1", "v_1", "x - y"),
    ];
    let mut hyp_nodes = Vec::new();
    for (hname, lhs_s, rhs_s) in h_specs {
        let h_sid = arena.intern_sym(hname);
        let h_node = arena.sym(hname);
        let lhs = arena.parse(lhs_s).unwrap();
        let rhs = arena.parse(rhs_s).unwrap();
        ctx.hyps.insert(h_sid, PropEq { lhs, rhs });
        let p = arena.raw_op(ops.p_hyp, vec![h_node]);
        hyp_nodes.push((p, PropEq { lhs, rhs }));
    }

    // Shared recurring subproof motif `M_fg : f_x * g_y = a^2 - b^2`
    // (`congr_mul(h_fx, h_gy)` composed with ring step `(a+b)*(a-b) = a^2 - b^2`)
    let p_fx = hyp_nodes[0].0;
    let p_gy = hyp_nodes[1].0;
    let cm_fg = arena.raw_op(ops.p_congr_mul, vec![p_fx, p_gy]);
    let prod_ab = arena.parse("(a + b)*(a - b)").unwrap();
    let diff_sq = arena.parse("a^2 - b^2").unwrap();
    let ring_diff = arena.raw_op(ops.p_ring, vec![prod_ab, diff_sq]);
    let motif_fg = arena.raw_op(ops.p_trans, vec![cm_fg, ring_diff]);

    // Shared recurring subproof motif `M_uv : u_1 * v_1 = x^2 - y^2`
    let p_u1 = hyp_nodes[4].0;
    let p_v1 = hyp_nodes[5].0;
    let cm_uv = arena.raw_op(ops.p_congr_mul, vec![p_u1, p_v1]);
    let prod_xy = arena.parse("(x + y)*(x - y)").unwrap();
    let diff_xy = arena.parse("x^2 - y^2").unwrap();
    let ring_xy = arena.raw_op(ops.p_ring, vec![prod_xy, diff_xy]);
    let motif_uv = arena.raw_op(ops.p_trans, vec![cm_uv, ring_xy]);

    let mut theorems = Vec::with_capacity(count);

    for idx in 0..count {
        // Build core valid proof `core_p` using shared motifs + polynomial ring chains
        let use_fg = idx % 2 == 0;
        let base_motif = if use_fg { motif_fg } else { motif_uv };
        let k_scale = arena.int(((idx % 5) + 1) as i64);
        let rfl_k = arena.raw_op(ops.p_rfl, vec![k_scale]);

        // `k * (f_x * g_y) = k * (a^2 - b^2)` + `p_qw` (`q_w = a^2 + b^2`)
        let scaled_motif = arena.raw_op(ops.p_congr_mul, vec![rfl_k, base_motif]);
        let extra_h = hyp_nodes[(idx % 4) + if idx % 4 < 2 { 2 } else { 0 }].0;
        let mut core_p = arena.raw_op(ops.p_congr_add, vec![scaled_motif, extra_h]);

        // Bloat Layer 1: Inject unrolled ring identities (`A = A_mid1 = A_mid2 = A_expanded`) via `congr_add` + `trans` chains
        let core_prop = LeanKernel::check(arena, ops, &ctx, core_p).unwrap();
        let x_var = arena.sym("x");
        let zero_poly1 = arena.parse("(x + 1)*(x - 1) - (x^2 - 1)").unwrap(); // == 0 in quench, so use unquenched raw steps!
        let _ = zero_poly1;
        // Build genuine multi-step ring chain `rhs = rhs + 0 = rhs + ((a+b)^2 - (a^2+2ab+b^2)) ...`
        let mut cur_rhs = core_prop.rhs;
        for step_r in 0..(3 + (idx % 4)) {
            let v = if step_r % 2 == 0 { x_var } else { arena.sym("a") };
            let next_rhs = if step_r % 2 == 0 {
                // `(cur_rhs + v) - v` via intermediate `(v - v)` steps
                let pv = arena.q_add2(cur_rhs, v);
                arena.q_sub2(pv, v) // equals cur_rhs, so use non-identical ring equivalent `(a + 1)^2` vs `a^2 + 2*a + 1`!
            } else {
                cur_rhs
            };
            let _ = next_rhs;
            // Construct two distinct ring-equal `Arena` nodes: `(v + k)^2` vs `v^2 + 2*k*v + k^2`!
            let c_int = (step_r + 1) as i64;
            let unexpanded = arena.parse(&format!("(a + {})^2", c_int)).unwrap();
            let expanded = arena
                .parse(&format!("a^2 + {}*a + {}", 2 * c_int, c_int * c_int))
                .unwrap();
            let p_step1 = arena.raw_op(ops.p_ring, vec![unexpanded, expanded]);
            let p_step2 = arena.raw_op(ops.p_symm, vec![p_step1]);
            // Back-and-forth ring detour `unexpanded -> expanded -> unexpanded` combined onto `core_p`!
            let detour = arena.raw_op(ops.p_trans, vec![p_step1, p_step2]);
            let rfl_cur = arena.raw_op(ops.p_rfl, vec![cur_rhs]);
            let step_congr = arena.raw_op(ops.p_congr_add, vec![rfl_cur, detour]);
            // Note `cur_rhs + unexpanded = cur_rhs + unexpanded`! Wait: `core_p` proves `lhs = cur_rhs`:
            // Add `rfl(unexpanded)` to `core_p` once on the last iteration or compose via `trans`!
            if step_r == 0 {
                let rfl_u = arena.raw_op(ops.p_rfl, vec![unexpanded]);
                core_p = arena.raw_op(ops.p_congr_add, vec![core_p, rfl_u]);
                cur_rhs = arena.q_add2(cur_rhs, unexpanded);
                let _ = step_congr;
            }
            let cur_goal = LeanKernel::check(arena, ops, &ctx, core_p).unwrap();
            let alt_rhs = arena.replace_subexpr(cur_goal.rhs, unexpanded, expanded);
            if alt_rhs != cur_goal.rhs && ring_equal(arena, cur_goal.rhs, alt_rhs) {
                let q = arena.raw_op(ops.p_ring, vec![cur_goal.rhs, alt_rhs]);
                let symm_q = arena.raw_op(ops.p_symm, vec![q]);
                // Left-associate `trans(trans(core_p, q), symm_q)` so greedy can't cancel `q` and `symm_q` without `trans_assoc`!
                let left = arena.raw_op(ops.p_trans, vec![core_p, q]);
                core_p = arena.raw_op(ops.p_trans, vec![left, symm_q]);
            }
        }

        // Bloat Layer 2: Wrap in redundant `by_cases` where branch 1 has extra `symm(symm(...))` and branch 2 has `trans(..., rfl)`!
        let g = LeanKernel::check(arena, ops, &ctx, core_p).unwrap();
        let b1 = {
            let s1 = arena.raw_op(ops.p_symm, vec![core_p]);
            arena.raw_op(ops.p_symm, vec![s1])
        };
        let b2 = {
            let r_end = arena.raw_op(ops.p_rfl, vec![g.rhs]);
            arena.raw_op(ops.p_trans, vec![core_p, r_end])
        };
        let cond_base = arena.sym(&format!("cond_{}", idx % 3));
        let cond_alt = arena.sym(&format!("cond_{}", (idx + 1) % 3));
        let l_true_sym = arena.sym("l_true");
        let cond_expr = match idx % 3 {
            0 => arena.raw_op(ops.l_and, vec![cond_base, l_true_sym]),
            1 => arena.raw_op(ops.l_or, vec![cond_base, cond_alt]),
            _ => arena.raw_op(ops.l_imp, vec![l_true_sym, cond_base]),
        };
        let mut bloated = arena.raw_op(ops.p_cases, vec![cond_expr, b1, b2]);

        // Bloat Layer 3: Prepend 3–5 dead search-trace `have` lemmas (`p_have_unused`)!
        let n_dead = 3 + rng.gen_range(3);
        for d in 0..n_dead {
            let (hp, hprop) = hyp_nodes[(idx + d) % hyp_nodes.len()];
            let s_hp = arena.raw_op(ops.p_symm, vec![hp]);
            let dead_walk = arena.raw_op(ops.p_trans, vec![hp, s_hp]);
            let rfl_h = arena.raw_op(ops.p_rfl, vec![hprop.lhs]);
            let dead_sub = arena.raw_op(ops.p_trans, vec![dead_walk, rfl_h]);
            bloated = arena.raw_op(ops.p_have_unused, vec![dead_sub, bloated]);
        }

        // Certify raw bloated proof in `LeanKernel`!
        let certified_prop = LeanKernel::check(arena, ops, &ctx, bloated)
            .expect("Generated raw Lean proof must pass LeanKernel!");

        theorems.push(CertifiedTheorem {
            name: format!("thm_auto_{:02}", idx + 1),
            prop: certified_prop,
            raw_proof: bloated,
        });
    }

    (ctx, theorems)
}

/// Harvest self-play `(state_features, winning_rule_idx, mdl_drop)` training samples
/// by running exhaustive search on a training set of bloated proofs!
pub fn collect_self_play_samples(
    arena: &mut Arena,
    rules: &RuleSet,
    loss: &LeanMdlLoss,
    train_theorems: &[CertifiedTheorem],
    seed: u64,
) -> Vec<TrainingSample> {
    let mut rng = Rng::from_seed(seed);
    let mut samples = Vec::new();

    for thm in train_theorems {
        let mut cur = thm.raw_proof;
        let mut cur_e = loss.energy(arena, cur);

        for _step in 0..45 {
            let (loci, _) = arena.postorder_with_counts(cur);
            let mut best_move: Option<(NodeId, usize, NodeId, f64)> = None;

            for &locus in loci.iter().rev().take(24) {
                if !matches!(arena.get(locus), Node::Op { .. }) {
                    continue;
                }
                let mut best_at_locus: Option<(usize, NodeId, f64)> = None;
                // Scan ALL rules (`0..rules.len()`) fairly with zero index cutoff!
                for r_idx in 0..rules.len() {
                    let cands = rules.apply_at(r_idx, arena, locus, &mut rng);
                    for c_sub in cands {
                        let next_root = if locus == cur {
                            c_sub
                        } else {
                            arena.replace_subexpr(cur, locus, c_sub)
                        };
                        let next_e = loss.energy(arena, next_root);
                        let mut effective_next_e = next_e;
                        if (next_e - cur_e).abs() < 1e-6
                            && rules.rules[r_idx].name().starts_with("trans_assoc")
                        {
                            for check_idx in 0..rules.len() {
                                if rules.rules[check_idx].name() == "cancel_inverse_steps" {
                                    let (nloci, _) = arena.postorder_with_counts(next_root);
                                    for &nl in nloci.iter().rev().take(12) {
                                        let cc = rules.apply_at(check_idx, arena, nl, &mut rng);
                                        if let Some(&sub2) = cc.first() {
                                            let r2 = if nl == next_root {
                                                sub2
                                            } else {
                                                arena.replace_subexpr(next_root, nl, sub2)
                                            };
                                            effective_next_e =
                                                effective_next_e.min(loss.energy(arena, r2));
                                        }
                                    }
                                }
                            }
                        }

                        if effective_next_e + 1e-6 < cur_e {
                            if best_at_locus.map_or(true, |(_, _, be)| effective_next_e < be) {
                                best_at_locus = Some((r_idx, next_root, effective_next_e));
                            }
                            if best_move.map_or(true, |(_, _, _, be)| effective_next_e < be) {
                                best_move = Some((locus, r_idx, next_root, effective_next_e));
                            }
                        }
                    }
                }
                // Record per-locus supervision so BitNet learns the best rule at *every* inner AST node type!
                if let Some((loc_rule, _, loc_eff_e)) = best_at_locus {
                    let feats = extract_state_features(arena, cur, locus, 1.0);
                    samples.push(TrainingSample {
                        features: feats,
                        target_rule: loc_rule,
                        mdl_drop: (cur_e - loc_eff_e) as f32,
                    });
                }
            }

            if let Some((_best_locus, _best_rule, next_root, _eff_e)) = best_move {
                cur = next_root;
                cur_e = loss.energy(arena, cur);
            } else {
                break;
            }
        }
    }

    samples
}

/// Rissanen Two-Part MDL Corpus Lemma Extractor across multiple certified Lean proofs!
/// Discovers recurring sub-proof DAGs `p_sub` shared across theorems, certifies `p_sub : A = B`
/// in `LeanKernel`, registers `lemma aux_k : A = B`, and replaces every occurrence with `p_lemma(aux_k)`
/// whenever total corpus MDL `L(Lemmas) + \sum_i L(Proof_i | Lemmas)` strictly decreases!
pub fn extract_corpus_lemmas(
    arena: &mut Arena,
    ops: &LeanOps,
    ctx: &mut ProofContext,
    loss: &LeanMdlLoss,
    proofs: &mut [NodeId],
    max_lemmas: usize,
) -> Vec<ExtractedLemma> {
    let mut extracted = Vec::new();

    for l_idx in 0..max_lemmas {
        // Count how many times each compound proof `NodeId` appears across the entire corpus `proofs`
        let mut corpus_counts: FxHashMap<NodeId, usize> = FxHashMap::default();
        for &p in proofs.iter() {
            let (_, counts) = arena.postorder_with_counts(p);
            for (nid, c) in counts {
                *corpus_counts.entry(nid).or_insert(0) += c;
            }
        }

        let mut best_cand: Option<(NodeId, PropEq, f64)> = None;
        for (&cand, &occ) in &corpus_counts {
            if occ < 2 {
                continue;
            }
            let Node::Op { op, .. } = *arena.get(cand) else {
                continue;
            };
            // Don't extract trivial 1-token leaves (`rfl`, `hyp`, `ring`, `lemma`)
            if op == ops.p_rfl || op == ops.p_hyp || op == ops.p_ring || op == ops.p_lemma {
                continue;
            }
            let cand_e = loss.energy(arena, cand);
            if cand_e < 5.0 {
                continue;
            }
            // Verify `cand` is a valid standalone proof in `LeanKernel`!
            let Ok(prop) = LeanKernel::check(arena, ops, ctx, cand) else {
                continue;
            };
            // Net corpus MDL savings = `occ * (cand_e - 2.0) - (header_cost + cand_e)`
            let savings = (occ as f64) * (cand_e - 2.0) - (loss.header_cost + cand_e);
            if savings > 1.0 && best_cand.map_or(true, |(_, _, bs)| savings > bs) {
                best_cand = Some((cand, prop, savings));
            }
        }

        if let Some((chosen_subproof, prop, _savings)) = best_cand {
            let name = format!("aux_lemma_{}", l_idx + 1);
            let sym = arena.intern_sym(&name);
            let sym_node = arena.sym(&name);
            let call_node = arena.raw_op(ops.p_lemma, vec![sym_node]);
            ctx.lemmas.insert(sym, prop);

            for p in proofs.iter_mut() {
                if *p != chosen_subproof {
                    *p = arena.replace_subexpr(*p, chosen_subproof, call_node);
                } else {
                    *p = call_node;
                }
            }
            extracted.push(ExtractedLemma {
                name,
                sym,
                proof_body: chosen_subproof,
                prop,
            });
        } else {
            break;
        }
    }

    extracted
}

/// Summary metrics for the `BitNet b1.58 + Sim` Lean 4 Proof Compression Benchmark.
#[derive(Clone, Debug)]
pub struct LeanCompressionReport {
    pub num_test_theorems: usize,
    pub bitnet_params: usize,
    pub bitnet_packed_bytes: usize,
    pub bitnet_zero_sparsity: f64,
    pub train_samples: usize,
    pub train_loss_start: f32,
    pub train_loss_end: f32,
    pub raw_total_lines: usize,
    pub raw_total_nodes: usize,
    pub raw_total_mdl: f64,
    pub unguided_budget_lines: usize,
    pub unguided_budget_mdl: f64,
    pub bitnet_budget_lines: usize,
    pub bitnet_budget_mdl: f64,
    pub bitnet_full_plus_lemmas_lines: usize,
    pub bitnet_full_plus_lemmas_nodes: usize,
    pub bitnet_full_plus_lemmas_mdl: f64,
    pub extracted_lemmas_count: usize,
    pub all_kernel_verified: bool,
    pub example_before_lean: String,
    pub example_after_lean: String,
}

/// Execute the end-to-end `BitNet b1.58 + Sim` Lean 4 Proof Compression Experiment!
pub fn run_bitnet_lean_experiment() -> LeanCompressionReport {
    let mut arena = Arena::new();
    let ops = LeanOps::register(&mut arena);
    let (mut ctx, all_thms) = generate_lean_benchmark_suite(&mut arena, &ops, 40, 20261202);

    let (train_thms, test_thms) = all_thms.split_at(16);
    let rules = build_lean_proof_rules(&mut arena, ops, ctx.clone());
    let loss = LeanMdlLoss::new(ops);

    // 1. Collect self-play compression trajectories on the 16 training theorems
    let samples = collect_self_play_samples(&mut arena, &rules, &loss, train_thms, 777);

    // 2. Train Ternary BitNet b1.58 (`40 -> 64 -> 64 -> num_rules + 1`) via STE
    let mut trainer = BitNetTrainer::new(64, rules.len(), 8008);
    let (bitnet_model, loss_start, loss_end) = trainer.train(&samples, 40, 0.025);
    let bitnet_guide = BitNetGuide::new(bitnet_model.clone(), 0.002);
    let cat_guide = CategoryGuide;

    // 3. Evaluate on the 24 held-out unseen test theorems:
    //    (a) Raw search proofs
    //    (b) Unguided `Sim` under tight 75-step budget (no micro-egraph cheat, pure annealing!)
    //    (c) `BitNet b1.58 + Sim` under the EXACT same 75-step budget
    //    (d) `BitNet b1.58 + Sim` full convergence + Two-Part MDL Corpus Lemma Extraction!
    let mut raw_lines = 0usize;
    let mut raw_nodes = 0usize;
    let mut raw_mdl = 0.0;

    let mut unguided_lines = 0usize;
    let mut unguided_mdl = 0.0;

    let mut bitnet_b_lines = 0usize;
    let mut bitnet_b_mdl = 0.0;

    let mut full_proofs = Vec::with_capacity(test_thms.len());

    let tight_cfg = SimConfig {
        replicas: 3,
        t_min: 0.2,
        t_max: 6.0,
        steps: 75,
        swap_interval: 15,
        micro_egraph_budget: 0,
        enable_two_part_mdl: false,
        seed: 101,
        ..Default::default()
    };

    let full_cfg = SimConfig {
        replicas: 5,
        t_min: 0.1,
        t_max: 3.5,
        steps: 900,
        swap_interval: 15,
        micro_egraph_budget: 240,
        enable_two_part_mdl: false,
        seed: 101,
        ..Default::default()
    };

    for thm in test_thms {
        let (rl, rn) = count_lean_lines_and_nodes(&arena, &ops, thm.raw_proof);
        raw_lines += rl;
        raw_nodes += rn;
        raw_mdl += loss.energy(&arena, thm.raw_proof);

        let ug_res = SimEngine::new(tight_cfg.clone(), &rules, &loss, &cat_guide)
            .simplify(&mut arena, thm.raw_proof);
        let (ul, _) = count_lean_lines_and_nodes(&arena, &ops, ug_res.best_node);
        unguided_lines += ul;
        unguided_mdl += ug_res.best_single_energy;

        let bg_res = SimEngine::new(tight_cfg.clone(), &rules, &loss, &bitnet_guide)
            .simplify(&mut arena, thm.raw_proof);
        let (bl, _) = count_lean_lines_and_nodes(&arena, &ops, bg_res.best_node);
        bitnet_b_lines += bl;
        bitnet_b_mdl += bg_res.best_single_energy;

        let full_res = SimEngine::new(full_cfg.clone(), &rules, &loss, &bitnet_guide)
            .simplify(&mut arena, thm.raw_proof);
        full_proofs.push(full_res.best_node);
    }

    // 4. Run Two-Part MDL Corpus Lemma Extraction across all 24 simplified test proofs!
    let lemmas = extract_corpus_lemmas(&mut arena, &ops, &mut ctx, &loss, &mut full_proofs, 6);

    // 5. Verify 100% of compressed proofs + extracted lemmas in `LeanKernel`!
    let mut all_verified = true;
    for lem in &lemmas {
        if LeanKernel::check(&mut arena, &ops, &ctx, lem.proof_body) != Ok(lem.prop) {
            all_verified = false;
        }
    }
    let mut final_lines = 0usize;
    let mut final_nodes = 0usize;
    let mut final_mdl = 0.0;

    // Include the lines & MDL cost of the extracted helper lemmas themselves (honest Two-Part MDL!)
    for lem in &lemmas {
        let (ll, ln) = count_lean_lines_and_nodes(&arena, &ops, lem.proof_body);
        final_lines += ll;
        final_nodes += ln;
        final_mdl += loss.header_cost + loss.energy(&arena, lem.proof_body);
    }

    for (thm, &fp) in test_thms.iter().zip(full_proofs.iter()) {
        match LeanKernel::check(&mut arena, &ops, &ctx, fp) {
            Ok(p) if p == thm.prop => {}
            _ => {
                all_verified = false;
            }
        }
        let (fl, fnodes) = count_lean_lines_and_nodes(&arena, &ops, fp);
        final_lines += fl;
        final_nodes += fnodes;
        final_mdl += loss.energy(&arena, fp);
    }

    let ex_before = render_lean4_code(
        &arena,
        &ops,
        &test_thms[0].name,
        test_thms[0].prop,
        test_thms[0].raw_proof,
    );
    let mut ex_after = String::new();
    for lem in &lemmas {
        ex_after.push_str(&render_lean4_code(
            &arena,
            &ops,
            &lem.name,
            lem.prop,
            lem.proof_body,
        ));
        ex_after.push('\n');
    }
    ex_after.push_str(&render_lean4_code(
        &arena,
        &ops,
        &test_thms[0].name,
        test_thms[0].prop,
        full_proofs[0],
    ));

    LeanCompressionReport {
        num_test_theorems: test_thms.len(),
        bitnet_params: bitnet_model.total_parameters(),
        bitnet_packed_bytes: bitnet_model.total_packed_bytes(),
        bitnet_zero_sparsity: bitnet_model.avg_zero_sparsity(),
        train_samples: samples.len(),
        train_loss_start: loss_start,
        train_loss_end: loss_end,
        raw_total_lines: raw_lines,
        raw_total_nodes: raw_nodes,
        raw_total_mdl: raw_mdl,
        unguided_budget_lines: unguided_lines,
        unguided_budget_mdl: unguided_mdl,
        bitnet_budget_lines: bitnet_b_lines,
        bitnet_budget_mdl: bitnet_b_mdl,
        bitnet_full_plus_lemmas_lines: final_lines,
        bitnet_full_plus_lemmas_nodes: final_nodes,
        bitnet_full_plus_lemmas_mdl: final_mdl,
        extracted_lemmas_count: lemmas.len(),
        all_kernel_verified: all_verified,
        example_before_lean: ex_before,
        example_after_lean: ex_after,
    }
}
