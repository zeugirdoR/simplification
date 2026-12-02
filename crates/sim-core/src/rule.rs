//! Flexible Domain-Agnostic Rule System for `Sim`:
//! 1. Declarative Pattern Rules with Wildcards (`?x`), Side-Condition Guards, and
//!    Associative-Commutative (AC) subset matching inside n-ary `Add` and `Mul` nodes!
//! 2. Stochastic & Procedural Oracle Rules (`_psf`, `_pf`, polynomial `factor`, `PSLQ`, Lean tactics).

use crate::arena::{Arena, Node, NodeId, SymId};
use crate::rng::{FxHashMap, Rng};
use std::sync::Arc;

/// Role of a transformation rule across temperature regimes and BitNet policy heads.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RuleCategory {
    /// Typically reduces length (cancellations, trig identities -> constants, combining fractions).
    Compress,
    /// Factoring / partial-subset factoring (`_fa`, `_pf`, `_psf`).
    Factor,
    /// Barrier-crossing moves that may temporarily increase length (`expand`, `s2e`, `1/(1/x)`).
    Expand,
    /// Radical / power restructurings (`sqrt(a)*sqrt(b) <-> sqrt(a*b)`, `(a/b)^e <-> a^e * b^(-e)`).
    Radical,
    /// Trigonometric / exponential identities (`S2PW`, `P2SW`, `SQSW`).
    Trig,
    /// Domain-specific moves (Geometric Algebra, Number Theory ANT, Lean 4 proof refactoring).
    Domain,
}

/// Optional semantic guard on pattern wildcards so transformations strictly preserve content.
#[derive(Clone, Debug)]
pub enum RuleGuard {
    Positive(SymId),
    NonZero(SymId),
    Integer(SymId),
    NotConstant(SymId),
}

/// Declarative rewrite rule `lhs => rhs` (with AC-subset matching on top-level `Add`/`Mul`).
#[derive(Clone)]
pub struct PatternRule {
    pub name: String,
    pub category: RuleCategory,
    pub lhs: NodeId,
    pub rhs: NodeId,
    pub guards: Vec<RuleGuard>,
    pub weight: f64,
}

/// Procedural / stochastic transformation rule `fn(&mut Arena, locus, &mut Rng) -> candidates`.
pub type ProcFn = Arc<dyn Fn(&mut Arena, NodeId, &mut Rng) -> Vec<NodeId> + Send + Sync>;

#[derive(Clone)]
pub struct ProcRule {
    pub name: String,
    pub category: RuleCategory,
    pub weight: f64,
    pub func: ProcFn,
}

#[derive(Clone)]
pub enum Rule {
    Pattern(PatternRule),
    Proc(ProcRule),
}

impl Rule {
    pub fn name(&self) -> &str {
        match self {
            Rule::Pattern(r) => &r.name,
            Rule::Proc(r) => &r.name,
        }
    }

    pub fn category(&self) -> RuleCategory {
        match self {
            Rule::Pattern(r) => r.category,
            Rule::Proc(r) => r.category,
        }
    }

    pub fn base_weight(&self) -> f64 {
        match self {
            Rule::Pattern(r) => r.weight,
            Rule::Proc(r) => r.weight,
        }
    }
}

/// Composable collection of domain transformations (`_TL` in `sim.sage`, elevated).
#[derive(Clone, Default)]
pub struct RuleSet {
    pub rules: Vec<Rule>,
}

impl RuleSet {
    pub fn new() -> Self {
        Self { rules: Vec::new() }
    }

    pub fn len(&self) -> usize {
        self.rules.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rules.is_empty()
    }

    pub fn merge(&mut self, other: RuleSet) {
        self.rules.extend(other.rules);
    }

    /// Add a directed rewrite rule `lhs_str => rhs_str` (valid for equalities or directed bounds).
    pub fn add_directed(
        &mut self,
        arena: &mut Arena,
        name: &str,
        category: RuleCategory,
        lhs_str: &str,
        rhs_str: &str,
        guards: Vec<RuleGuard>,
        weight: f64,
    ) -> Result<(), String> {
        let lhs = arena.parse(lhs_str)?;
        let rhs = arena.parse(rhs_str)?;
        self.rules.push(Rule::Pattern(PatternRule {
            name: name.to_string(),
            category,
            lhs,
            rhs,
            guards,
            weight,
        }));
        Ok(())
    }

    /// Add a bidirectional equivalence `lhs_str <=> rhs_str`.
    pub fn add_equiv(
        &mut self,
        arena: &mut Arena,
        name: &str,
        fwd_cat: RuleCategory,
        rev_cat: RuleCategory,
        lhs_str: &str,
        rhs_str: &str,
        guards: Vec<RuleGuard>,
        weight: f64,
    ) -> Result<(), String> {
        let lhs = arena.parse(lhs_str)?;
        let rhs = arena.parse(rhs_str)?;
        self.rules.push(Rule::Pattern(PatternRule {
            name: format!("{}_fwd", name),
            category: fwd_cat,
            lhs,
            rhs,
            guards: guards.clone(),
            weight,
        }));
        self.rules.push(Rule::Pattern(PatternRule {
            name: format!("{}_rev", name),
            category: rev_cat,
            lhs: rhs,
            rhs: lhs,
            guards,
            weight: weight * 0.75,
        }));
        Ok(())
    }

    pub fn add_proc<F>(
        &mut self,
        name: &str,
        category: RuleCategory,
        weight: f64,
        func: F,
    ) where
        F: Fn(&mut Arena, NodeId, &mut Rng) -> Vec<NodeId> + Send + Sync + 'static,
    {
        self.rules.push(Rule::Proc(ProcRule {
            name: name.to_string(),
            category,
            weight,
            func: Arc::new(func),
        }));
    }

    /// Apply rule `rule_idx` at subexpression `locus`, returning quenched distinct candidate rewrites.
    pub fn apply_at(
        &self,
        rule_idx: usize,
        arena: &mut Arena,
        locus: NodeId,
        rng: &mut Rng,
    ) -> Vec<NodeId> {
        match &self.rules[rule_idx] {
            Rule::Pattern(pr) => apply_pattern_rule(pr, arena, locus, rng),
            Rule::Proc(pr) => {
                let raw = (pr.func)(arena, locus, rng);
                let mut out = Vec::with_capacity(raw.len());
                for c in raw {
                    let qc = arena.quench(c);
                    if qc != locus && !out.contains(&qc) {
                        out.push(qc);
                    }
                }
                out
            }
        }
    }
}

fn is_wildcard(arena: &Arena, sid: SymId) -> bool {
    arena.sym_name(sid).starts_with('?')
}

fn check_guards(
    arena: &Arena,
    guards: &[RuleGuard],
    bindings: &FxHashMap<SymId, NodeId>,
) -> bool {
    for g in guards {
        match g {
            RuleGuard::Positive(w) => {
                let Some(&val) = bindings.get(w) else { return false };
                if !arena.is_provably_positive(val) {
                    return false;
                }
            }
            RuleGuard::NonZero(w) => {
                let Some(&val) = bindings.get(w) else { return false };
                if !arena.is_provably_nonzero(val) {
                    return false;
                }
            }
            RuleGuard::Integer(w) => {
                let Some(&val) = bindings.get(w) else { return false };
                let ok = match arena.get(val) {
                    Node::Rat(r) => r.is_integer(),
                    Node::Sym(sid) => arena.sym_assumptions(*sid).integer,
                    _ => false,
                };
                if !ok {
                    return false;
                }
            }
            RuleGuard::NotConstant(w) => {
                let Some(&val) = bindings.get(w) else { return false };
                if matches!(arena.get(val), Node::Rat(_)) {
                    return false;
                }
            }
        }
    }
    true
}

fn instantiate_pattern(
    arena: &mut Arena,
    pat: NodeId,
    bindings: &FxHashMap<SymId, NodeId>,
) -> NodeId {
    match arena.get(pat).clone() {
        Node::Rat(_) => pat,
        Node::Sym(sid) => {
            if let Some(&bound) = bindings.get(&sid) {
                bound
            } else {
                pat
            }
        }
        Node::Add(xs) => {
            let args: Vec<NodeId> = xs.iter().map(|&c| instantiate_pattern(arena, c, bindings)).collect();
            arena.raw_add(args)
        }
        Node::Mul(xs) => {
            let args: Vec<NodeId> = xs.iter().map(|&c| instantiate_pattern(arena, c, bindings)).collect();
            arena.raw_mul(args)
        }
        Node::Op { op, args } => {
            let nargs: Vec<NodeId> = args
                .iter()
                .map(|&c| instantiate_pattern(arena, c, bindings))
                .collect();
            arena.raw_op(op, nargs)
        }
    }
}

/// Match `pat` against `target` extending `bindings`.
/// Supports commutative matching inside exact-arity `Add`/`Mul` up to arity 4.
fn match_exact(
    arena: &Arena,
    pat: NodeId,
    target: NodeId,
    bindings: &mut FxHashMap<SymId, NodeId>,
) -> bool {
    match arena.get(pat) {
        Node::Sym(sid) if is_wildcard(arena, *sid) => {
            if let Some(&prev) = bindings.get(sid) {
                prev == target
            } else {
                bindings.insert(*sid, target);
                true
            }
        }
        Node::Rat(_) | Node::Sym(_) => pat == target,
        Node::Op { op: pop, args: pargs } => {
            let Node::Op { op: top, args: targs } = arena.get(target) else {
                return false;
            };
            if pop != top || pargs.len() != targs.len() {
                return false;
            }
            if let crate::arena::OpKind::Custom(idx) = *pop {
                if arena.custom_op_meta(idx).commutative && pargs.len() <= 4 {
                    return match_ac_slice_exact(arena, pargs, targs, bindings);
                }
            }
            let saved = bindings.clone();
            for (&pa, &ta) in pargs.iter().zip(targs.iter()) {
                if !match_exact(arena, pa, ta, bindings) {
                    *bindings = saved;
                    return false;
                }
            }
            true
        }
        Node::Add(pterms) => {
            let Node::Add(tterms) = arena.get(target) else {
                return false;
            };
            if pterms.len() != tterms.len() {
                return false;
            }
            match_ac_slice_exact(arena, pterms, tterms, bindings)
        }
        Node::Mul(pfactors) => {
            let Node::Mul(tfactors) = arena.get(target) else {
                return false;
            };
            if pfactors.len() != tfactors.len() {
                return false;
            }
            match_ac_slice_exact(arena, pfactors, tfactors, bindings)
        }
    }
}

fn match_ac_slice_exact(
    arena: &Arena,
    pats: &[NodeId],
    targets: &[NodeId],
    bindings: &mut FxHashMap<SymId, NodeId>,
) -> bool {
    let mut used = vec![false; targets.len()];
    match_ac_backtrack(arena, pats, 0, targets, &mut used, bindings)
}

fn match_ac_backtrack(
    arena: &Arena,
    pats: &[NodeId],
    p_idx: usize,
    targets: &[NodeId],
    used: &mut [bool],
    bindings: &mut FxHashMap<SymId, NodeId>,
) -> bool {
    if p_idx == pats.len() {
        return true;
    }
    let saved = bindings.clone();
    for t_idx in 0..targets.len() {
        if used[t_idx] {
            continue;
        }
        if match_exact(arena, pats[p_idx], targets[t_idx], bindings) {
            used[t_idx] = true;
            if match_ac_backtrack(arena, pats, p_idx + 1, targets, used, bindings) {
                return true;
            }
            used[t_idx] = false;
        }
        *bindings = saved.clone();
    }
    false
}

/// Apply `pr` at `locus`, supporting BOTH exact root matching AND AC-subset matching
/// when `pr.lhs` and `locus` are both `Add` or both `Mul` with `locus_arity > pat_arity`!
fn apply_pattern_rule(
    pr: &PatternRule,
    arena: &mut Arena,
    locus: NodeId,
    rng: &mut Rng,
) -> Vec<NodeId> {
    let mut out = Vec::new();

    // Case 1: Exact match at `locus`
    let mut bindings = FxHashMap::default();
    if match_exact(arena, pr.lhs, locus, &mut bindings) && check_guards(arena, &pr.guards, &bindings)
    {
        let inst = instantiate_pattern(arena, pr.rhs, &bindings);
        let q = arena.quench(inst);
        if q != locus {
            out.push(q);
        }
        return out;
    }

    // Case 2: AC-subset match inside a larger `Add` or `Mul` (`k = pat.len() < target.len()`)
    let (is_add, p_items, t_items) = match (arena.get(pr.lhs).clone(), arena.get(locus).clone()) {
        (Node::Add(ps), Node::Add(ts)) if ps.len() < ts.len() && ts.len() <= 14 => (true, ps, ts),
        (Node::Mul(ps), Node::Mul(ts)) if ps.len() < ts.len() && ts.len() <= 14 => (false, ps, ts),
        _ => return out,
    };

    // Randomize target search order so stochastic annealing explores diverse subset matches!
    let n = t_items.len();
    let mut perm: Vec<usize> = (0..n).collect();
    for i in 0..n {
        let j = i + rng.gen_range(n - i);
        perm.swap(i, j);
    }

    let mut used_perm = vec![false; n];
    let mut sub_bindings = FxHashMap::default();
    if match_ac_subset_perm(
        arena,
        &p_items,
        0,
        &t_items,
        &perm,
        &mut used_perm,
        &pr.guards,
        &mut sub_bindings,
    ) {
        let replaced_subset = instantiate_pattern(arena, pr.rhs, &sub_bindings);
        let mut combined = Vec::with_capacity(n - p_items.len() + 1);
        combined.push(replaced_subset);
        for (pi, &orig_idx) in perm.iter().enumerate() {
            if !used_perm[pi] {
                combined.push(t_items[orig_idx]);
            }
        }
        let raw = if is_add {
            arena.raw_add(combined)
        } else {
            arena.raw_mul(combined)
        };
        let q = arena.quench(raw);
        if q != locus {
            out.push(q);
        }
    }

    out
}

#[allow(clippy::too_many_arguments)]
fn match_ac_subset_perm(
    arena: &Arena,
    pats: &[NodeId],
    p_idx: usize,
    targets: &[NodeId],
    perm: &[usize],
    used_perm: &mut [bool],
    guards: &[RuleGuard],
    bindings: &mut FxHashMap<SymId, NodeId>,
) -> bool {
    if p_idx == pats.len() {
        return check_guards(arena, guards, bindings);
    }
    let saved = bindings.clone();
    for pi in 0..perm.len() {
        if used_perm[pi] {
            continue;
        }
        let target_node = targets[perm[pi]];
        if match_exact(arena, pats[p_idx], target_node, bindings) {
            used_perm[pi] = true;
            if match_ac_subset_perm(
                arena,
                pats,
                p_idx + 1,
                targets,
                perm,
                used_perm,
                guards,
                bindings,
            ) {
                return true;
            }
            used_perm[pi] = false;
        }
        *bindings = saved.clone();
    }
    false
}
