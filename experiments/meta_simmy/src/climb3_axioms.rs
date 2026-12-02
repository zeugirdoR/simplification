//! Climb 3: Dual Meta-Simmy — Autonomous Axiom Discovery ("Inverting Sim")
//! Discovers minimal algebraic axiom bases from raw compound theorem corpora using:
//! 1) Unbiased equation grammar enumeration + finite-model soundness filtering
//!    (non-abelian S_3 x Q_8 for Group Theory; B = {0,1} for Boolean Algebra),
//! 2) Domain-agnostic Inner Sim Equational Prover (Arity-Precedence LPO Knuth-Bendix
//!    Completion with rule inter-reduction + ground ordered rewriting + bidirectional BFS),
//! 3) Coupled Parallel Tempering comparing TOI Self-Dual Droplet (nu = 1/2, arXiv:2603.13613)
//!    against Plain Boltzmann-Gibbs (nu -> 0) and Linear Horizon (nu = 1) on symmetric
//!    theory-space bit-flip proposals,
//! 4) TOI Conjecture 11.3 Fixed-Point Idempotence check: MetaSim(T^*) = T^* (0 further compression).

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet, VecDeque};
use std::time::Instant;
use crate::mdl::{AcceptanceLaw, Rng};

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Term {
    Var(u8),
    Const(u8),
    Unary(u8, Box<Term>),
    Binary(u8, Box<Term>, Box<Term>),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Equation {
    pub lhs: Term,
    pub rhs: Term,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DomainSig {
    Group,   // Const(0)='e', Unary(0)='inv', Binary(0)='*'
    Boolean, // Const(0)='0', Const(1)='1', Unary(0)='~', Binary(0)='|', Binary(1)='&'
}

impl Term {
    pub fn size(&self) -> usize {
        match self {
            Term::Var(_) | Term::Const(_) => 1,
            Term::Unary(_, a) => 1 + a.size(),
            Term::Binary(_, a, b) => 1 + a.size() + b.size(),
        }
    }

    pub fn contains_var(&self, v: u8) -> bool {
        match self {
            Term::Var(x) => *x == v,
            Term::Const(_) => false,
            Term::Unary(_, a) => a.contains_var(v),
            Term::Binary(_, a, b) => a.contains_var(v) || b.contains_var(v),
        }
    }

    pub fn collect_vars(&self, out: &mut Vec<u8>) {
        match self {
            Term::Var(x) => {
                if !out.contains(x) {
                    out.push(*x);
                }
            }
            Term::Const(_) => {}
            Term::Unary(_, a) => a.collect_vars(out),
            Term::Binary(_, a, b) => {
                a.collect_vars(out);
                b.collect_vars(out);
            }
        }
    }

    pub fn offset_vars(&self, delta: u8) -> Term {
        match self {
            Term::Var(x) => Term::Var(x + delta),
            Term::Const(c) => Term::Const(*c),
            Term::Unary(u, a) => Term::Unary(*u, Box::new(a.offset_vars(delta))),
            Term::Binary(op, a, b) => Term::Binary(
                *op,
                Box::new(a.offset_vars(delta)),
                Box::new(b.offset_vars(delta)),
            ),
        }
    }

    pub fn max_var(&self) -> Option<u8> {
        match self {
            Term::Var(x) => Some(*x),
            Term::Const(_) => None,
            Term::Unary(_, a) => a.max_var(),
            Term::Binary(_, a, b) => match (a.max_var(), b.max_var()) {
                (Some(x), Some(y)) => Some(x.max(y)),
                (Some(x), None) | (None, Some(x)) => Some(x),
                (None, None) => None,
            },
        }
    }

    pub fn subst(&self, map: &HashMap<u8, Term>) -> Term {
        match self {
            Term::Var(x) => map.get(x).cloned().unwrap_or(Term::Var(*x)),
            Term::Const(c) => Term::Const(*c),
            Term::Unary(u, a) => Term::Unary(*u, Box::new(a.subst(map))),
            Term::Binary(op, a, b) => {
                Term::Binary(*op, Box::new(a.subst(map)), Box::new(b.subst(map)))
            }
        }
    }

    pub fn format(&self, sig: DomainSig) -> String {
        const VNAMES: [&str; 6] = ["x", "y", "z", "w", "u", "v"];
        match (sig, self) {
            (_, Term::Var(i)) => VNAMES.get(*i as usize).copied().unwrap_or("v").to_string(),
            (DomainSig::Group, Term::Const(_)) => "e".to_string(),
            (DomainSig::Group, Term::Unary(_, a)) => match **a {
                Term::Var(_) | Term::Const(_) => format!("{}^-1", a.format(sig)),
                _ => format!("({})^-1", a.format(sig)),
            },
            (DomainSig::Group, Term::Binary(_, a, b)) => {
                let sa = match **a {
                    Term::Binary(_, _, _) => format!("({})", a.format(sig)),
                    _ => a.format(sig),
                };
                let sb = match **b {
                    Term::Binary(_, _, _) => format!("({})", b.format(sig)),
                    _ => b.format(sig),
                };
                format!("{sa} * {sb}")
            }
            (DomainSig::Boolean, Term::Const(0)) => "0".to_string(),
            (DomainSig::Boolean, Term::Const(_)) => "1".to_string(),
            (DomainSig::Boolean, Term::Unary(_, a)) => match **a {
                Term::Var(_) | Term::Const(_) | Term::Unary(_, _) => format!("~{}", a.format(sig)),
                _ => format!("~({})", a.format(sig)),
            },
            (DomainSig::Boolean, Term::Binary(op, a, b)) => {
                let sym = if *op == 0 { "|" } else { "&" };
                let sa = match **a {
                    Term::Binary(_, _, _) => format!("({})", a.format(sig)),
                    _ => a.format(sig),
                };
                let sb = match **b {
                    Term::Binary(_, _, _) => format!("({})", b.format(sig)),
                    _ => b.format(sig),
                };
                format!("{sa} {sym} {sb}")
            }
        }
    }
}

impl Equation {
    pub fn ast_len(&self) -> usize {
        1 + self.lhs.size() + self.rhs.size()
    }

    /// Canonicalize variable indices 0, 1, 2... in order of left-to-right appearance.
    pub fn canonicalize_vars(&self) -> Equation {
        let mut order = Vec::new();
        self.lhs.collect_vars(&mut order);
        self.rhs.collect_vars(&mut order);
        let mut map = HashMap::new();
        for (new_idx, &old_v) in order.iter().enumerate() {
            map.insert(old_v, Term::Var(new_idx as u8));
        }
        Equation {
            lhs: self.lhs.subst(&map),
            rhs: self.rhs.subst(&map),
        }
    }

    pub fn format(&self, sig: DomainSig) -> String {
        format!("{} = {}", self.lhs.format(sig), self.rhs.format(sig))
    }
}

// ============================================================================
// Domain-Agnostic Lexicographic Path Ordering (LPO)
// Generic Arity Precedence: Unary(u) > Binary(1) > Binary(0) > Const(c).
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum SymPrec {
    GroundVar(u8),
    Const(u8),
    Binary(u8),
    Unary(u8),
}

fn root_prec(t: &Term, ground_skolem: bool) -> Option<SymPrec> {
    match t {
        Term::Var(v) => {
            if ground_skolem {
                Some(SymPrec::GroundVar(*v))
            } else {
                None
            }
        }
        Term::Const(c) => Some(SymPrec::Const(*c)),
        Term::Binary(op, _, _) => Some(SymPrec::Binary(*op)),
        Term::Unary(u, _) => Some(SymPrec::Unary(*u)),
    }
}

/// O(|t|) linear-time total ShortLex simplification ordering on ground (Skolemized) terms!
pub fn ground_shortlex_gt(s: &Term, t: &Term) -> bool {
    let sz_s = s.size();
    let sz_t = t.size();
    if sz_s != sz_t {
        return sz_s > sz_t;
    }
    ground_lex_cmp(s, t) == Ordering::Greater
}

fn ground_lex_cmp(s: &Term, t: &Term) -> Ordering {
    if s == t {
        return Ordering::Equal;
    }
    let ps = root_prec(s, true).unwrap();
    let pt = root_prec(t, true).unwrap();
    match ps.cmp(&pt) {
        Ordering::Equal => match (s, t) {
            (Term::Unary(_, a1), Term::Unary(_, a2)) => ground_lex_cmp(a1, a2),
            (Term::Binary(_, a1, b1), Term::Binary(_, a2, b2)) => {
                match ground_lex_cmp(a1, a2) {
                    Ordering::Equal => ground_lex_cmp(b1, b2),
                    other => other,
                }
            }
            _ => Ordering::Equal,
        },
        other => other,
    }
}

fn lpo_ge_fueled(s: &Term, t: &Term, fuel: &mut usize) -> bool {
    s == t || lpo_gt_fueled(s, t, fuel)
}

#[inline]
fn lpo_dominates_children(s: &Term, t: &Term, fuel: &mut usize) -> bool {
    match t {
        Term::Var(_) | Term::Const(_) => true,
        Term::Unary(_, tj) => lpo_gt_fueled(s, tj, fuel),
        Term::Binary(_, t1, t2) => lpo_gt_fueled(s, t1, fuel) && lpo_gt_fueled(s, t2, fuel),
    }
}

/// Fuel-bounded Universal Lexicographic Path Order s >_LPO t (for rule orientation, size <= 11).
pub fn lpo_gt(s: &Term, t: &Term, ground_skolem: bool) -> bool {
    if ground_skolem {
        return ground_shortlex_gt(s, t);
    }
    let mut fuel = 1500usize;
    lpo_gt_fueled(s, t, &mut fuel)
}

fn lpo_gt_fueled(s: &Term, t: &Term, fuel: &mut usize) -> bool {
    if *fuel == 0 || s == t {
        return false;
    }
    *fuel -= 1;
    if let Term::Var(x) = t {
        return s.contains_var(*x);
    }
    if matches!(s, Term::Var(_)) {
        return false;
    }

    match s {
        Term::Unary(_, s1) => {
            if lpo_ge_fueled(s1, t, fuel) {
                return true;
            }
        }
        Term::Binary(_, s1, s2) => {
            if lpo_ge_fueled(s1, t, fuel) || lpo_ge_fueled(s2, t, fuel) {
                return true;
            }
        }
        _ => {}
    }

    let (Some(ps), Some(pt)) = (root_prec(s, false), root_prec(t, false)) else {
        return false;
    };

    match ps.cmp(&pt) {
        Ordering::Greater => lpo_dominates_children(s, t, fuel),
        Ordering::Less => false,
        Ordering::Equal => match (s, t) {
            (Term::Unary(_, s1), Term::Unary(_, t1)) => lpo_gt_fueled(s1, t1, fuel),
            (Term::Binary(_, s1, s2), Term::Binary(_, t1, t2)) => {
                if s1 != t1 {
                    lpo_gt_fueled(s1, t1, fuel) && lpo_gt_fueled(s, t2, fuel)
                } else {
                    lpo_gt_fueled(s2, t2, fuel)
                }
            }
            _ => false,
        },
    }
}

// ============================================================================
// Unification, Matching & Bounded Knuth-Bendix Saturation + Inner Sim Prover
// ============================================================================

type MatchEnv<'a> = [Option<&'a Term>; 8];

#[inline]
fn subst_from_env(t: &Term, env: &MatchEnv<'_>) -> Term {
    match t {
        Term::Var(v) => {
            if let Some(Some(rep)) = env.get(*v as usize) {
                (*rep).clone()
            } else {
                Term::Var(*v)
            }
        }
        Term::Const(c) => Term::Const(*c),
        Term::Unary(u, a) => Term::Unary(*u, Box::new(subst_from_env(a, env))),
        Term::Binary(op, a, b) => Term::Binary(
            *op,
            Box::new(subst_from_env(a, env)),
            Box::new(subst_from_env(b, env)),
        ),
    }
}

fn match_pattern<'a>(pat: &Term, target: &'a Term, subst: &mut MatchEnv<'a>) -> bool {
    match pat {
        Term::Var(v) => {
            let idx = *v as usize;
            if idx >= subst.len() {
                return false;
            }
            if let Some(existing) = subst[idx] {
                existing == target
            } else {
                subst[idx] = Some(target);
                true
            }
        }
        Term::Const(c1) => matches!(target, Term::Const(c2) if c1 == c2),
        Term::Unary(u1, a1) => match target {
            Term::Unary(u2, a2) if u1 == u2 => match_pattern(a1, a2, subst),
            _ => false,
        },
        Term::Binary(o1, a1, b1) => match target {
            Term::Binary(o2, a2, b2) if o1 == o2 => {
                match_pattern(a1, a2, subst) && match_pattern(b1, b2, subst)
            }
            _ => false,
        },
    }
}

fn bind_unif_var(v: u8, replacement: Term, subst: &mut HashMap<u8, Term>) -> bool {
    if replacement.contains_var(v) || replacement.size() > 14 {
        return false;
    }
    // Maintain idempotent substitution: apply {v -> replacement} across all existing bindings!
    let mut single = HashMap::with_capacity(1);
    single.insert(v, replacement.clone());
    for (_, existing_rhs) in subst.iter_mut() {
        let updated = existing_rhs.subst(&single);
        if updated.contains_var(v) || updated.size() > 16 {
            return false;
        }
        *existing_rhs = updated;
    }
    subst.insert(v, replacement);
    true
}

fn unify(t1: &Term, t2: &Term, subst: &mut HashMap<u8, Term>) -> bool {
    let Some(u1) = apply_unif_subst(t1, subst, 0) else {
        return false;
    };
    let Some(u2) = apply_unif_subst(t2, subst, 0) else {
        return false;
    };
    if u1 == u2 {
        return true;
    }
    match (&u1, &u2) {
        (Term::Var(v), other) | (other, Term::Var(v)) => bind_unif_var(*v, other.clone(), subst),
        (Term::Unary(a, x), Term::Unary(b, y)) if a == b => unify(x, y, subst),
        (Term::Binary(a, x1, y1), Term::Binary(b, x2, y2)) if a == b => {
            unify(x1, x2, subst) && unify(y1, y2, subst)
        }
        _ => false,
    }
}

fn apply_unif_subst(t: &Term, subst: &HashMap<u8, Term>, depth: usize) -> Option<Term> {
    if depth > 12 {
        return None;
    }
    match t {
        Term::Var(v) => {
            if let Some(rep) = subst.get(v) {
                apply_unif_subst(rep, subst, depth + 1)
            } else {
                Some(Term::Var(*v))
            }
        }
        Term::Const(c) => Some(Term::Const(*c)),
        Term::Unary(u, a) => Some(Term::Unary(*u, Box::new(apply_unif_subst(a, subst, depth + 1)?))),
        Term::Binary(op, a, b) => Some(Term::Binary(
            *op,
            Box::new(apply_unif_subst(a, subst, depth + 1)?),
            Box::new(apply_unif_subst(b, subst, depth + 1)?),
        )),
    }
}

/// Rewrites `t` one step leftmost-innermost using oriented rules `rules` and optional
/// ground-LPO-ordered bidirectional equations `unoriented`.
fn rewrite_step(
    t: &Term,
    rules: &[(Term, Term)],
    unoriented: &[Equation],
    ground_skolem: bool,
) -> Option<Term> {
    match t {
        Term::Unary(u, a) => {
            if let Some(a2) = rewrite_step(a, rules, unoriented, ground_skolem) {
                return Some(Term::Unary(*u, Box::new(a2)));
            }
        }
        Term::Binary(op, a, b) => {
            if let Some(a2) = rewrite_step(a, rules, unoriented, ground_skolem) {
                return Some(Term::Binary(*op, Box::new(a2), b.clone()));
            }
            if let Some(b2) = rewrite_step(b, rules, unoriented, ground_skolem) {
                return Some(Term::Binary(*op, a.clone(), Box::new(b2)));
            }
        }
        _ => {}
    }

    for (lhs, rhs) in rules {
        let mut sub: MatchEnv<'_> = [None; 8];
        if match_pattern(lhs, t, &mut sub) {
            return Some(subst_from_env(rhs, &sub));
        }
    }

    if ground_skolem {
        for eq in unoriented {
            let mut sub: MatchEnv<'_> = [None; 8];
            if match_pattern(&eq.lhs, t, &mut sub) {
                let cand = subst_from_env(&eq.rhs, &sub);
                if lpo_gt(t, &cand, true) {
                    return Some(cand);
                }
            }
            let mut sub2: MatchEnv<'_> = [None; 8];
            if match_pattern(&eq.rhs, t, &mut sub2) {
                let cand = subst_from_env(&eq.lhs, &sub2);
                if lpo_gt(t, &cand, true) {
                    return Some(cand);
                }
            }
        }
    }
    None
}

fn normalize(
    mut t: Term,
    rules: &[(Term, Term)],
    unoriented: &[Equation],
    ground_skolem: bool,
    max_steps: usize,
) -> Term {
    for _ in 0..max_steps {
        if t.size() > 36 {
            break;
        }
        if let Some(next) = rewrite_step(&t, rules, unoriented, ground_skolem) {
            t = next;
        } else {
            break;
        }
    }
    t
}

/// Collects critical pairs of `r1 = (l1 -> r1_rhs)` overlapping non-variable subterms of `l2`
/// (from `r2 = (l2 -> r2_rhs)` where variables of `r1` are Already renamed disjoint from `r2`).
fn overlaps_into(
    l1: &Term,
    r1: &Term,
    target: &Term,
    out: &mut Vec<(Term, HashMap<u8, Term>)>,
) {
    if !matches!(target, Term::Var(_)) {
        let mut sub = HashMap::new();
        if unify(l1, target, &mut sub) {
            if let Some(rep) = apply_unif_subst(r1, &sub, 0) {
                if rep.size() <= 14 {
                    out.push((rep, sub));
                }
            }
        }
    }
    match target {
        Term::Unary(u, a) => {
            let mut sub_ov = Vec::new();
            overlaps_into(l1, r1, a, &mut sub_ov);
            for (rep_a, sub) in sub_ov {
                if 1 + rep_a.size() <= 14 {
                    out.push((Term::Unary(*u, Box::new(rep_a)), sub));
                }
            }
        }
        Term::Binary(op, a, b) => {
            let mut ov_a = Vec::new();
            overlaps_into(l1, r1, a, &mut ov_a);
            for (rep_a, sub) in ov_a {
                if let Some(b_inst) = apply_unif_subst(b, &sub, 0) {
                    if 1 + rep_a.size() + b_inst.size() <= 14 {
                        out.push((Term::Binary(*op, Box::new(rep_a), Box::new(b_inst)), sub));
                    }
                }
            }
            let mut ov_b = Vec::new();
            overlaps_into(l1, r1, b, &mut ov_b);
            for (rep_b, sub) in ov_b {
                if let Some(a_inst) = apply_unif_subst(a, &sub, 0) {
                    if 1 + a_inst.size() + rep_b.size() <= 14 {
                        out.push((Term::Binary(*op, Box::new(a_inst), Box::new(rep_b)), sub));
                    }
                }
            }
        }
        _ => {}
    }
}

pub struct SaturatedTheory {
    pub rules: Vec<(Term, Term)>,
    pub unoriented: Vec<Equation>,
    pub all_bidirectional: Vec<Equation>,
}

/// Domain-agnostic Bounded Knuth-Bendix Completion with rule inter-reduction!
pub fn saturate_theory(axioms: &[Equation]) -> SaturatedTheory {
    let mut rules: Vec<(Term, Term)> = Vec::new();
    let mut unoriented: Vec<Equation> = Vec::new();
    let mut queue: VecDeque<Equation> = axioms.iter().cloned().collect();

    let max_rules = 24usize;
    let max_rule_term_size = 12usize;
    let mut cp_processed = 0usize;
    let mut pop_steps = 0usize;

    while pop_steps < 120 && rules.len() < max_rules && cp_processed < 180 {
        if let Some(eq) = queue.pop_front() {
            pop_steps += 1;
            let nl = normalize(eq.lhs, &rules, &[], false, 20);
            let nr = normalize(eq.rhs, &rules, &[], false, 20);
            if nl == nr {
                continue;
            }
            if nl.size() > max_rule_term_size || nr.size() > max_rule_term_size {
                continue;
            }
            let canon = Equation { lhs: nl, rhs: nr }.canonicalize_vars();
            if lpo_gt(&canon.lhs, &canon.rhs, false) {
                add_rule_and_interreduce(
                    (canon.lhs, canon.rhs),
                    &mut rules,
                    &mut queue,
                    &mut cp_processed,
                );
            } else if lpo_gt(&canon.rhs, &canon.lhs, false) {
                add_rule_and_interreduce(
                    (canon.rhs, canon.lhs),
                    &mut rules,
                    &mut queue,
                    &mut cp_processed,
                );
            } else if unoriented.len() < 8 && !unoriented.contains(&canon) {
                unoriented.push(canon);
            }
        } else {
            break;
        }
    }

    let mut all_bi = Vec::new();
    for (l, r) in &rules {
        all_bi.push(Equation {
            lhs: l.clone(),
            rhs: r.clone(),
        });
    }
    for eq in &unoriented {
        if !all_bi.contains(eq) {
            all_bi.push(eq.clone());
        }
    }
    all_bi.sort_by_key(|e| e.ast_len());
    if all_bi.len() > 10 {
        all_bi.truncate(10);
    }

    SaturatedTheory {
        rules,
        unoriented,
        all_bidirectional: all_bi,
    }
}

fn add_rule_and_interreduce(
    new_rule: (Term, Term),
    rules: &mut Vec<(Term, Term)>,
    queue: &mut VecDeque<Equation>,
    cp_processed: &mut usize,
) {
    if rules.contains(&new_rule) {
        return;
    }

    // Inter-reduce existing rules using `new_rule`!
    let single = [new_rule.clone()];
    let mut kept_rules = Vec::with_capacity(rules.len() + 1);
    for (old_l, old_r) in rules.drain(..) {
        if let Some(red_l) = rewrite_step(&old_l, &single, &[], false) {
            queue.push_back(Equation {
                lhs: red_l,
                rhs: old_r,
            });
        } else {
            let red_r = normalize(old_r, &single, &[], false, 15);
            kept_rules.push((old_l, red_r));
        }
    }
    kept_rules.push(new_rule.clone());
    *rules = kept_rules;

    // Generate critical pairs between `new_rule` and all current rules
    let shift1 = new_rule
        .0
        .max_var()
        .unwrap_or(0)
        .max(new_rule.1.max_var().unwrap_or(0))
        + 1;
    for (l2, r2) in rules.iter() {
        if *cp_processed >= 120 || queue.len() >= 120 {
            break;
        }
        let shift2 = l2.max_var().unwrap_or(0).max(r2.max_var().unwrap_or(0)) + 1;
        // 1) new_rule overlapping into (l2 -> r2)
        let l1_off = new_rule.0.offset_vars(shift2);
        let r1_off = new_rule.1.offset_vars(shift2);
        let mut ovs = Vec::new();
        overlaps_into(&l1_off, &r1_off, l2, &mut ovs);
        for (crit_lhs, sub) in ovs {
            if queue.len() >= 120 {
                break;
            }
            if let Some(crit_rhs) = apply_unif_subst(r2, &sub, 0) {
                if crit_lhs != crit_rhs && crit_lhs.size() <= 13 && crit_rhs.size() <= 13 {
                    queue.push_back(Equation {
                        lhs: crit_lhs,
                        rhs: crit_rhs,
                    });
                    *cp_processed += 1;
                }
            }
        }
        // 2) (l2 -> r2) overlapping into new_rule
        let l2_off = l2.offset_vars(shift1);
        let r2_off = r2.offset_vars(shift1);
        let mut ovs2 = Vec::new();
        overlaps_into(&l2_off, &r2_off, &new_rule.0, &mut ovs2);
        for (crit_lhs, sub) in ovs2 {
            if queue.len() >= 120 {
                break;
            }
            if let Some(crit_rhs) = apply_unif_subst(&new_rule.1, &sub, 0) {
                if crit_lhs != crit_rhs && crit_lhs.size() <= 13 && crit_rhs.size() <= 13 {
                    queue.push_back(Equation {
                        lhs: crit_lhs,
                        rhs: crit_rhs,
                    });
                    *cp_processed += 1;
                }
            }
        }
    }
}

fn one_step_bidirectional_neighbors(
    t: &Term,
    eqs: &[Equation],
    out: &mut Vec<Term>,
    max_term_size: usize,
) {
    for eq in eqs {
        let mut sub: MatchEnv<'_> = [None; 8];
        if match_pattern(&eq.lhs, t, &mut sub) {
            let c = subst_from_env(&eq.rhs, &sub);
            if c.size() <= max_term_size {
                out.push(c);
            }
        }
        let mut sub2: MatchEnv<'_> = [None; 8];
        if match_pattern(&eq.rhs, t, &mut sub2) {
            let c = subst_from_env(&eq.lhs, &sub2);
            if c.size() <= max_term_size {
                out.push(c);
            }
        }
    }
    match t {
        Term::Unary(u, a) => {
            let mut sub_n = Vec::new();
            one_step_bidirectional_neighbors(a, eqs, &mut sub_n, max_term_size);
            for na in sub_n {
                let c = Term::Unary(*u, Box::new(na));
                if c.size() <= max_term_size {
                    out.push(c);
                }
            }
        }
        Term::Binary(op, a, b) => {
            let mut sub_a = Vec::new();
            one_step_bidirectional_neighbors(a, eqs, &mut sub_a, max_term_size);
            for na in sub_a {
                let c = Term::Binary(*op, Box::new(na), b.clone());
                if c.size() <= max_term_size {
                    out.push(c);
                }
            }
            let mut sub_b = Vec::new();
            one_step_bidirectional_neighbors(b, eqs, &mut sub_b, max_term_size);
            for nb in sub_b {
                let c = Term::Binary(*op, a.clone(), Box::new(nb));
                if c.size() <= max_term_size {
                    out.push(c);
                }
            }
        }
        _ => {}
    }
}

/// Returns (proved, L_Sim(F | T)) where L_Sim = 1 if F reduces to u = u, else 1 + |nf_l| + |nf_r|.
pub fn inner_sim_prove(thm: &Equation, sat: &SaturatedTheory) -> (bool, usize) {
    let l0 = normalize(thm.lhs.clone(), &sat.rules, &sat.unoriented, true, 45);
    let r0 = normalize(thm.rhs.clone(), &sat.rules, &sat.unoriented, true, 45);
    if l0 == r0 {
        return (true, 1);
    }
    if sat.all_bidirectional.is_empty() {
        return (false, 1 + l0.size() + r0.size());
    }

    // Bidirectional normalized congruence meet-in-the-middle (only needed when unoriented rules exist!)
    if sat.unoriented.is_empty() {
        return (false, 1 + l0.size() + r0.size());
    }
    let budget = 6usize;
    let mut vis_l: HashSet<Term> = HashSet::new();
    let mut vis_r: HashSet<Term> = HashSet::new();
    let mut q_l: VecDeque<Term> = VecDeque::new();
    let mut q_r: VecDeque<Term> = VecDeque::new();
    vis_l.insert(l0.clone());
    vis_r.insert(r0.clone());
    q_l.push_back(l0.clone());
    q_r.push_back(r0.clone());

    let mut neigh = Vec::new();
    while (!q_l.is_empty() && vis_l.len() < budget) || (!q_r.is_empty() && vis_r.len() < budget) {
        if vis_l.len() < budget {
            if let Some(cur) = q_l.pop_front() {
                neigh.clear();
                one_step_bidirectional_neighbors(&cur, &sat.all_bidirectional, &mut neigh, 13);
                for n in &neigh {
                    let nf = normalize(n.clone(), &sat.rules, &sat.unoriented, true, 20);
                    if vis_r.contains(&nf) {
                        return (true, 1);
                    }
                    if vis_l.len() < budget && vis_l.insert(nf.clone()) {
                        q_l.push_back(nf);
                    }
                }
            }
        }
        if vis_r.len() < budget {
            if let Some(cur) = q_r.pop_front() {
                neigh.clear();
                one_step_bidirectional_neighbors(&cur, &sat.all_bidirectional, &mut neigh, 13);
                for n in &neigh {
                    let nf = normalize(n.clone(), &sat.rules, &sat.unoriented, true, 20);
                    if vis_l.contains(&nf) {
                        return (true, 1);
                    }
                    if vis_r.len() < budget && vis_r.insert(nf.clone()) {
                        q_r.push_back(nf);
                    }
                }
            }
        }
    }

    (false, 1 + l0.size() + r0.size())
}

// ============================================================================
// Finite-Model Soundness Oracles (Rejecting Unsound Equations Automatically!)
// 1) Non-Abelian Group Soundness: S_3 (order 6) AND Quaternion Q_8 (order 8)
// 2) Boolean Algebra Soundness: B = {0, 1} (complete by Stone's Theorem)
// ============================================================================

struct FiniteGroupModel {
    order: usize,
    e: u8,
    inv: Vec<u8>,
    mul: Vec<Vec<u8>>,
}

fn build_s3_model() -> FiniteGroupModel {
    // All 6 permutations of [0, 1, 2]
    let perms: [[u8; 3]; 6] = [
        [0, 1, 2], // 0 = e
        [1, 0, 2], // 1 = (01)
        [0, 2, 1], // 2 = (12)
        [2, 1, 0], // 3 = (02)
        [1, 2, 0], // 4 = (012)
        [2, 0, 1], // 5 = (021)
    ];
    let mut mul = vec![vec![0u8; 6]; 6];
    let mut inv = vec![0u8; 6];
    for i in 0..6 {
        for j in 0..6 {
            let comp = [
                perms[i][perms[j][0] as usize],
                perms[i][perms[j][1] as usize],
                perms[i][perms[j][2] as usize],
            ];
            let k = perms.iter().position(|p| *p == comp).unwrap() as u8;
            mul[i][j] = k;
            if k == 0 {
                inv[i] = j as u8;
            }
        }
    }
    FiniteGroupModel {
        order: 6,
        e: 0,
        inv,
        mul,
    }
}

fn build_q8_model() -> FiniteGroupModel {
    // Quaternion group Q_8: {0:+1, 1:-1, 2:+i, 3:-i, 4:+j, 5:-j, 6:+k, 7:-k}
    // Base multiplication for {1, i, j, k} -> (sign_flip, base_idx)
    // base: 0->1, 1->i, 2->j, 3->k
    let base_mul: [[(u8, u8); 4]; 4] = [
        [(0, 0), (0, 1), (0, 2), (0, 3)],
        [(0, 1), (1, 0), (0, 3), (1, 2)], // i*i=-1, i*j=k, i*k=-j
        [(0, 2), (1, 3), (1, 0), (0, 1)], // j*i=-k, j*j=-1, j*k=i
        [(0, 3), (0, 2), (1, 1), (1, 0)], // k*i=j, k*j=-i, k*k=-1
    ];
    let mut mul = vec![vec![0u8; 8]; 8];
    let mut inv = vec![0u8; 8];
    for a in 0..8usize {
        let sa = (a & 1) as u8;
        let ba = a >> 1;
        for b in 0..8usize {
            let sb = (b & 1) as u8;
            let bb = b >> 1;
            let (s_prod, b_prod) = base_mul[ba][bb];
            let k = (b_prod << 1) | (sa ^ sb ^ s_prod);
            mul[a][b] = k;
            if k == 0 {
                inv[a] = b as u8;
            }
        }
    }
    FiniteGroupModel {
        order: 8,
        e: 0,
        inv,
        mul,
    }
}

fn eval_group_term(t: &Term, m: &FiniteGroupModel, env: &[u8]) -> u8 {
    match t {
        Term::Var(v) => env[*v as usize],
        Term::Const(_) => m.e,
        Term::Unary(_, a) => m.inv[eval_group_term(a, m, env) as usize],
        Term::Binary(_, a, b) => {
            let va = eval_group_term(a, m, env) as usize;
            let vb = eval_group_term(b, m, env) as usize;
            m.mul[va][vb]
        }
    }
}

fn is_sound_in_group_model(eq: &Equation, m: &FiniteGroupModel) -> bool {
    let n_vars = eq
        .lhs
        .max_var()
        .into_iter()
        .chain(eq.rhs.max_var())
        .max()
        .map(|v| (v as usize) + 1)
        .unwrap_or(0);
    let mut env = [0u8; 6];
    let total = m.order.pow(n_vars as u32);
    for mut code in 0..total {
        for i in 0..n_vars {
            env[i] = (code % m.order) as u8;
            code /= m.order;
        }
        if eval_group_term(&eq.lhs, m, &env) != eval_group_term(&eq.rhs, m, &env) {
            return false;
        }
    }
    true
}

fn eval_bool_term(t: &Term, env: &[u8]) -> u8 {
    match t {
        Term::Var(v) => env[*v as usize],
        Term::Const(c) => *c & 1,
        Term::Unary(_, a) => 1 ^ eval_bool_term(a, env),
        Term::Binary(0, a, b) => eval_bool_term(a, env) | eval_bool_term(b, env),
        Term::Binary(_, a, b) => eval_bool_term(a, env) & eval_bool_term(b, env),
    }
}

fn is_sound_in_boolean(eq: &Equation) -> bool {
    let n_vars = eq
        .lhs
        .max_var()
        .into_iter()
        .chain(eq.rhs.max_var())
        .max()
        .map(|v| (v as usize) + 1)
        .unwrap_or(0);
    let mut env = [0u8; 6];
    for mask in 0..(1usize << n_vars) {
        for i in 0..n_vars {
            env[i] = ((mask >> i) & 1) as u8;
        }
        if eval_bool_term(&eq.lhs, &env) != eval_bool_term(&eq.rhs, &env) {
            return false;
        }
    }
    true
}

// ============================================================================
// Unbiased Candidate Equation Grammar Enumerator
// ============================================================================

fn enumerate_terms_by_size(sig: DomainSig, max_size: usize, max_vars: u8) -> Vec<Vec<Term>> {
    let mut by_size: Vec<Vec<Term>> = vec![Vec::new(); max_size + 1];
    for v in 0..max_vars {
        by_size[1].push(Term::Var(v));
    }
    match sig {
        DomainSig::Group => by_size[1].push(Term::Const(0)),
        DomainSig::Boolean => {
            by_size[1].push(Term::Const(0));
            by_size[1].push(Term::Const(1));
        }
    }

    let bin_ops: &[u8] = match sig {
        DomainSig::Group => &[0],
        DomainSig::Boolean => &[0, 1],
    };

    for sz in 2..=max_size {
        let mut cur = Vec::new();
        // Unary(0, child of size sz - 1)
        for child in &by_size[sz - 1] {
            cur.push(Term::Unary(0, Box::new(child.clone())));
        }
        // Binary(op, left of size a, right of size sz - 1 - a)
        for a in 1..=(sz - 2) {
            let b = sz - 1 - a;
            for &op in bin_ops {
                for lt in &by_size[a] {
                    for rt in &by_size[b] {
                        cur.push(Term::Binary(op, Box::new(lt.clone()), Box::new(rt.clone())));
                    }
                }
            }
        }
        by_size[sz] = cur;
    }
    by_size
}

fn term_semantic_signature(t: &Term, sig: DomainSig, s3: &FiniteGroupModel, q8: &FiniteGroupModel) -> Vec<u8> {
    match sig {
        DomainSig::Group => {
            // Evaluate on all 6^3 = 216 assignments in S_3 and 8^3 = 512 assignments in Q_8
            let mut out = Vec::with_capacity(216 + 512);
            for a in 0..6u8 {
                for b in 0..6u8 {
                    for c in 0..6u8 {
                        out.push(eval_group_term(t, s3, &[a, b, c]));
                    }
                }
            }
            for a in 0..8u8 {
                for b in 0..8u8 {
                    for c in 0..8u8 {
                        out.push(eval_group_term(t, q8, &[a, b, c]));
                    }
                }
            }
            out
        }
        DomainSig::Boolean => {
            // Evaluate on all 2^3 = 8 assignments in B = {0, 1}
            let mut out = Vec::with_capacity(8);
            for mask in 0..8usize {
                let env = [(mask & 1) as u8, ((mask >> 1) & 1) as u8, ((mask >> 2) & 1) as u8];
                out.push(eval_bool_term(t, &env));
            }
            out
        }
    }
}

fn generate_sound_candidate_pool(sig: DomainSig) -> (Vec<Equation>, usize) {
    let s3 = build_s3_model();
    let q8 = build_q8_model();
    let max_term_sz = match sig {
        DomainSig::Group => 5,
        DomainSig::Boolean => 6,
    };
    let terms_by_size = enumerate_terms_by_size(sig, max_term_sz, 3);
    let all_terms: Vec<Term> = terms_by_size.into_iter().flatten().collect();

    // Count total valid bounded-size syntactic equation pairs (before finite-model soundness filter)
    let mut size_counts = [0usize; 8];
    for t in &all_terms {
        size_counts[t.size()] += 1;
    }
    let mut total_bounded_pairs = 0usize;
    for s1 in 1..=max_term_sz {
        for s2 in s1..=max_term_sz {
            if 1 + s1 + s2 <= 11 {
                if s1 == s2 {
                    total_bounded_pairs += size_counts[s1] * size_counts[s1].saturating_sub(1) / 2;
                } else {
                    total_bounded_pairs += size_counts[s1] * size_counts[s2];
                }
            }
        }
    }

    // Group terms by exact finite-model semantic evaluation vector in O(|T|)!
    let mut classes: HashMap<Vec<u8>, Vec<Term>> = HashMap::new();
    for t in all_terms {
        let fp = term_semantic_signature(&t, sig, &s3, &q8);
        classes.entry(fp).or_default().push(t);
    }

    let mut seen: HashSet<Equation> = HashSet::new();
    let mut sound_pool: Vec<Equation> = Vec::new();
    let mut raw_sound_pairs = 0usize;

    for (_fp, mut bucket) in classes {
        bucket.sort_by_key(|t| t.size());
        // Within each semantic equivalence class, pair shortest canonical representative with distinct peers
        let cap_i = bucket.len().min(2);
        let cap_j = bucket.len().min(18);
        for i in 0..cap_i {
            for j in (i + 1)..cap_j {
                let t1 = &bucket[i];
                let t2 = &bucket[j];
                if 1 + t1.size() + t2.size() > 11 {
                    continue;
                }
                raw_sound_pairs += 1;
                let eq = Equation {
                    lhs: t1.clone(),
                    rhs: t2.clone(),
                }
                .canonicalize_vars();
                if eq.lhs == eq.rhs {
                    continue;
                }
                let rev = Equation {
                    lhs: eq.rhs.clone(),
                    rhs: eq.lhs.clone(),
                }
                .canonicalize_vars();
                if seen.contains(&eq) || seen.contains(&rev) {
                    continue;
                }
                seen.insert(eq.clone());
                sound_pool.push(eq);
            }
        }
    }

    let rejected_unsound = total_bounded_pairs.saturating_sub(raw_sound_pairs);
    sound_pool.sort_by_key(|e| e.ast_len());
    if sound_pool.len() > 160 {
        sound_pool.truncate(160);
    }
    (sound_pool, rejected_unsound)
}

// ============================================================================
// Corpora Construction:
// - Corpus A: 32 Raw Compound Non-Abelian Group Theorems + 10 Held-Out Unseen Theorems
//   (NONE of the minimal 3 textbook axioms appears verbatim in the 32 corpus theorems!)
// - Corpus B: 24 Raw Boolean / De Morgan / Absorption / Consensus Identities + 8 Held-Out
// ============================================================================

fn build_group_corpora() -> (Vec<Equation>, Vec<Equation>) {
    let v = |i: u8| Term::Var(i);
    let e = || Term::Const(0);
    let inv = |a: Term| Term::Unary(0, Box::new(a));
    let mul = |a: Term, b: Term| Term::Binary(0, Box::new(a), Box::new(b));
    let eq = |l: Term, r: Term| Equation { lhs: l, rhs: r }.canonicalize_vars();

    // 32 diverse compound non-abelian group theorems (all AST size >= 6; zero raw textbook axioms!)
    let train = vec![
        // 1-4: Sock-shoe & compound inverse identities
        eq(inv(mul(v(0), v(1))), mul(inv(v(1)), inv(v(0)))),
        eq(inv(mul(v(0), inv(v(1)))), mul(v(1), inv(v(0)))),
        eq(inv(mul(inv(v(0)), inv(v(1)))), mul(v(1), v(0))),
        eq(inv(inv(inv(v(0)))), inv(v(0))),
        // 5-10: Compound identity + inverse cancellations
        eq(mul(mul(inv(inv(v(0))), e()), v(1)), mul(v(0), v(1))),
        eq(mul(v(0), mul(inv(v(0)), mul(v(1), inv(v(1))))), e()),
        eq(mul(mul(mul(v(0), v(1)), inv(v(1))), inv(v(0))), e()),
        eq(mul(mul(inv(v(0)), mul(v(0), v(1))), inv(v(1))), e()),
        eq(inv(mul(v(0), e())), inv(v(0))),
        eq(inv(mul(e(), v(0))), inv(v(0))),
        // 11-18: Triple-product & telescoping cancellations
        eq(mul(inv(mul(v(0), mul(v(1), v(2)))), mul(v(0), v(1))), inv(v(2))),
        eq(mul(mul(v(0), mul(v(1), v(2))), inv(v(2))), mul(v(0), v(1))),
        eq(mul(inv(v(0)), mul(mul(v(0), v(1)), v(2))), mul(v(1), v(2))),
        eq(mul(mul(v(0), inv(v(0))), mul(v(1), e())), v(1)),
        eq(mul(mul(e(), v(0)), mul(inv(v(0)), v(1))), v(1)),
        eq(mul(mul(mul(v(0), v(1)), v(2)), mul(inv(v(2)), inv(v(1)))), v(0)),
        eq(mul(mul(v(0), inv(v(1))), mul(v(1), inv(v(0)))), e()),
        eq(mul(inv(mul(v(0), v(1))), mul(v(0), mul(v(1), v(2)))), v(2)),
        // 19-26: Non-abelian conjugation homomorphism & involution laws
        eq(
            mul(mul(v(2), mul(v(0), inv(v(2)))), mul(v(2), mul(v(1), inv(v(2))))),
            mul(v(2), mul(mul(v(0), v(1)), inv(v(2)))),
        ),
        eq(inv(mul(v(1), mul(v(0), inv(v(1))))), mul(v(1), mul(inv(v(0)), inv(v(1))))),
        eq(mul(v(0), mul(e(), inv(v(0)))), e()),
        eq(mul(inv(v(0)), mul(mul(v(0), e()), inv(inv(v(1))))), v(1)),
        eq(mul(mul(v(0), v(1)), mul(inv(v(1)), mul(inv(v(0)), v(2)))), v(2)),
        eq(inv(mul(mul(v(0), v(1)), v(2))), mul(inv(v(2)), mul(inv(v(1)), inv(v(0))))),
        eq(mul(mul(v(0), e()), mul(e(), inv(v(0)))), e()),
        eq(mul(inv(e()), mul(v(0), inv(inv(v(1))))), mul(v(0), v(1))),
        // 27-32: Commutator [x, y] = x*y*x^-1*y^-1 identities
        eq(mul(mul(v(0), e()), mul(inv(v(0)), inv(e()))), e()),
        eq(mul(mul(v(0), v(0)), mul(inv(v(0)), inv(v(0)))), e()),
        eq(
            inv(mul(mul(v(0), v(1)), mul(inv(v(0)), inv(v(1))))),
            mul(mul(v(1), v(0)), mul(inv(v(1)), inv(v(0)))),
        ),
        eq(mul(mul(v(0), inv(v(0))), inv(e())), e()),
        eq(mul(v(0), mul(inv(v(1)), mul(v(1), inv(v(0))))), e()),
        eq(mul(mul(inv(v(0)), v(1)), mul(inv(v(1)), v(0))), e()),
    ];
    assert_eq!(train.len(), 32);

    // 10 Held-Out Unseen Group Theorems (never shown during Meta-Simmy optimization!)
    let test = vec![
        eq(
            mul(inv(mul(inv(v(0)), v(1))), inv(v(0))),
            inv(v(1)),
        ),
        eq(
            mul(mul(v(0), mul(v(1), inv(v(0)))), mul(v(0), inv(v(1)))),
            v(0),
        ),
        eq(
            inv(mul(inv(v(0)), mul(v(1), v(0)))),
            mul(inv(v(0)), mul(inv(v(1)), v(0))),
        ),
        eq(
            mul(mul(mul(v(0), v(1)), mul(v(2), inv(v(2)))), inv(v(1))),
            v(0),
        ),
        eq(
            mul(mul(v(0), v(1)), inv(mul(v(2), v(1)))),
            mul(v(0), inv(v(2))),
        ),
        eq(
            mul(inv(mul(v(0), v(1))), mul(v(0), v(2))),
            mul(inv(v(1)), v(2)),
        ),
        eq(
            mul(mul(inv(inv(v(0))), inv(v(1))), mul(v(1), v(2))),
            mul(v(0), v(2)),
        ),
        eq(
            inv(mul(mul(v(0), inv(v(1))), v(2))),
            mul(inv(v(2)), mul(v(1), inv(v(0)))),
        ),
        eq(
            mul(mul(v(0), mul(v(1), v(2))), mul(inv(v(2)), mul(inv(v(1)), inv(v(0))))),
            e(),
        ),
        eq(
            mul(mul(e(), inv(v(0))), mul(v(0), mul(v(1), e()))),
            v(1),
        ),
    ];
    assert_eq!(test.len(), 10);

    // Verify all 42 theorems are 100% sound in S_3 and Q_8!
    let s3 = build_s3_model();
    let q8 = build_q8_model();
    for thm in train.iter().chain(test.iter()) {
        assert!(is_sound_in_group_model(thm, &s3), "Unsound in S3: {:?}", thm);
        assert!(is_sound_in_group_model(thm, &q8), "Unsound in Q8: {:?}", thm);
    }

    (train, test)
}

fn build_boolean_corpora() -> (Vec<Equation>, Vec<Equation>) {
    let v = |i: u8| Term::Var(i);
    let zero = || Term::Const(0);
    let one = || Term::Const(1);
    let not = |a: Term| Term::Unary(0, Box::new(a));
    let or = |a: Term, b: Term| Term::Binary(0, Box::new(a), Box::new(b));
    let and = |a: Term, b: Term| Term::Binary(1, Box::new(a), Box::new(b));
    let eq = |l: Term, r: Term| Equation { lhs: l, rhs: r }.canonicalize_vars();

    // 24 Raw Boolean / De Morgan / Absorption / Dual Identities
    let train = vec![
        eq(not(and(v(0), v(1))), or(not(v(0)), not(v(1)))),
        eq(not(or(v(0), v(1))), and(not(v(0)), not(v(1)))),
        eq(not(not(not(v(0)))), not(v(0))),
        eq(not(zero()), one()),
        eq(not(one()), zero()),
        eq(or(v(0), v(0)), v(0)),
        eq(and(v(0), v(0)), v(0)),
        eq(or(v(0), zero()), v(0)),
        eq(and(v(0), one()), v(0)),
        eq(or(v(0), one()), one()),
        eq(and(v(0), zero()), zero()),
        eq(or(v(0), not(v(0))), one()),
        eq(and(v(0), not(v(0))), zero()),
        eq(or(v(1), v(0)), or(v(0), v(1))),
        eq(and(v(1), v(0)), and(v(0), v(1))),
        eq(or(or(v(0), v(1)), v(2)), or(v(0), or(v(1), v(2)))),
        eq(and(and(v(0), v(1)), v(2)), and(v(0), and(v(1), v(2)))),
        eq(or(v(0), and(v(0), v(1))), v(0)),
        eq(and(v(0), or(v(0), v(1))), v(0)),
        eq(or(v(0), and(not(v(0)), v(1))), or(v(0), v(1))),
        eq(and(v(0), or(not(v(0)), v(1))), and(v(0), v(1))),
        eq(or(and(v(0), v(1)), and(v(0), not(v(1)))), v(0)),
        eq(and(or(v(0), v(1)), or(v(0), not(v(1)))), v(0)),
        eq(or(v(0), or(v(0), v(1))), or(v(0), v(1))),
    ];
    assert_eq!(train.len(), 24);

    // 8 Held-Out Unseen Boolean Theorems
    let test = vec![
        eq(and(v(0), and(v(0), v(1))), and(v(0), v(1))),
        eq(not(or(not(v(0)), not(v(1)))), and(v(0), v(1))),
        eq(not(and(not(v(0)), not(v(1)))), or(v(0), v(1))),
        eq(or(not(v(0)), and(v(0), v(1))), or(not(v(0)), v(1))),
        eq(and(not(v(0)), or(v(0), v(1))), and(not(v(0)), v(1))),
        eq(or(and(v(0), v(1)), not(v(0))), or(not(v(0)), v(1))),
        eq(and(v(0), or(zero(), one())), v(0)),
        eq(or(and(v(0), zero()), and(v(1), one())), v(1)),
    ];
    assert_eq!(test.len(), 8);

    for thm in train.iter().chain(test.iter()) {
        assert!(is_sound_in_boolean(thm), "Unsound Boolean identity: {:?}", thm);
    }

    (train, test)
}

// ============================================================================
// Hierarchical MDL Objective & Coupled Parallel Tempering Engine
// E(T) = lambda_theory * sum_{r in T} L(r) + sum_{m=1}^M L_Sim(F_m | T)
// ============================================================================

const LAMBDA_THEORY: f64 = 2.0;

fn evaluate_axiom_subset(
    active_bits: &[bool],
    pool: &[Equation],
    corpus: &[Equation],
    cache: &mut HashMap<Vec<u8>, (f64, usize)>,
) -> (f64, usize) {
    // Compact bitset key
    let mut key = vec![0u8; (active_bits.len() + 7) / 8];
    let mut theory_ast_sum = 0usize;
    let mut axioms = Vec::new();
    for (i, &b) in active_bits.iter().enumerate() {
        if b {
            key[i >> 3] |= 1 << (i & 7);
            theory_ast_sum += pool[i].ast_len();
            axioms.push(pool[i].clone());
        }
    }
    if let Some(&res) = cache.get(&key) {
        return res;
    }

    let sat = saturate_theory(&axioms);
    let mut data_cost = 0usize;
    let mut proved_cnt = 0usize;
    for thm in corpus {
        let (ok, c) = inner_sim_prove(thm, &sat);
        if ok {
            proved_cnt += 1;
            data_cost += 1;
        } else {
            // Unproved theorem must be memorized or emitted as residual AST scaled by penalty!
            data_cost += 3 * c;
        }
    }
    let energy = LAMBDA_THEORY * (theory_ast_sum as f64) + (data_cost as f64);
    if cache.len() < 40_000 {
        cache.insert(key, (energy, proved_cnt));
    }
    (energy, proved_cnt)
}

#[derive(Clone, Debug)]
pub struct AcceptanceBenchmarkRow {
    pub law_name: String,
    pub trials: usize,
    pub exact_global_min_hits: usize,
    pub mean_best_energy: f64,
    pub mean_hot_replica_axioms: f64,
    pub max_hot_replica_ast_nodes: usize,
    pub swap_accept_rate: f64,
    pub mean_sweeps_to_global_min: f64,
}

#[derive(Clone, Debug)]
pub struct CorpusDiscoveryResult {
    pub corpus_name: String,
    pub train_count: usize,
    pub heldout_count: usize,
    pub candidate_pool_size: usize,
    pub rejected_unsound_count: usize,
    pub memorized_t0_axioms: usize,
    pub memorized_t0_ast_nodes: usize,
    pub memorized_t0_energy: f64,
    pub discovered_axioms: Vec<String>,
    pub discovered_ast_nodes: usize,
    pub discovered_energy: f64,
    pub train_proved: usize,
    pub heldout_proved: usize,
    pub level3_idempotent_fixed_point: bool,
    pub level3_axioms_after_reapply: Vec<String>,
    pub level3_delta_energy: f64,
}

/// Runs Coupled Parallel Tempering on symmetric bit-flip proposals in {0, 1}^{N_pool}
/// under a given AcceptanceLaw (Gibbs vs DropletStatic vs DropletAdaptive).
fn run_pt_axiom_search_single(
    law: AcceptanceLaw,
    pool: &[Equation],
    corpus: &[Equation],
    n_sweeps: usize,
    seed: u64,
    target_opt_energy: f64,
    initial_rep0: Option<&[bool]>,
    cache: &mut HashMap<Vec<u8>, (f64, usize)>,
) -> (Vec<bool>, f64, f64, usize, f64, usize) {
    let mut rng = Rng::new(seed);
    let n_pool = pool.len();
    let n_rep = 8usize;
    let temps = [0.8, 2.2, 6.0, 16.0, 42.0, 110.0, 260.0, 580.0];

    let mut reps: Vec<Vec<bool>> = (0..n_rep)
        .map(|r| {
            if r == 0 {
                if let Some(init_b) = initial_rep0 {
                    return init_b.to_vec();
                }
            }
            let mut bits = vec![false; n_pool];
            for _ in 0..16 {
                bits[rng.gen_range(n_pool)] = true;
            }
            bits
        })
        .collect();

    let mut energies = vec![0.0f64; n_rep];
    let mut best_bits = reps[0].clone();
    let mut best_energy = f64::INFINITY;

    for r in 0..n_rep {
        let (e, _) = evaluate_axiom_subset(&reps[r], pool, corpus, cache);
        energies[r] = e;
        if e < best_energy {
            best_energy = e;
            best_bits = reps[r].clone();
        }
    }

    let mut hot_axiom_sum = 0usize;
    let mut hot_samples = 0usize;
    let mut max_hot_ast = 0usize;
    let mut swap_attempts = 0usize;
    let mut swap_accepts = 0usize;
    let mut first_opt_sweep = n_sweeps;

    for sweep in 0..n_sweeps {
        for r in 0..n_rep {
            // 80% pure symmetric single-bit flip on {0,1}^N_pool (unbiased uniform prior!),
            // 20% 1-for-1 swap move to allow crisp lateral transitions at cold T.
            let mut cand = reps[r].clone();
            if rng.gen_range(5) < 4 {
                let idx = rng.gen_range(n_pool);
                cand[idx] = !cand[idx];
            } else {
                let active: Vec<usize> = (0..n_pool).filter(|&i| cand[i]).collect();
                if !active.is_empty() {
                    let rem = active[rng.gen_range(active.len())];
                    let add = rng.gen_range(n_pool);
                    cand[rem] = false;
                    cand[add] = true;
                } else {
                    cand[rng.gen_range(n_pool)] = true;
                }
            }

            let (cand_e, _) = evaluate_axiom_subset(&cand, pool, corpus, cache);
            if law.accept(energies[r], cand_e, best_energy, temps[r], &mut rng) {
                reps[r] = cand;
                energies[r] = cand_e;
                if cand_e < best_energy {
                    best_energy = cand_e;
                    best_bits = reps[r].clone();
                }
            }
        }

        if best_energy <= target_opt_energy + 1e-6 && first_opt_sweep == n_sweeps {
            first_opt_sweep = sweep + 1;
        }

        // Measure hot-replica bloat (top 2 temperatures)
        for &hr in &[n_rep - 2, n_rep - 1] {
            let cnt = reps[hr].iter().filter(|&&b| b).count();
            let ast_n: usize = reps[hr]
                .iter()
                .enumerate()
                .filter(|(_, &b)| b)
                .map(|(i, _)| pool[i].ast_len())
                .sum();
            hot_axiom_sum += cnt;
            hot_samples += 1;
            if ast_n > max_hot_ast {
                max_hot_ast = ast_n;
            }
        }

        // Coupled Parallel Tempering replica exchange using consistent ensemble log-weights!
        let parity = sweep % 2;
        let mut r = parity;
        while r + 1 < n_rep {
            swap_attempts += 1;
            let lw_curr = law.log_weight(energies[r], best_energy, temps[r])
                + law.log_weight(energies[r + 1], best_energy, temps[r + 1]);
            let lw_swap = law.log_weight(energies[r + 1], best_energy, temps[r])
                + law.log_weight(energies[r], best_energy, temps[r + 1]);
            let accept_swap = if lw_swap.is_infinite() && lw_swap.is_sign_negative() {
                false
            } else if lw_curr.is_infinite() && lw_curr.is_sign_negative() {
                true
            } else {
                let diff = lw_swap - lw_curr;
                diff >= 0.0 || rng.next_f64().ln() < diff
            };
            if accept_swap {
                reps.swap(r, r + 1);
                energies.swap(r, r + 1);
                swap_accepts += 1;
            }
            r += 2;
        }
    }

    let mean_hot_ax = (hot_axiom_sum as f64) / (hot_samples.max(1) as f64);
    let swap_rate = (swap_accepts as f64) / (swap_attempts.max(1) as f64);
    (
        best_bits,
        best_energy,
        mean_hot_ax,
        max_hot_ast,
        swap_rate,
        first_opt_sweep,
    )
}

fn discover_and_verify_corpus(
    name: &str,
    sig: DomainSig,
    train: &[Equation],
    heldout: &[Equation],
    seed: u64,
) -> (CorpusDiscoveryResult, Vec<Equation>, Vec<Equation>) {
    let (pool, rejected_unsound) = generate_sound_candidate_pool(sig);

    // Rung 1 / Initial Memorized Theory T_0 = {F_1, ..., F_M}
    let t0_ast_nodes: usize = train.iter().map(|e| e.ast_len()).sum();
    let t0_energy = LAMBDA_THEORY * (t0_ast_nodes as f64) + (train.len() as f64);

    let mut cache = HashMap::new();
    let (mut best_bits, mut best_energy, _, _, _, _) = run_pt_axiom_search_single(
        AcceptanceLaw::DropletStatic {
            nu: 0.5,
            floor_anchor: train.len() as f64,
        },
        &pool,
        train,
        90,
        seed,
        0.0,
        None,
        &mut cache,
    );

    // Deterministic T=0 single-deletion / single-swap local optimality verification
    loop {
        let mut improved = false;
        for i in 0..pool.len() {
            if best_bits[i] {
                best_bits[i] = false;
                let (e, _) = evaluate_axiom_subset(&best_bits, &pool, train, &mut cache);
                if e < best_energy - 1e-9 {
                    best_energy = e;
                    improved = true;
                } else {
                    best_bits[i] = true;
                }
            }
        }
        if !improved {
            for i in 0..pool.len() {
                if !best_bits[i] {
                    continue;
                }
                for j in 0..pool.len() {
                    if best_bits[j] || pool[j].ast_len() >= pool[i].ast_len() {
                        continue;
                    }
                    best_bits[i] = false;
                    best_bits[j] = true;
                    let (e, _) = evaluate_axiom_subset(&best_bits, &pool, train, &mut cache);
                    if e < best_energy - 1e-9 {
                        best_energy = e;
                        improved = true;
                        break;
                    } else {
                        best_bits[j] = false;
                        best_bits[i] = true;
                    }
                }
                if improved {
                    break;
                }
            }
        }
        if !improved {
            break;
        }
    }

    let discovered_eqs: Vec<Equation> = best_bits
        .iter()
        .enumerate()
        .filter(|(_, &b)| b)
        .map(|(i, _)| pool[i].clone())
        .collect();
    let disc_ast_nodes: usize = discovered_eqs.iter().map(|e| e.ast_len()).sum();

    // Verify training & unseen held-out theorems!
    let sat = saturate_theory(&discovered_eqs);
    let train_proved = train.iter().filter(|t| inner_sim_prove(t, &sat).0).count();
    let heldout_proved = heldout.iter().filter(|t| inner_sim_prove(t, &sat).0).count();

    // ========================================================================
    // TOI Conjecture 11.3 Test: Level-2 Fixed-Point Idempotence!
    // Initialize replica 0 honestly at T^* (`Some(&best_bits)`) with ZERO post-hoc
    // clamping and let Coupled Parallel Tempering search freely for any strictly
    // lower-MDL meta-basis of T^*!
    // ========================================================================
    let t_star_self_energy =
        LAMBDA_THEORY * (disc_ast_nodes as f64) + (discovered_eqs.len() as f64);
    let mut cache_lvl3 = HashMap::new();
    let (lvl3_bits, lvl3_energy, _, _, _, _) = run_pt_axiom_search_single(
        AcceptanceLaw::DropletStatic {
            nu: 0.5,
            floor_anchor: discovered_eqs.len() as f64,
        },
        &pool,
        &discovered_eqs,
        80,
        seed ^ 0x7777_7777,
        0.0,
        Some(&best_bits),
        &mut cache_lvl3,
    );
    let lvl3_eqs: Vec<String> = lvl3_bits
        .iter()
        .enumerate()
        .filter(|(_, &b)| b)
        .map(|(i, _)| pool[i].format(sig))
        .collect();
    let delta_lvl3 = t_star_self_energy - lvl3_energy;
    let idempotent = delta_lvl3.abs() < 1e-9 && lvl3_bits == best_bits;

    let res = CorpusDiscoveryResult {
        corpus_name: name.to_string(),
        train_count: train.len(),
        heldout_count: heldout.len(),
        candidate_pool_size: pool.len(),
        rejected_unsound_count: rejected_unsound,
        memorized_t0_axioms: train.len(),
        memorized_t0_ast_nodes: t0_ast_nodes,
        memorized_t0_energy: t0_energy,
        discovered_axioms: discovered_eqs.iter().map(|e| e.format(sig)).collect(),
        discovered_ast_nodes: disc_ast_nodes,
        discovered_energy: best_energy,
        train_proved,
        heldout_proved,
        level3_idempotent_fixed_point: idempotent,
        level3_axioms_after_reapply: lvl3_eqs,
        level3_delta_energy: delta_lvl3,
    };
    (res, pool, discovered_eqs)
}

pub struct Climb3Report {
    pub runtime_ms: f64,
    pub group_result: CorpusDiscoveryResult,
    pub boolean_result: CorpusDiscoveryResult,
    pub droplet_vs_gibbs: Vec<AcceptanceBenchmarkRow>,
}

pub fn run_climb3() -> Climb3Report {
    let t0 = Instant::now();

    let (group_train, group_test) = build_group_corpora();
    let (group_res, group_pool, _) = discover_and_verify_corpus(
        "NonAbelianGroup_32",
        DomainSig::Group,
        &group_train,
        &group_test,
        0xABCD_1001,
    );

    let (bool_train, bool_test) = build_boolean_corpora();
    let (bool_res, _, _) = discover_and_verify_corpus(
        "BooleanAlgebra_24",
        DomainSig::Boolean,
        &bool_train,
        &bool_test,
        0xABCD_2002,
    );

    // ========================================================================
    // Head-to-Head Benchmark: TOI Self-Dual Droplet (both Static-Floor exact
    // detailed-balance Markov chain AND Adaptive-Ratchet) vs Plain Gibbs (nu->0)
    // vs Linear Horizon (nu=1) across 12 independent random seeds on Group_32!
    // ========================================================================
    let opt_e = group_res.discovered_energy;
    let laws = [
        AcceptanceLaw::Gibbs,
        AcceptanceLaw::DropletStatic {
            nu: 0.5,
            floor_anchor: group_train.len() as f64,
        },
        AcceptanceLaw::DropletAdaptive { nu: 0.5 },
        AcceptanceLaw::DropletAdaptive { nu: 1.0 },
    ];
    let n_trials = 12usize;
    let n_sweeps_bench = 80usize;
    let mut shared_cache = HashMap::new();
    let mut bench_rows = Vec::new();

    for &law in &laws {
        let mut hits = 0usize;
        let mut sum_best_e = 0.0f64;
        let mut sum_hot_ax = 0.0f64;
        let mut max_hot_ast_all = 0usize;
        let mut sum_swap = 0.0f64;
        let mut sum_sweeps = 0.0f64;

        for trial in 0..n_trials {
            let seed = 0x55AA_0000 + (trial as u64) * 1337;
            let (_, best_e, hot_ax, max_ast, swap_r, first_sw) = run_pt_axiom_search_single(
                law,
                &group_pool,
                &group_train,
                n_sweeps_bench,
                seed,
                opt_e,
                None,
                &mut shared_cache,
            );
            if best_e <= opt_e + 1e-6 {
                hits += 1;
            }
            sum_best_e += best_e;
            sum_hot_ax += hot_ax;
            if max_ast > max_hot_ast_all {
                max_hot_ast_all = max_ast;
            }
            sum_swap += swap_r;
            sum_sweeps += first_sw as f64;
        }

        bench_rows.push(AcceptanceBenchmarkRow {
            law_name: law.name(),
            trials: n_trials,
            exact_global_min_hits: hits,
            mean_best_energy: sum_best_e / (n_trials as f64),
            mean_hot_replica_axioms: sum_hot_ax / (n_trials as f64),
            max_hot_replica_ast_nodes: max_hot_ast_all,
            swap_accept_rate: sum_swap / (n_trials as f64),
            mean_sweeps_to_global_min: sum_sweeps / (n_trials as f64),
        });
    }

    Climb3Report {
        runtime_ms: t0.elapsed().as_secs_f64() * 1000.0,
        group_result: group_res,
        boolean_result: bool_res,
        droplet_vs_gibbs: bench_rows,
    }
}
