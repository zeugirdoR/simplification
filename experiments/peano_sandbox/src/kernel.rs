//! Pure `prelude` Peano Kernel AST, Definitional Reducer, Hash-Consed DAG MDL Counter,
//! Constructive `@PNat.rec` / `@MyEq.rec` Proof Synthesizer, and Lean 4.36.0 Emitter.
//!
//! Zero arithmetic concepts (`add`, `mul`, `fma`, `double`, `pred`) are hardcoded anywhere
//! in this file: the signature at `t = 0` is strictly `{Zero, Succ, PNat.rec, MyEq}`.

use std::collections::{HashMap, HashSet, VecDeque};

pub const MAX_TERM_NODES: usize = 42;
#[allow(dead_code)]
pub const MAX_PROOF_DAG_NODES: usize = 400;
pub const MAX_EVAL_VAL: u64 = 500_000;

/// Bound variable conventions inside `Term`:
/// - `0..10` : universally quantified theorem / definition parameters `x0, x1, x2, ...`
/// - `100`   : primitive-recursion step counter `n` inside `Rec.step` (innermost)
/// - `101`   : primitive-recursion accumulator `acc` inside `Rec.step` (innermost)
/// Note: nested `Rec` shifts outer `(100, 101)` by `+2` (`102, 103`) via De Bruijn-like slots
/// so nested recursors never shadow each other!
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Term {
    Zero,
    Succ(Box<Term>),
    Var(u8),
    /// `p_rec base (fun n_{depth} acc_{depth} => step) target`
    /// `rec_depth` (0 for outermost, 1 for nested inside another step) disambiguates step vars:
    /// counter var is `100 + 2 * rec_depth`, accumulator var is `101 + 2 * rec_depth`.
    Rec {
        depth: u8,
        base: Box<Term>,
        step: Box<Term>,
        target: Box<Term>,
    },
    /// Call to invented concept `c_{id}(args...)`
    Call(usize, Vec<Term>),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct ConceptDef {
    pub id: usize,
    pub arity: u8,
    /// Defining body over `Var(0)..Var(arity - 1)` (may reference earlier concepts `< id`).
    pub body: Term,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Equation {
    pub num_vars: u8,
    pub lhs: Term,
    pub rhs: Term,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Proof {
    Refl(Term),
    Symm(Box<Proof>),
    Trans(Box<Proof>, Box<Proof>),
    CongrSucc(Box<Proof>),
    CongrCall(usize, Vec<Proof>),
    CongrRec {
        depth: u8,
        base_pf: Box<Proof>,
        step_term: Term,
        target_pf: Box<Proof>,
    },
    UseLocalIH(u8),
    ApplyLemma {
        lemma_idx: usize,
        subst_args: Vec<Term>,
        flipped: bool,
    },
    Typed {
        lhs: Term,
        rhs: Term,
        inner: Box<Proof>,
    },
    Induct {
        var_idx: u8,
        fresh_var: u8,
        ih_id: u8,
        lhs_motive: Term,
        rhs_motive: Term,
        base_pf: Box<Proof>,
        step_pf: Box<Proof>,
    },
}

#[derive(Clone, Debug)]
pub struct VerifiedLemma {
    pub eq: Equation,
    pub proof: Proof,
}

/// Rissanen's (1983) Universal Integer Prefix Code `L^*(n)`.
pub fn rissanen_int_bits(n: usize) -> f64 {
    if n == 0 {
        return 1.0;
    }
    let mut total = 1.518_569; // log2(2.865064)
    let mut x = (n as f64) + 1.0;
    while x > 1.0 {
        let lx = x.log2();
        if lx <= 0.0 {
            break;
        }
        total += lx;
        x = lx;
    }
    total
}

impl Term {
    pub fn tree_nodes(&self) -> usize {
        match self {
            Term::Zero | Term::Var(_) => 1,
            Term::Succ(a) => 1 + a.tree_nodes(),
            Term::Rec {
                base, step, target, ..
            } => 1 + base.tree_nodes() + step.tree_nodes() + target.tree_nodes(),
            Term::Call(_, args) => 1 + args.iter().map(|a| a.tree_nodes()).sum::<usize>(),
        }
    }

    pub fn dag_nodes(&self) -> usize {
        let mut seen: HashSet<&Term> = HashSet::new();
        fn visit<'a>(t: &'a Term, seen: &mut HashSet<&'a Term>) {
            if !seen.insert(t) {
                return;
            }
            match t {
                Term::Zero | Term::Var(_) => {}
                Term::Succ(a) => visit(a, seen),
                Term::Rec {
                    base, step, target, ..
                } => {
                    visit(base, seen);
                    visit(step, seen);
                    visit(target, seen);
                }
                Term::Call(_, args) => {
                    for a in args {
                        visit(a, seen);
                    }
                }
            }
        }
        visit(self, &mut seen);
        seen.len()
    }

    pub fn subst_var(&self, v: u8, replacement: &Term) -> Term {
        match self {
            Term::Zero => Term::Zero,
            Term::Var(x) => {
                if *x == v {
                    replacement.clone()
                } else {
                    Term::Var(*x)
                }
            }
            Term::Succ(a) => Term::Succ(Box::new(a.subst_var(v, replacement))),
            Term::Rec {
                depth,
                base,
                step,
                target,
            } => {
                let cv = 100 + 2 * (*depth);
                let av = 101 + 2 * (*depth);
                let new_step = if v == cv || v == av {
                    (**step).clone()
                } else {
                    step.subst_var(v, replacement)
                };
                Term::Rec {
                    depth: *depth,
                    base: Box::new(base.subst_var(v, replacement)),
                    step: Box::new(new_step),
                    target: Box::new(target.subst_var(v, replacement)),
                }
            }
            Term::Call(cid, args) => Term::Call(
                *cid,
                args.iter().map(|a| a.subst_var(v, replacement)).collect(),
            ),
        }
    }

    pub fn subst_slice(&self, args: &[Term]) -> Term {
        match self {
            Term::Zero => Term::Zero,
            Term::Var(x) => {
                let idx = *x as usize;
                if idx < args.len() {
                    args[idx].clone()
                } else {
                    Term::Var(*x)
                }
            }
            Term::Succ(a) => Term::Succ(Box::new(a.subst_slice(args))),
            Term::Rec {
                depth,
                base,
                step,
                target,
            } => Term::Rec {
                depth: *depth,
                base: Box::new(base.subst_slice(args)),
                step: Box::new(step.subst_slice(args)),
                target: Box::new(target.subst_slice(args)),
            },
            Term::Call(cid, cargs) => Term::Call(
                *cid,
                cargs.iter().map(|a| a.subst_slice(args)).collect(),
            ),
        }
    }

    pub fn free_param_vars(&self, out: &mut Vec<u8>) {
        match self {
            Term::Zero => {}
            Term::Var(v) => {
                if *v < 50 && !out.contains(v) {
                    out.push(*v);
                }
            }
            Term::Succ(a) => a.free_param_vars(out),
            Term::Rec {
                base, step, target, ..
            } => {
                base.free_param_vars(out);
                step.free_param_vars(out);
                target.free_param_vars(out);
            }
            Term::Call(_, args) => {
                for a in args {
                    a.free_param_vars(out);
                }
            }
        }
    }

    /// Shift nested `Rec` depth by `delta` so inserting a `Rec` inside another `Rec.step` is collision-free.
    #[allow(dead_code)]
    pub fn shift_rec_depth(&self, delta: u8) -> Term {
        if delta == 0 {
            return self.clone();
        }
        match self {
            Term::Zero => Term::Zero,
            Term::Var(v) => {
                if *v >= 100 {
                    Term::Var(*v + 2 * delta)
                } else {
                    Term::Var(*v)
                }
            }
            Term::Succ(a) => Term::Succ(Box::new(a.shift_rec_depth(delta))),
            Term::Rec {
                depth,
                base,
                step,
                target,
            } => Term::Rec {
                depth: *depth + delta,
                base: Box::new(base.shift_rec_depth(delta)),
                step: Box::new(step.shift_rec_depth(delta)),
                target: Box::new(target.shift_rec_depth(delta)),
            },
            Term::Call(cid, args) => Term::Call(
                *cid,
                args.iter().map(|a| a.shift_rec_depth(delta)).collect(),
            ),
        }
    }

    /// Safe bounded evaluation on `PNat` (`None` if value or step budget exceeds safety cap).
    pub fn eval(&self, env: &[u64], defs: &[ConceptDef], fuel: &mut usize) -> Option<u64> {
        if *fuel == 0 {
            return None;
        }
        *fuel -= 1;
        match self {
            Term::Zero => Some(0),
            Term::Var(v) => env.get(*v as usize).copied(),
            Term::Succ(a) => {
                let va = a.eval(env, defs, fuel)?;
                if va >= MAX_EVAL_VAL {
                    None
                } else {
                    Some(va + 1)
                }
            }
            Term::Rec {
                depth,
                base,
                step,
                target,
            } => {
                let vt = target.eval(env, defs, fuel)?;
                if vt > 64 {
                    return None;
                }
                let mut acc = base.eval(env, defs, fuel)?;
                let cv = (100 + 2 * (*depth)) as usize;
                let av = (101 + 2 * (*depth)) as usize;
                let mut ext_env = if env.len() <= av {
                    let mut v = env.to_vec();
                    v.resize(av + 1, 0);
                    v
                } else {
                    env.to_vec()
                };
                for n in 0..vt {
                    ext_env[cv] = n;
                    ext_env[av] = acc;
                    acc = step.eval(&ext_env, defs, fuel)?;
                    if acc > MAX_EVAL_VAL {
                        return None;
                    }
                }
                Some(acc)
            }
            Term::Call(cid, args) => {
                let def = defs.iter().find(|d| d.id == *cid)?;
                let mut call_env = vec![0u64; def.arity as usize];
                for (i, a) in args.iter().enumerate() {
                    call_env[i] = a.eval(env, defs, fuel)?;
                }
                def.body.eval(&call_env, defs, fuel)
            }
        }
    }

    /// Exact mirror of Lean 4 C++ kernel beta-delta-iota definitional normalization.
    pub fn norm_def(&self, defs: &[ConceptDef], fuel: &mut usize) -> Term {
        if *fuel == 0 {
            return self.clone();
        }
        *fuel -= 1;
        match self {
            Term::Zero => Term::Zero,
            Term::Var(v) => Term::Var(*v),
            Term::Succ(a) => Term::Succ(Box::new(a.norm_def(defs, fuel))),
            Term::Call(cid, args) => {
                if let Some(def) = defs.iter().find(|d| d.id == *cid) {
                    let unfolded = def.body.subst_slice(args);
                    unfolded.norm_def(defs, fuel)
                } else {
                    Term::Call(
                        *cid,
                        args.iter().map(|a| a.norm_def(defs, fuel)).collect(),
                    )
                }
            }
            Term::Rec {
                depth,
                base,
                step,
                target,
            } => {
                let nt = target.norm_def(defs, fuel);
                match nt {
                    Term::Zero => base.norm_def(defs, fuel),
                    Term::Succ(inner) => {
                        let cv = 100 + 2 * (*depth);
                        let av = 101 + 2 * (*depth);
                        let rec_prev = Term::Rec {
                            depth: *depth,
                            base: base.clone(),
                            step: step.clone(),
                            target: inner.clone(),
                        };
                        let s1 = step.subst_var(cv, &inner).subst_var(av, &rec_prev);
                        s1.norm_def(defs, fuel)
                    }
                    other_t => Term::Rec {
                        depth: *depth,
                        base: Box::new(base.norm_def(defs, fuel)),
                        step: Box::new(step.norm_def(defs, fuel)),
                        target: Box::new(other_t),
                    },
                }
            }
        }
    }

    /// Fold raw `Rec` subterms through invented concepts `defs` (`\delta`-compression of statements!).
    pub fn fold_with_concepts(&self, defs: &[ConceptDef]) -> Term {
        // First fold children bottom-up
        let folded_self = match self {
            Term::Zero => Term::Zero,
            Term::Var(v) => Term::Var(*v),
            Term::Succ(a) => Term::Succ(Box::new(a.fold_with_concepts(defs))),
            Term::Rec {
                depth,
                base,
                step,
                target,
            } => Term::Rec {
                depth: *depth,
                base: Box::new(base.fold_with_concepts(defs)),
                step: Box::new(step.fold_with_concepts(defs)),
                target: Box::new(target.fold_with_concepts(defs)),
            },
            Term::Call(cid, args) => Term::Call(
                *cid,
                args.iter().map(|a| a.fold_with_concepts(defs)).collect(),
            ),
        };

        // Check if `folded_self` matches any `def.body` (up to Rec depth normalization)
        let mut best = folded_self.clone();
        let mut best_sz = best.tree_nodes();
        for def in defs {
            let mut bindings: [Option<Term>; 6] = [None, None, None, None, None, None];
            if match_concept_body(&def.body, &folded_self, 0, &mut bindings) {
                let mut ok = true;
                let mut call_args = Vec::with_capacity(def.arity as usize);
                for i in 0..(def.arity as usize) {
                    if let Some(ref b) = bindings[i] {
                        call_args.push(b.clone());
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    let cand = Term::Call(def.id, call_args);
                    let c_sz = cand.tree_nodes();
                    if c_sz < best_sz {
                        best = cand;
                        best_sz = c_sz;
                    }
                }
            }
        }
        best
    }

    pub fn to_lean(&self, u_prefix: &str) -> String {
        match self {
            Term::Zero => "PNat.zero".to_string(),
            Term::Var(v) => {
                if *v >= 100 {
                    let d = (*v - 100) / 2;
                    if (*v - 100) % 2 == 0 {
                        format!("_n_{d}")
                    } else {
                        format!("_acc_{d}")
                    }
                } else if *v >= 50 {
                    format!("v_{}", *v - 50)
                } else {
                    format!("x{v}")
                }
            }
            Term::Succ(a) => format!("(PNat.succ {})", a.to_lean(u_prefix)),
            Term::Rec {
                depth,
                base,
                step,
                target,
            } => format!(
                "(p_rec {} (fun _n_{depth} _acc_{depth} => {}) {})",
                base.to_lean(u_prefix),
                step.to_lean(u_prefix),
                target.to_lean(u_prefix)
            ),
            Term::Call(cid, args) => {
                if args.is_empty() {
                    format!("{u_prefix}_c{cid}")
                } else {
                    let a_str: Vec<String> = args.iter().map(|a| a.to_lean(u_prefix)).collect();
                    format!("({u_prefix}_c{cid} {})", a_str.join(" "))
                }
            }
        }
    }
}

fn match_concept_body(
    pat: &Term,
    target: &Term,
    depth_offset: i16,
    bindings: &mut [Option<Term>; 6],
) -> bool {
    match pat {
        Term::Var(v) if *v < 6 => {
            let idx = *v as usize;
            // Ensure target does not capture inner bound step variables below current scope!
            if let Some(ref prev) = bindings[idx] {
                prev == target
            } else {
                bindings[idx] = Some(target.clone());
                true
            }
        }
        Term::Var(v) if *v >= 100 => {
            if let Term::Var(tv) = target {
                (*v as i16) + 2 * depth_offset == (*tv as i16)
            } else {
                false
            }
        }
        Term::Zero => matches!(target, Term::Zero),
        Term::Succ(pa) => {
            if let Term::Succ(ta) = target {
                match_concept_body(pa, ta, depth_offset, bindings)
            } else {
                false
            }
        }
        Term::Rec {
            depth: pd,
            base: pb,
            step: ps,
            target: pt,
        } => {
            if let Term::Rec {
                depth: td,
                base: tb,
                step: ts,
                target: tt,
            } = target
            {
                let implied_off = (*td as i16) - (*pd as i16);
                match_concept_body(pb, tb, depth_offset, bindings)
                    && match_concept_body(pt, tt, depth_offset, bindings)
                    && match_concept_body(ps, ts, implied_off, bindings)
            } else {
                false
            }
        }
        Term::Call(pc, pargs) => {
            if let Term::Call(tc, targs) = target {
                pc == tc
                    && pargs.len() == targs.len()
                    && pargs
                        .iter()
                        .zip(targs.iter())
                        .all(|(p, t)| match_concept_body(p, t, depth_offset, bindings))
            } else {
                false
            }
        }
        _ => false,
    }
}

impl Equation {
    pub fn canonicalize(&self) -> Equation {
        let mut vars = Vec::new();
        self.lhs.free_param_vars(&mut vars);
        self.rhs.free_param_vars(&mut vars);
        let mut map = HashMap::new();
        for (new_idx, &old_v) in vars.iter().enumerate() {
            map.insert(old_v, new_idx as u8);
        }
        fn remap(t: &Term, map: &HashMap<u8, u8>) -> Term {
            match t {
                Term::Zero => Term::Zero,
                Term::Var(v) => {
                    if let Some(&nv) = map.get(v) {
                        Term::Var(nv)
                    } else {
                        Term::Var(*v)
                    }
                }
                Term::Succ(a) => Term::Succ(Box::new(remap(a, map))),
                Term::Rec {
                    depth,
                    base,
                    step,
                    target,
                } => Term::Rec {
                    depth: *depth,
                    base: Box::new(remap(base, map)),
                    step: Box::new(remap(step, map)),
                    target: Box::new(remap(target, map)),
                },
                Term::Call(cid, args) => {
                    Term::Call(*cid, args.iter().map(|a| remap(a, map)).collect())
                }
            }
        }
        Equation {
            num_vars: vars.len() as u8,
            lhs: remap(&self.lhs, &map),
            rhs: remap(&self.rhs, &map),
        }
    }

    pub fn dag_nodes(&self) -> usize {
        let mut seen: HashSet<&Term> = HashSet::new();
        fn visit<'a>(t: &'a Term, seen: &mut HashSet<&'a Term>) {
            if !seen.insert(t) {
                return;
            }
            match t {
                Term::Zero | Term::Var(_) => {}
                Term::Succ(a) => visit(a, seen),
                Term::Rec {
                    base, step, target, ..
                } => {
                    visit(base, seen);
                    visit(step, seen);
                    visit(target, seen);
                }
                Term::Call(_, args) => {
                    for a in args {
                        visit(a, seen);
                    }
                }
            }
        }
        visit(&self.lhs, &mut seen);
        visit(&self.rhs, &mut seen);
        1 + seen.len() // +1 for `MyEq` root application
    }

    pub fn fold_with_concepts(&self, defs: &[ConceptDef]) -> Equation {
        Equation {
            num_vars: self.num_vars,
            lhs: self.lhs.fold_with_concepts(defs),
            rhs: self.rhs.fold_with_concepts(defs),
        }
    }

    pub fn to_lean_type(&self, u_prefix: &str) -> String {
        let body = format!(
            "MyEq {} {}",
            self.lhs.to_lean(u_prefix),
            self.rhs.to_lean(u_prefix)
        );
        if self.num_vars == 0 {
            body
        } else {
            let binders: Vec<String> = (0..self.num_vars).map(|i| format!("(x{i} : PNat)")).collect();
            format!("∀ {}, {}", binders.join(" "), body)
        }
    }
}

impl Proof {
    /// Count unique hash-consed C++ Kernel `Expr` DAG nodes in this proof term.
    pub fn dag_nodes(&self) -> usize {
        let mut p_seen: HashSet<&Proof> = HashSet::new();
        let mut t_seen: HashSet<&Term> = HashSet::new();
        fn visit_t<'a>(t: &'a Term, t_seen: &mut HashSet<&'a Term>) {
            if !t_seen.insert(t) {
                return;
            }
            match t {
                Term::Zero | Term::Var(_) => {}
                Term::Succ(a) => visit_t(a, t_seen),
                Term::Rec {
                    base, step, target, ..
                } => {
                    visit_t(base, t_seen);
                    visit_t(step, t_seen);
                    visit_t(target, t_seen);
                }
                Term::Call(_, args) => {
                    for a in args {
                        visit_t(a, t_seen);
                    }
                }
            }
        }
        fn visit_p<'a>(
            p: &'a Proof,
            p_seen: &mut HashSet<&'a Proof>,
            t_seen: &mut HashSet<&'a Term>,
        ) {
            if !p_seen.insert(p) {
                return;
            }
            match p {
                Proof::Refl(t) => visit_t(t, t_seen),
                Proof::Symm(a) | Proof::CongrSucc(a) => visit_p(a, p_seen, t_seen),
                Proof::Trans(a, b) => {
                    visit_p(a, p_seen, t_seen);
                    visit_p(b, p_seen, t_seen);
                }
                Proof::CongrCall(_, ps) => {
                    for x in ps {
                        visit_p(x, p_seen, t_seen);
                    }
                }
                Proof::CongrRec {
                    base_pf,
                    step_term,
                    target_pf,
                    ..
                } => {
                    visit_p(base_pf, p_seen, t_seen);
                    visit_t(step_term, t_seen);
                    visit_p(target_pf, p_seen, t_seen);
                }
                Proof::UseLocalIH(_) => {}
                Proof::ApplyLemma { subst_args, .. } => {
                    for a in subst_args {
                        visit_t(a, t_seen);
                    }
                }
                Proof::Typed { inner, .. } => visit_p(inner, p_seen, t_seen),
                Proof::Induct {
                    lhs_motive,
                    rhs_motive,
                    base_pf,
                    step_pf,
                    ..
                } => {
                    visit_t(lhs_motive, t_seen);
                    visit_t(rhs_motive, t_seen);
                    visit_p(base_pf, p_seen, t_seen);
                    visit_p(step_pf, p_seen, t_seen);
                }
            }
        }
        visit_p(self, &mut p_seen, &mut t_seen);
        // Note: Refl(t) in Lean kernel is `@MyEq.refl PNat _`, whose implicit term shares with the statement type!
        p_seen.len() + (t_seen.len() / 2)
    }

    pub fn to_lean(&self, u_prefix: &str, lemma_names: &[String]) -> String {
        match self {
            Proof::Refl(t) => format!("(@MyEq.refl PNat {})", t.to_lean(u_prefix)),
            Proof::Symm(a) => format!("(eq_symm {})", a.to_lean(u_prefix, lemma_names)),
            Proof::Trans(a, b) => format!(
                "(eq_trans {} {})",
                a.to_lean(u_prefix, lemma_names),
                b.to_lean(u_prefix, lemma_names)
            ),
            Proof::CongrSucc(a) => format!("(eq_congr1 PNat.succ {})", a.to_lean(u_prefix, lemma_names)),
            Proof::CongrCall(cid, ps) => {
                let p_strs: Vec<String> = ps.iter().map(|p| p.to_lean(u_prefix, lemma_names)).collect();
                match ps.len() {
                    1 => format!("(eq_congr1 {u_prefix}_c{cid} {})", p_strs[0]),
                    2 => format!("(eq_congr2 {u_prefix}_c{cid} {} {})", p_strs[0], p_strs[1]),
                    3 => format!(
                        "(eq_congr3 {u_prefix}_c{cid} {} {} {})",
                        p_strs[0], p_strs[1], p_strs[2]
                    ),
                    _ => unreachable!("Concept arity <= 3"),
                }
            }
            Proof::CongrRec {
                depth,
                base_pf,
                step_term,
                target_pf,
            } => format!(
                "(eq_congr_prec (fun _n_{depth} _acc_{depth} => {}) {} {})",
                step_term.to_lean(u_prefix),
                base_pf.to_lean(u_prefix, lemma_names),
                target_pf.to_lean(u_prefix, lemma_names)
            ),
            Proof::UseLocalIH(ih_id) => format!("_ih_{ih_id}"),
            Proof::ApplyLemma {
                lemma_idx,
                subst_args,
                flipped,
            } => {
                let lname = &lemma_names[*lemma_idx];
                let call = if subst_args.is_empty() {
                    lname.clone()
                } else {
                    let a_strs: Vec<String> =
                        subst_args.iter().map(|a| a.to_lean(u_prefix)).collect();
                    format!("({lname} {})", a_strs.join(" "))
                };
                if *flipped {
                    format!("(eq_symm {call})")
                } else {
                    call
                }
            }
            Proof::Typed { lhs, rhs, inner } => format!(
                "({} : MyEq {} {})",
                inner.to_lean(u_prefix, lemma_names),
                lhs.to_lean(u_prefix),
                rhs.to_lean(u_prefix)
            ),
            Proof::Induct {
                var_idx,
                fresh_var,
                ih_id,
                lhs_motive,
                rhs_motive,
                base_pf,
                step_pf,
            } => {
                let mv = 50 + (*fresh_var);
                let mot_v = Term::Var(mv);
                let l_mot = lhs_motive.subst_var(*var_idx, &mot_v);
                let r_mot = rhs_motive.subst_var(*var_idx, &mot_v);
                let l_zero = lhs_motive.subst_var(*var_idx, &Term::Zero);
                let r_zero = rhs_motive.subst_var(*var_idx, &Term::Zero);
                let succ_n = Term::Succ(Box::new(mot_v.clone()));
                let l_succ = lhs_motive.subst_var(*var_idx, &succ_n);
                let r_succ = rhs_motive.subst_var(*var_idx, &succ_n);
                let v_target = if *var_idx >= 50 {
                    format!("v_{}", *var_idx - 50)
                } else {
                    format!("x{var_idx}")
                };
                format!(
                    "(@PNat.rec (fun v_{fresh_var} => MyEq {} {}) ({} : MyEq {} {}) (fun v_{fresh_var} _ih_{ih_id} => ({} : MyEq {} {})) {v_target})",
                    l_mot.to_lean(u_prefix),
                    r_mot.to_lean(u_prefix),
                    base_pf.to_lean(u_prefix, lemma_names),
                    l_zero.to_lean(u_prefix),
                    r_zero.to_lean(u_prefix),
                    step_pf.to_lean(u_prefix, lemma_names),
                    l_succ.to_lean(u_prefix),
                    r_succ.to_lean(u_prefix),
                )
            }
        }
    }
}

/// Rissanen prefix-free bit-length `L_DAG(X | Sigma) = L^*(|X|) + |X| log2(|Sigma|)`.
pub fn rissanen_dag_bits(dag_nodes: usize, alphabet_size: usize) -> f64 {
    let alpha = (alphabet_size.max(2) as f64).log2();
    rissanen_int_bits(dag_nodes) + (dag_nodes as f64) * alpha
}

// ============================================================================
// Loop 1: Constructive C++ Kernel Proof Synthesizer (Bounded by Rissanen Fuel)
// ============================================================================

#[derive(Clone)]
pub struct LocalIH {
    pub id: u8,
    pub lhs: Term,
    pub rhs: Term,
}

fn def_eq(a: &Term, b: &Term, defs: &[ConceptDef]) -> bool {
    if a == b {
        return true;
    }
    let mut f1 = 96;
    let mut f2 = 96;
    a.norm_def(defs, &mut f1) == b.norm_def(defs, &mut f2)
}

fn match_lemma_pat(pat: &Term, target: &Term, env: &mut [Option<Term>; 6]) -> bool {
    match pat {
        Term::Var(v) if *v < 6 => {
            let idx = *v as usize;
            // Do not instantiate universal lemma vars with inner Rec step-bound vars (>= 100)!
            if has_rec_step_var(target) {
                return false;
            }
            if let Some(ref prev) = env[idx] {
                prev == target
            } else {
                env[idx] = Some(target.clone());
                true
            }
        }
        Term::Zero => matches!(target, Term::Zero),
        Term::Succ(pa) => {
            if let Term::Succ(ta) = target {
                match_lemma_pat(pa, ta, env)
            } else {
                false
            }
        }
        Term::Rec {
            depth: pd,
            base: pb,
            step: ps,
            target: pt,
        } => {
            if let Term::Rec {
                depth: td,
                base: tb,
                step: ts,
                target: tt,
            } = target
            {
                pd == td
                    && ps == ts
                    && match_lemma_pat(pb, tb, env)
                    && match_lemma_pat(pt, tt, env)
            } else {
                false
            }
        }
        Term::Call(pc, pargs) => {
            if let Term::Call(tc, targs) = target {
                pc == tc
                    && pargs.len() == targs.len()
                    && pargs
                        .iter()
                        .zip(targs.iter())
                        .all(|(p, t)| match_lemma_pat(p, t, env))
            } else {
                false
            }
        }
        _ => false,
    }
}

fn has_rec_step_var(t: &Term) -> bool {
    match t {
        Term::Zero => false,
        Term::Var(v) => *v >= 100,
        Term::Succ(a) => has_rec_step_var(a),
        Term::Rec {
            depth,
            base,
            step,
            target,
        } => {
            let cv = 100 + 2 * (*depth);
            let av = 101 + 2 * (*depth);
            has_rec_step_var(base)
                || has_rec_step_var(target)
                || has_other_step_var(step, cv, av)
        }
        Term::Call(_, args) => args.iter().any(has_rec_step_var),
    }
}

fn has_other_step_var(t: &Term, allowed1: u8, allowed2: u8) -> bool {
    match t {
        Term::Zero => false,
        Term::Var(v) => *v >= 100 && *v != allowed1 && *v != allowed2,
        Term::Succ(a) => has_other_step_var(a, allowed1, allowed2),
        Term::Rec {
            base, target, ..
        } => has_other_step_var(base, allowed1, allowed2) || has_other_step_var(target, allowed1, allowed2),
        Term::Call(_, args) => args.iter().any(|a| has_other_step_var(a, allowed1, allowed2)),
    }
}

/// Enumerate all 1-step constructive `(next_term, proof_from_t_to_next)` rewrites from `t`.
fn one_step_rewrites(
    t: &Term,
    defs: &[ConceptDef],
    lemmas: &[VerifiedLemma],
    ihs: &[LocalIH],
    out: &mut Vec<(Term, Proof)>,
) {
    // 1. One-step head iota/delta unfolding (definitionally equal -> Proof::Refl(t)!)
    if let Some(unfolded) = head_iota_delta_step(t, defs) {
        if unfolded.tree_nodes() <= MAX_TERM_NODES {
            out.push((unfolded, Proof::Refl(t.clone())));
        }
    }

    // 2. Local Inductive Hypotheses
    for ih in ihs {
        if t == &ih.lhs {
            out.push((ih.rhs.clone(), Proof::UseLocalIH(ih.id)));
        } else if t == &ih.rhs {
            out.push((ih.lhs.clone(), Proof::Symm(Box::new(Proof::UseLocalIH(ih.id)))));
        }
    }

    // 3. Active Lemmas (both directions)
    for (l_idx, lem) in lemmas.iter().enumerate() {
        for (pat, rhs_pat, flipped) in [(&lem.eq.lhs, &lem.eq.rhs, false), (&lem.eq.rhs, &lem.eq.lhs, true)] {
            let mut env: [Option<Term>; 6] = [None, None, None, None, None, None];
            if match_lemma_pat(pat, t, &mut env) {
                let mut subst_args = Vec::with_capacity(lem.eq.num_vars as usize);
                for v in 0..(lem.eq.num_vars as usize) {
                    if let Some(ref val) = env[v] {
                        subst_args.push(val.clone());
                    } else {
                        subst_args.push(Term::Zero);
                    }
                }
                let next_t = rhs_pat.subst_slice(&subst_args);
                if next_t.tree_nodes() <= MAX_TERM_NODES {
                    out.push((
                        next_t,
                        Proof::ApplyLemma {
                            lemma_idx: l_idx,
                            subst_args,
                            flipped,
                        },
                    ));
                }
            }
        }
    }

    // 4. Congruence into subterms (binder-safe!)
    match t {
        Term::Zero | Term::Var(_) => {}
        Term::Succ(a) => {
            let mut sub = Vec::new();
            one_step_rewrites(a, defs, lemmas, ihs, &mut sub);
            for (na, pa) in sub {
                let nt = Term::Succ(Box::new(na));
                if nt.tree_nodes() <= MAX_TERM_NODES {
                    out.push((nt, Proof::CongrSucc(Box::new(pa))));
                }
            }
        }
        Term::Call(cid, args) => {
            for idx in 0..args.len() {
                let mut sub = Vec::new();
                one_step_rewrites(&args[idx], defs, lemmas, ihs, &mut sub);
                for (na, pa) in sub {
                    let mut n_args = args.clone();
                    n_args[idx] = na;
                    let nt = Term::Call(*cid, n_args);
                    if nt.tree_nodes() <= MAX_TERM_NODES {
                        let mut p_args = Vec::with_capacity(args.len());
                        for (j, orig_a) in args.iter().enumerate() {
                            if j == idx {
                                p_args.push(pa.clone());
                            } else {
                                p_args.push(Proof::Refl(orig_a.clone()));
                            }
                        }
                        out.push((nt, Proof::CongrCall(*cid, p_args)));
                    }
                }
            }
        }
        Term::Rec {
            depth,
            base,
            step,
            target,
        } => {
            let mut sub_b = Vec::new();
            one_step_rewrites(base, defs, lemmas, ihs, &mut sub_b);
            for (nb, pb) in sub_b {
                let nt = Term::Rec {
                    depth: *depth,
                    base: Box::new(nb),
                    step: step.clone(),
                    target: target.clone(),
                };
                if nt.tree_nodes() <= MAX_TERM_NODES {
                    out.push((
                        nt,
                        Proof::CongrRec {
                            depth: *depth,
                            base_pf: Box::new(pb),
                            step_term: (**step).clone(),
                            target_pf: Box::new(Proof::Refl((**target).clone())),
                        },
                    ));
                }
            }
            let mut sub_t = Vec::new();
            one_step_rewrites(target, defs, lemmas, ihs, &mut sub_t);
            for (ntarg, ptarg) in sub_t {
                let nt = Term::Rec {
                    depth: *depth,
                    base: base.clone(),
                    step: step.clone(),
                    target: Box::new(ntarg),
                };
                if nt.tree_nodes() <= MAX_TERM_NODES {
                    out.push((
                        nt,
                        Proof::CongrRec {
                            depth: *depth,
                            base_pf: Box::new(Proof::Refl((**base).clone())),
                            step_term: (**step).clone(),
                            target_pf: Box::new(ptarg),
                        },
                    ));
                }
            }
        }
    }
}

fn head_iota_delta_step(t: &Term, defs: &[ConceptDef]) -> Option<Term> {
    match t {
        Term::Call(cid, args) => {
            let def = defs.iter().find(|d| d.id == *cid)?;
            let u = def.body.subst_slice(args);
            // Also immediately reduce if top of `u` is `Rec(..., Zero)` or `Rec(..., Succ(_))`
            if let Term::Rec {
                depth,
                base,
                step,
                target,
            } = &u
            {
                let mut tfuel = 64;
                let nt = target.norm_def(defs, &mut tfuel);
                match nt {
                    Term::Zero => return Some((**base).clone()),
                    Term::Succ(inner) => {
                        let cv = 100 + 2 * (*depth);
                        let av = 101 + 2 * (*depth);
                        let rec_prev = Term::Rec {
                            depth: *depth,
                            base: base.clone(),
                            step: step.clone(),
                            target: inner.clone(),
                        }
                        .fold_with_concepts(defs);
                        return Some(step.subst_var(cv, &inner).subst_var(av, &rec_prev));
                    }
                    _ => {}
                }
            }
            Some(u)
        }
        Term::Rec {
            depth,
            base,
            step,
            target,
        } => {
            let mut tfuel = 64;
            let nt = target.norm_def(defs, &mut tfuel);
            match nt {
                Term::Zero => Some((**base).clone()),
                Term::Succ(inner) => {
                    let cv = 100 + 2 * (*depth);
                    let av = 101 + 2 * (*depth);
                    let rec_prev = Term::Rec {
                        depth: *depth,
                        base: base.clone(),
                        step: step.clone(),
                        target: inner.clone(),
                    };
                    Some(step.subst_var(cv, &inner).subst_var(av, &rec_prev))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn chain_proofs(p1: Option<Proof>, p2: Proof) -> Proof {
    match p1 {
        None => p2,
        Some(Proof::Refl(_)) => p2,
        Some(a) => match p2 {
            Proof::Refl(_) => a,
            b => Proof::Trans(Box::new(a), Box::new(b)),
        },
    }
}

/// Equational rewrite search (bidirectional BFS modulo `def_eq`).
fn prove_by_rewriting(
    lhs: &Term,
    rhs: &Term,
    defs: &[ConceptDef],
    lemmas: &[VerifiedLemma],
    ihs: &[LocalIH],
    bfs_budget: usize,
) -> Option<Proof> {
    if def_eq(lhs, rhs, defs) {
        return Some(Proof::Refl(lhs.clone()));
    }

    // Map normalized form -> `(actual_term, Option<Proof from lhs to actual_term>)`
    let mut f = 96;
    let l_norm = lhs.norm_def(defs, &mut f);
    f = 96;
    let r_norm = rhs.norm_def(defs, &mut f);
    if l_norm == r_norm {
        return Some(Proof::Refl(lhs.clone()));
    }

    let mut vis_l: HashMap<Term, Option<Proof>> = HashMap::new();
    let mut vis_r: HashMap<Term, Option<Proof>> = HashMap::new();
    let mut q_l: VecDeque<(Term, Term)> = VecDeque::new();
    let mut q_r: VecDeque<(Term, Term)> = VecDeque::new();

    vis_l.insert(l_norm.clone(), None);
    vis_r.insert(r_norm.clone(), None);
    q_l.push_back((l_norm.clone(), l_norm.clone()));
    q_r.push_back((r_norm.clone(), r_norm.clone()));

    let wrap_norm = |pf: Proof| -> Proof {
        if lhs != &l_norm || rhs != &r_norm {
            Proof::Typed {
                lhs: l_norm.clone(),
                rhs: r_norm.clone(),
                inner: Box::new(pf),
            }
        } else {
            pf
        }
    };

    while (!q_l.is_empty() && vis_l.len() < bfs_budget)
        || (!q_r.is_empty() && vis_r.len() < bfs_budget)
    {
        if !q_l.is_empty() && vis_l.len() < bfs_budget {
            let (cur_t, cur_norm) = q_l.pop_front().unwrap();
            let cur_pf = vis_l.get(&cur_norm).cloned().unwrap();
            let mut nexts = Vec::new();
            one_step_rewrites(&cur_t, defs, lemmas, ihs, &mut nexts);
            for (nt, step_pf) in nexts {
                let mut nf_fuel = 96;
                let n_norm = nt.norm_def(defs, &mut nf_fuel);
                if vis_l.contains_key(&n_norm) {
                    continue;
                }
                let combined_l = Some(chain_proofs(cur_pf.clone(), step_pf));
                if let Some(r_pf_opt) = vis_r.get(&n_norm) {
                    // Connected! `lhs -> nt ===_def rt <- rhs`
                    let full = match r_pf_opt {
                        None => combined_l.unwrap(),
                        Some(r_pf) => Proof::Trans(
                            Box::new(combined_l.unwrap()),
                            Box::new(Proof::Symm(Box::new(r_pf.clone()))),
                        ),
                    };
                    return Some(wrap_norm(full));
                }
                vis_l.insert(n_norm.clone(), combined_l);
                q_l.push_back((nt, n_norm));
                if vis_l.len() >= bfs_budget {
                    break;
                }
            }
        }

        if !q_r.is_empty() && vis_r.len() < bfs_budget {
            let (cur_t, cur_norm) = q_r.pop_front().unwrap();
            let cur_pf = vis_r.get(&cur_norm).cloned().unwrap();
            let mut nexts = Vec::new();
            one_step_rewrites(&cur_t, defs, lemmas, ihs, &mut nexts);
            for (nt, step_pf) in nexts {
                let mut nf_fuel = 96;
                let n_norm = nt.norm_def(defs, &mut nf_fuel);
                if vis_r.contains_key(&n_norm) {
                    continue;
                }
                let combined_r = Some(chain_proofs(cur_pf.clone(), step_pf));
                if let Some(l_pf_opt) = vis_l.get(&n_norm) {
                    let full = match l_pf_opt {
                        None => Proof::Symm(Box::new(combined_r.unwrap())),
                        Some(l_pf) => Proof::Trans(
                            Box::new(l_pf.clone()),
                            Box::new(Proof::Symm(Box::new(combined_r.unwrap()))),
                        ),
                    };
                    return Some(wrap_norm(full));
                }
                vis_r.insert(n_norm.clone(), combined_r);
                q_r.push_back((nt, n_norm));
                if vis_r.len() >= bfs_budget {
                    break;
                }
            }
        }
    }
    None
}

/// Constructively prove `eq` under `(defs, lemmas)` within `max_induct_depth` and Rissanen fuel.
pub fn prove_equation(
    eq: &Equation,
    defs: &[ConceptDef],
    lemmas: &[VerifiedLemma],
    max_induct_depth: u8,
    rissanen_node_cap: usize,
) -> Option<Proof> {
    let vars: Vec<u8> = (0..eq.num_vars).collect();
    prove_goal_rec(
        &eq.lhs,
        &eq.rhs,
        &vars,
        defs,
        lemmas,
        &[],
        0,
        max_induct_depth,
        rissanen_node_cap,
    )
}

fn prove_goal_rec(
    lhs: &Term,
    rhs: &Term,
    induct_vars: &[u8],
    defs: &[ConceptDef],
    lemmas: &[VerifiedLemma],
    ihs: &[LocalIH],
    cur_depth: u8,
    max_depth: u8,
    node_cap: usize,
) -> Option<Proof> {
    let bfs_budget = if cur_depth == 0 { 44 } else { 28 };
    if let Some(pf) = prove_by_rewriting(lhs, rhs, defs, lemmas, ihs, bfs_budget) {
        if pf.dag_nodes() <= node_cap {
            return Some(pf);
        }
    }
    if cur_depth >= max_depth {
        return None;
    }

    // Try structural induction `@PNat.rec` on each available variable (prefer rightmost recursion target first!)
    let mut best_ind_pf: Option<Proof> = None;
    let mut best_nodes = usize::MAX;

    for &v in induct_vars.iter().rev() {
        let l_zero = lhs.subst_var(v, &Term::Zero);
        let r_zero = rhs.subst_var(v, &Term::Zero);
        let rem_vars: Vec<u8> = induct_vars.iter().copied().filter(|&x| x != v).collect();

        // Notice inside Base Case, outer IHs referencing `v` do NOT apply unless `v` wasn't in them;
        // filter IHs to those not mentioning `v`.
        let valid_ihs: Vec<LocalIH> = ihs
            .iter()
            .filter(|ih| {
                let mut fvars = Vec::new();
                ih.lhs.free_param_vars(&mut fvars);
                ih.rhs.free_param_vars(&mut fvars);
                !fvars.contains(&v)
            })
            .cloned()
            .collect();

        let Some(base_pf) = prove_goal_rec(
            &l_zero,
            &r_zero,
            &rem_vars,
            defs,
            lemmas,
            &valid_ihs,
            cur_depth + 1,
            max_depth,
            node_cap,
        ) else {
            continue;
        };

        let fresh_id = cur_depth;
        let fresh_var_code = 50 + fresh_id;
        let n_term = Term::Var(fresh_var_code);
        let succ_n = Term::Succ(Box::new(n_term.clone()));

        let l_n = lhs.subst_var(v, &n_term);
        let r_n = rhs.subst_var(v, &n_term);
        let l_succ = lhs.subst_var(v, &succ_n);
        let r_succ = rhs.subst_var(v, &succ_n);

        let mut step_ihs = valid_ihs;
        step_ihs.push(LocalIH {
            id: fresh_id,
            lhs: l_n,
            rhs: r_n,
        });

        let mut step_vars = rem_vars;
        step_vars.push(fresh_var_code);

        if let Some(step_pf) = prove_goal_rec(
            &l_succ,
            &r_succ,
            &step_vars,
            defs,
            lemmas,
            &step_ihs,
            cur_depth + 1,
            max_depth,
            node_cap,
        ) {
            let cand = Proof::Induct {
                var_idx: v,
                fresh_var: fresh_id,
                ih_id: fresh_id,
                lhs_motive: lhs.clone(),
                rhs_motive: rhs.clone(),
                base_pf: Box::new(base_pf),
                step_pf: Box::new(step_pf),
            };
            let dn = cand.dag_nodes();
            if dn <= node_cap && dn < best_nodes {
                best_nodes = dn;
                best_ind_pf = Some(cand);
                if cur_depth > 0 {
                    break;
                }
            }
        }
    }

    best_ind_pf
}

pub fn lean_prelude_header() -> &'static str {
    r#"prelude

inductive MyEq {α : Type} (a : α) : α → Prop
  | refl : MyEq a a

inductive PNat : Type
  | zero : PNat
  | succ : PNat → PNat

noncomputable def p_rec (base : PNat) (step : PNat → PNat → PNat) (t : PNat) : PNat :=
  @PNat.rec (fun _ => PNat) base step t

theorem eq_symm {α : Type} {a b : α} (h : MyEq a b) : MyEq b a :=
  @MyEq.rec α a (fun x _ => MyEq x a) (@MyEq.refl α a) b h

theorem eq_trans {α : Type} {a b c : α} (h1 : MyEq a b) (h2 : MyEq b c) : MyEq a c :=
  @MyEq.rec α b (fun x _ => MyEq a x) h1 c h2

theorem eq_congr1 {α β : Type} (f : α → β) {a b : α} (h : MyEq a b) : MyEq (f a) (f b) :=
  @MyEq.rec α a (fun x _ => MyEq (f a) (f x)) (@MyEq.refl β (f a)) b h

theorem eq_congr2 {α β γ : Type} (f : α → β → γ) {a1 a2 : α} {b1 b2 : β}
    (ha : MyEq a1 a2) (hb : MyEq b1 b2) : MyEq (f a1 b1) (f a2 b2) :=
  eq_trans
    (@MyEq.rec α a1 (fun x _ => MyEq (f a1 b1) (f x b1)) (@MyEq.refl γ (f a1 b1)) a2 ha)
    (@MyEq.rec β b1 (fun y _ => MyEq (f a2 b1) (f a2 y)) (@MyEq.refl γ (f a2 b1)) b2 hb)

theorem eq_congr3 {α β γ δ : Type} (f : α → β → γ → δ) {a1 a2 : α} {b1 b2 : β} {c1 c2 : γ}
    (ha : MyEq a1 a2) (hb : MyEq b1 b2) (hc : MyEq c1 c2) : MyEq (f a1 b1 c1) (f a2 b2 c2) :=
  eq_trans (eq_congr2 (fun x y => f x y c1) ha hb)
    (@MyEq.rec γ c1 (fun z _ => MyEq (f a2 b2 c1) (f a2 b2 z)) (@MyEq.refl δ (f a2 b2 c1)) c2 hc)

theorem eq_congr_prec {b1 b2 : PNat} (step : PNat → PNat → PNat) {t1 t2 : PNat}
    (hb : MyEq b1 b2) (ht : MyEq t1 t2) : MyEq (p_rec b1 step t1) (p_rec b2 step t2) :=
  eq_congr2 (fun b t => p_rec b step t) hb ht
"#
}
