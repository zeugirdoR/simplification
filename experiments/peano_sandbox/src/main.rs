//! Principia Ex Ignorantia — Cautious, Strictly Bounded Parallel-Universe Sandbox (`peano_sandbox`)
//!
//! Evolves 36 isolated Mathematical Parallel Universes starting strictly from the bare Lean 4
//! `prelude` Peano signature `{Zero, Succ, PNat.rec, MyEq}` (zero `Init`, zero tactics, zero
//! hardcoded arithmetic), governed by:
//! 1. Exact Rissanen C++ Kernel `Expr` DAG Energy `E(T; Phi_k)` (zero arbitrary unproved penalties),
//! 2. `TOI` Ignorance Droplet acceptance `w_r(E) = [1 - beta_r * nu * (E - E_anchor)]_+^(1/nu)`,
//! 3. Herb Robbins & Sutton Monro (1951) Stochastic Approximation tuning replica bit-horizons
//!    toward optimal equi-acceptance `A* = 0.30` during warmup before freezing Detailed Balance,
//! 4. 3-Loop Halting & Saturation Protocol (Rissanen Fuel, Conjecture 11.3 `dE = 0` Fixed Point,
//!    and Marginal Epistemic Yield `rho_k <= 1` / Signal-C Bottleneck detection).

mod kernel;

use kernel::{
    lean_prelude_header, prove_equation, rissanen_dag_bits, rissanen_int_bits, ConceptDef,
    Equation, Proof, Term, VerifiedLemma,
};
use std::collections::{HashMap, HashSet};
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::Path;
use std::sync::RwLock;
use std::time::Instant;

const GLOBAL_WALL_CAP_SECS: f64 = 60.0;
const MAX_ACTIVE_CONCEPTS: usize = 4;
const MAX_ACTIVE_LEMMAS: usize = 7;

#[derive(Clone, Debug)]
struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Self {
            state: if seed == 0 { 0x9E37_79B9_7F4A_7C15 } else { seed },
        }
    }
    #[inline]
    fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.state = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    #[inline]
    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
    #[inline]
    fn gen_range(&mut self, n: usize) -> usize {
        if n <= 1 {
            0
        } else {
            (self.next_u64() as usize) % n
        }
    }
}

// ============================================================================
// Step 1: Unbiased Vacuum Phenomenon Miner (t = 0: ONLY Zero, Succ, PNat.rec)
// ============================================================================

#[allow(dead_code)]
#[derive(Clone, Debug)]
struct Phenomenon {
    eq: Equation,
    vac_proof: Proof,
    vac_stmt_dag: usize,
    vac_proof_dag: usize,
    tension_tau: f64,
    epoch_born: usize,
}

fn eval_grid_64(t: &Term, defs: &[ConceptDef]) -> Option<[u64; 64]> {
    let mut out = [0u64; 64];
    let mut idx = 0;
    for x0 in 0..4u64 {
        for x1 in 0..4u64 {
            for x2 in 0..4u64 {
                let mut fuel = 600;
                let v = t.eval(&[x0, x1, x2], defs, &mut fuel)?;
                out[idx] = v;
                idx += 1;
            }
        }
    }
    Some(out)
}

/// Unbiased grammar enumeration of small well-typed `prelude` Peano terms over `{Zero, Succ, Var, Rec}`.
fn enumerate_raw_vacuum_terms() -> Vec<Term> {
    let z = Term::Zero;
    let v0 = Term::Var(0);
    let v1 = Term::Var(1);
    let v2 = Term::Var(2);
    let s = |t: Term| Term::Succ(Box::new(t));

    // Inner step variables at depth 0: n_0 = Var(100), acc_0 = Var(101)
    let n0 = Term::Var(100);
    let acc0 = Term::Var(101);

    // Small unbiased recursive step bodies `S(n_0, acc_0, x0, x1)` where accumulator `acc_0`
    // genuinely participates in recursion (plus `n_0` on `Zero` base for predecessor `pred`)
    let mut step_bodies_d0: Vec<Term> = vec![
        s(acc0.clone()),
        s(s(acc0.clone())),
    ];

    // Depth-1 nested `Rec` step bodies (`acc_0 + x0`, `acc_0 + x1`, `acc_0 + x2`, `acc_0 + succ(n_0)`, `2 * acc_0`)
    let acc1 = Term::Var(103);
    for inner_target in [v0.clone(), v1.clone(), v2.clone(), s(n0.clone()), acc0.clone()] {
        step_bodies_d0.push(Term::Rec {
            depth: 1,
            base: Box::new(acc0.clone()),
            step: Box::new(s(acc1.clone())),
            target: Box::new(inner_target),
        });
    }

    let bases = vec![
        z.clone(),
        s(z.clone()),
        v0.clone(),
        v1.clone(),
        v2.clone(),
        s(v0.clone()),
    ];
    let basic_targets = vec![
        v0.clone(),
        v1.clone(),
        v2.clone(),
        s(v0.clone()),
        s(v1.clone()),
    ];

    let mut terms: Vec<Term> = vec![
        z.clone(),
        s(z.clone()),
        v0.clone(),
        v1.clone(),
        v2.clone(),
        s(v0.clone()),
        s(v1.clone()),
    ];

    // Level-1 `Rec` terms
    let mut level1_recs: Vec<Term> = Vec::new();
    for b in &bases {
        for st in &step_bodies_d0 {
            for tg in &basic_targets {
                let r = Term::Rec {
                    depth: 0,
                    base: Box::new(b.clone()),
                    step: Box::new(st.clone()),
                    target: Box::new(tg.clone()),
                };
                if r.dag_nodes() <= 14 {
                    level1_recs.push(r);
                }
            }
        }
    }
    terms.extend(level1_recs.iter().cloned());

    // Selected compound compositions of `Succ` and `Rec` up to DAG size <= 17
    // (e.g. `Succ(Rec(...))`, `Rec(Rec(...), step, v2)`, `Rec(v0, step, Rec(...))`)
    for r in &level1_recs {
        if r.dag_nodes() <= 9 {
            terms.push(s(r.clone()));
        }
    }
    for r in &level1_recs {
        if r.dag_nodes() <= 8 {
            for st in &step_bodies_d0 {
                if st.dag_nodes() <= 6 {
                    // `Rec(r, st, v2)` and `Rec(v0, st, r)`
                    for (b, tg) in [
                        (r.clone(), v2.clone()),
                        (r.clone(), v1.clone()),
                        (v0.clone(), r.clone()),
                        (v2.clone(), r.clone()),
                    ] {
                        let comp = Term::Rec {
                            depth: 0,
                            base: Box::new(b),
                            step: Box::new(st.clone()),
                            target: Box::new(tg),
                        };
                        if comp.dag_nodes() <= 17 {
                            terms.push(comp);
                        }
                    }
                }
            }
        }
    }

    // Unbiased compound compositions (associativity, distributivity, bitshift laws, FMA laws)
    let small_recs: Vec<Term> = level1_recs
        .iter()
        .filter(|t| t.dag_nodes() <= 9)
        .take(40)
        .cloned()
        .collect();
    for r1 in &small_recs {
        for r2 in &small_recs {
            let sum_like = Term::Rec {
                depth: 0,
                base: Box::new(r1.clone()),
                step: Box::new(s(acc0.clone())),
                target: Box::new(r2.clone()),
            };
            if sum_like.dag_nodes() <= 19 {
                terms.push(sum_like);
            }
        }
    }
    // Also compose `r` into `base` or `target` of any depth-0/depth-1 `step_bodies_d0` up to DAG <= 19
    for r in &small_recs {
        for st in &step_bodies_d0 {
            for b in &[z.clone(), v0.clone(), v2.clone()] {
                let c1 = Term::Rec {
                    depth: 0,
                    base: Box::new(b.clone()),
                    step: Box::new(st.clone()),
                    target: Box::new(r.clone()),
                };
                if c1.dag_nodes() <= 19 {
                    terms.push(c1);
                }
            }
            for tg in &[v1.clone(), v2.clone(), s(v1.clone())] {
                let c2 = Term::Rec {
                    depth: 0,
                    base: Box::new(r.clone()),
                    step: Box::new(st.clone()),
                    target: Box::new(tg.clone()),
                };
                if c2.dag_nodes() <= 19 {
                    terms.push(c2);
                }
            }
        }
    }

    terms
}

/// Inline all `ApplyLemma` references in a proof so we obtain the true standalone Vacuum Proof `pi_{m,vac}`!
fn inline_lemma_proofs(pf: &Proof, boot_lemmas: &[VerifiedLemma]) -> Proof {
    match pf {
        Proof::Refl(t) => Proof::Refl(t.clone()),
        Proof::Symm(a) => Proof::Symm(Box::new(inline_lemma_proofs(a, boot_lemmas))),
        Proof::Trans(a, b) => Proof::Trans(
            Box::new(inline_lemma_proofs(a, boot_lemmas)),
            Box::new(inline_lemma_proofs(b, boot_lemmas)),
        ),
        Proof::CongrSucc(a) => Proof::CongrSucc(Box::new(inline_lemma_proofs(a, boot_lemmas))),
        Proof::CongrCall(c, ps) => Proof::CongrCall(
            *c,
            ps.iter().map(|x| inline_lemma_proofs(x, boot_lemmas)).collect(),
        ),
        Proof::CongrRec {
            depth,
            base_pf,
            step_term,
            target_pf,
        } => Proof::CongrRec {
            depth: *depth,
            base_pf: Box::new(inline_lemma_proofs(base_pf, boot_lemmas)),
            step_term: step_term.clone(),
            target_pf: Box::new(inline_lemma_proofs(target_pf, boot_lemmas)),
        },
        Proof::UseLocalIH(id) => Proof::UseLocalIH(*id),
        Proof::Induct {
            var_idx,
            fresh_var,
            ih_id,
            lhs_motive,
            rhs_motive,
            base_pf,
            step_pf,
        } => Proof::Induct {
            var_idx: *var_idx,
            fresh_var: *fresh_var,
            ih_id: *ih_id,
            lhs_motive: lhs_motive.clone(),
            rhs_motive: rhs_motive.clone(),
            base_pf: Box::new(inline_lemma_proofs(base_pf, boot_lemmas)),
            step_pf: Box::new(inline_lemma_proofs(step_pf, boot_lemmas)),
        },
        Proof::ApplyLemma {
            lemma_idx,
            subst_args,
            flipped,
        } => {
            let inlined = subst_proof_vars(&boot_lemmas[*lemma_idx].proof, subst_args, 0);
            if *flipped {
                Proof::Symm(Box::new(inlined))
            } else {
                inlined
            }
        }
        Proof::Typed { lhs, rhs, inner } => Proof::Typed {
            lhs: lhs.clone(),
            rhs: rhs.clone(),
            inner: Box::new(inline_lemma_proofs(inner, boot_lemmas)),
        },
    }
}

fn subst_proof_vars(pf: &Proof, args: &[Term], ind_shift: u8) -> Proof {
    let shift_ind = |t: &Term| -> Term {
        // Rename induction vars 50..55 by +ind_shift so nested inlined inductions never collide
        fn s_iv(t: &Term, off: u8) -> Term {
            match t {
                Term::Zero => Term::Zero,
                Term::Var(v) if *v >= 50 && *v < 90 => Term::Var(*v + off),
                Term::Var(v) => Term::Var(*v),
                Term::Succ(a) => Term::Succ(Box::new(s_iv(a, off))),
                Term::Rec {
                    depth,
                    base,
                    step,
                    target,
                } => Term::Rec {
                    depth: *depth,
                    base: Box::new(s_iv(base, off)),
                    step: Box::new(s_iv(step, off)),
                    target: Box::new(s_iv(target, off)),
                },
                Term::Call(c, xs) => Term::Call(*c, xs.iter().map(|x| s_iv(x, off)).collect()),
            }
        }
        s_iv(t, ind_shift).subst_slice(args)
    };

    match pf {
        Proof::Refl(t) => Proof::Refl(shift_ind(t)),
        Proof::Symm(a) => Proof::Symm(Box::new(subst_proof_vars(a, args, ind_shift))),
        Proof::Trans(a, b) => Proof::Trans(
            Box::new(subst_proof_vars(a, args, ind_shift)),
            Box::new(subst_proof_vars(b, args, ind_shift)),
        ),
        Proof::CongrSucc(a) => Proof::CongrSucc(Box::new(subst_proof_vars(a, args, ind_shift))),
        Proof::CongrCall(c, ps) => Proof::CongrCall(
            *c,
            ps.iter()
                .map(|p| subst_proof_vars(p, args, ind_shift))
                .collect(),
        ),
        Proof::CongrRec {
            depth,
            base_pf,
            step_term,
            target_pf,
        } => Proof::CongrRec {
            depth: *depth,
            base_pf: Box::new(subst_proof_vars(base_pf, args, ind_shift)),
            step_term: shift_ind(step_term),
            target_pf: Box::new(subst_proof_vars(target_pf, args, ind_shift)),
        },
        Proof::UseLocalIH(id) => Proof::UseLocalIH(*id + ind_shift),
        Proof::ApplyLemma {
            lemma_idx,
            subst_args,
            flipped,
        } => Proof::ApplyLemma {
            lemma_idx: *lemma_idx,
            subst_args: subst_args.iter().map(shift_ind).collect(),
            flipped: *flipped,
        },
        Proof::Typed { lhs, rhs, inner } => Proof::Typed {
            lhs: shift_ind(lhs),
            rhs: shift_ind(rhs),
            inner: Box::new(subst_proof_vars(inner, args, ind_shift)),
        },
        Proof::Induct {
            var_idx,
            fresh_var,
            ih_id,
            lhs_motive,
            rhs_motive,
            base_pf,
            step_pf,
        } => {
            // Note: If `args[*var_idx]` is a composite term rather than a variable, `@PNat.rec` works on ANY term `t : PNat`!
            // Here `Induct` targets `x_{var_idx}`; to keep `Induct` on a variable or general target cleanly, we only inline
            // when `args[*var_idx]` is `Term::Var(target_v)`.
            let target_v = if (*var_idx as usize) < args.len() {
                if let Term::Var(tv) = args[*var_idx as usize] {
                    tv
                } else {
                    *var_idx
                }
            } else {
                *var_idx + ind_shift
            };
            let new_fv = *fresh_var + ind_shift + 2;
            let new_ih = *ih_id + ind_shift + 2;
            // Build motives with non-inducted vars substituted, keeping `target_v` intact!
            let mut partial_args = args.to_vec();
            if (*var_idx as usize) < partial_args.len() {
                partial_args[*var_idx as usize] = Term::Var(target_v);
            }
            let shift_partial = |t: &Term| -> Term {
                fn s_iv(t: &Term, off: u8, old_fv: u8, new_fv: u8) -> Term {
                    match t {
                        Term::Zero => Term::Zero,
                        Term::Var(v) if *v == 50 + old_fv => Term::Var(50 + new_fv),
                        Term::Var(v) if *v >= 50 && *v < 90 => Term::Var(*v + off),
                        Term::Var(v) => Term::Var(*v),
                        Term::Succ(a) => Term::Succ(Box::new(s_iv(a, off, old_fv, new_fv))),
                        Term::Rec {
                            depth,
                            base,
                            step,
                            target,
                        } => Term::Rec {
                            depth: *depth,
                            base: Box::new(s_iv(base, off, old_fv, new_fv)),
                            step: Box::new(s_iv(step, off, old_fv, new_fv)),
                            target: Box::new(s_iv(target, off, old_fv, new_fv)),
                        },
                        Term::Call(c, xs) => Term::Call(
                            *c,
                            xs.iter().map(|x| s_iv(x, off, old_fv, new_fv)).collect(),
                        ),
                    }
                }
                s_iv(t, ind_shift + 2, *fresh_var, new_fv).subst_slice(&partial_args)
            };
            Proof::Induct {
                var_idx: target_v,
                fresh_var: new_fv,
                ih_id: new_ih,
                lhs_motive: shift_partial(lhs_motive),
                rhs_motive: shift_partial(rhs_motive),
                base_pf: Box::new(subst_proof_vars_remap(
                    base_pf,
                    &partial_args,
                    *fresh_var,
                    new_fv,
                    *ih_id,
                    new_ih,
                    ind_shift + 2,
                )),
                step_pf: Box::new(subst_proof_vars_remap(
                    step_pf,
                    &partial_args,
                    *fresh_var,
                    new_fv,
                    *ih_id,
                    new_ih,
                    ind_shift + 2,
                )),
            }
        }
    }
}

fn subst_proof_vars_remap(
    pf: &Proof,
    args: &[Term],
    old_fv: u8,
    new_fv: u8,
    old_ih: u8,
    new_ih: u8,
    ind_shift: u8,
) -> Proof {
    let remap_t = |t: &Term| -> Term {
        fn rt(t: &Term, old_fv: u8, new_fv: u8, off: u8) -> Term {
            match t {
                Term::Zero => Term::Zero,
                Term::Var(v) if *v == 50 + old_fv => Term::Var(50 + new_fv),
                Term::Var(v) if *v >= 50 && *v < 90 => Term::Var(*v + off),
                Term::Var(v) => Term::Var(*v),
                Term::Succ(a) => Term::Succ(Box::new(rt(a, old_fv, new_fv, off))),
                Term::Rec {
                    depth,
                    base,
                    step,
                    target,
                } => Term::Rec {
                    depth: *depth,
                    base: Box::new(rt(base, old_fv, new_fv, off)),
                    step: Box::new(rt(step, old_fv, new_fv, off)),
                    target: Box::new(rt(target, old_fv, new_fv, off)),
                },
                Term::Call(c, xs) => {
                    Term::Call(*c, xs.iter().map(|x| rt(x, old_fv, new_fv, off)).collect())
                }
            }
        }
        rt(t, old_fv, new_fv, ind_shift).subst_slice(args)
    };
    match pf {
        Proof::Refl(t) => Proof::Refl(remap_t(t)),
        Proof::Symm(a) => Proof::Symm(Box::new(subst_proof_vars_remap(
            a, args, old_fv, new_fv, old_ih, new_ih, ind_shift,
        ))),
        Proof::Trans(a, b) => Proof::Trans(
            Box::new(subst_proof_vars_remap(
                a, args, old_fv, new_fv, old_ih, new_ih, ind_shift,
            )),
            Box::new(subst_proof_vars_remap(
                b, args, old_fv, new_fv, old_ih, new_ih, ind_shift,
            )),
        ),
        Proof::CongrSucc(a) => Proof::CongrSucc(Box::new(subst_proof_vars_remap(
            a, args, old_fv, new_fv, old_ih, new_ih, ind_shift,
        ))),
        Proof::CongrCall(c, ps) => Proof::CongrCall(
            *c,
            ps.iter()
                .map(|p| {
                    subst_proof_vars_remap(p, args, old_fv, new_fv, old_ih, new_ih, ind_shift)
                })
                .collect(),
        ),
        Proof::CongrRec {
            depth,
            base_pf,
            step_term,
            target_pf,
        } => Proof::CongrRec {
            depth: *depth,
            base_pf: Box::new(subst_proof_vars_remap(
                base_pf, args, old_fv, new_fv, old_ih, new_ih, ind_shift,
            )),
            step_term: remap_t(step_term),
            target_pf: Box::new(subst_proof_vars_remap(
                target_pf, args, old_fv, new_fv, old_ih, new_ih, ind_shift,
            )),
        },
        Proof::UseLocalIH(id) => {
            if *id == old_ih {
                Proof::UseLocalIH(new_ih)
            } else {
                Proof::UseLocalIH(*id + ind_shift)
            }
        }
        Proof::ApplyLemma {
            lemma_idx,
            subst_args,
            flipped,
        } => Proof::ApplyLemma {
            lemma_idx: *lemma_idx,
            subst_args: subst_args.iter().map(remap_t).collect(),
            flipped: *flipped,
        },
        Proof::Typed { lhs, rhs, inner } => Proof::Typed {
            lhs: remap_t(lhs),
            rhs: remap_t(rhs),
            inner: Box::new(subst_proof_vars_remap(
                inner, args, old_fv, new_fv, old_ih, new_ih, ind_shift,
            )),
        },
        Proof::Induct { .. } => subst_proof_vars(pf, args, ind_shift),
    }
}

fn is_trivial_grid(sig: &[u64; 64]) -> bool {
    // Reject constant functions `f(x0,x1,x2) == c` or bare projections `x_i`, `x_i + 1`
    if sig.iter().all(|&v| v == sig[0]) {
        return true;
    }
    for v_idx in 0..3usize {
        let mut eq_var = true;
        let mut eq_succ = true;
        let mut k = 0;
        for x0 in 0..4u64 {
            for x1 in 0..4u64 {
                for x2 in 0..4u64 {
                    let vals = [x0, x1, x2];
                    if sig[k] != vals[v_idx] {
                        eq_var = false;
                    }
                    if sig[k] != vals[v_idx] + 1 {
                        eq_succ = false;
                    }
                    k += 1;
                }
            }
        }
        if eq_var || eq_succ {
            return true;
        }
    }
    false
}

fn has_reducible_proper_subterm(
    t: &Term,
    min_dag_by_sig: &HashMap<[u64; 64], usize>,
    is_root: bool,
) -> bool {
    if !is_root && !has_unbound_step_vars(t) {
        if let Some(sig) = eval_grid_64(t, &[]) {
            if let Some(&min_d) = min_dag_by_sig.get(&sig) {
                // Prune proper subterms that collapse to atomic `0, 1, x_i, succ(x_i)` (`min_d <= 2`),
                // eliminating `f(0 + x) = f(x)` wrapper spam while preserving compound algebra!
                if min_d <= 2 && min_d < t.dag_nodes() {
                    return true;
                }
            }
        }
    }
    match t {
        Term::Zero | Term::Var(_) => false,
        Term::Succ(a) => has_reducible_proper_subterm(a, min_dag_by_sig, false),
        Term::Rec {
            base, target, ..
        } => {
            has_reducible_proper_subterm(base, min_dag_by_sig, false)
                || has_reducible_proper_subterm(target, min_dag_by_sig, false)
        }
        Term::Call(_, xs) => xs
            .iter()
            .any(|x| has_reducible_proper_subterm(x, min_dag_by_sig, false)),
    }
}

fn mine_vacuum_phenomena() -> (Vec<Phenomenon>, Vec<Equation>) {
    let raw_terms = enumerate_raw_vacuum_terms();
    let mut min_dag_by_sig: HashMap<[u64; 64], usize> = HashMap::new();
    let mut raw_with_sig: Vec<([u64; 64], Term)> = Vec::new();
    for t in raw_terms {
        if has_noop_rec(&t) {
            continue;
        }
        if let Some(sig) = eval_grid_64(&t, &[]) {
            let d = t.dag_nodes();
            let entry = min_dag_by_sig.entry(sig).or_insert(d);
            if d < *entry {
                *entry = d;
            }
            raw_with_sig.push((sig, t));
        }
    }

    // Observational Subterm-Irreducibility Pruning (domain-agnostic!):
    // Keep only terms whose proper closed subterms are already minimal for their semantic table,
    // eliminating trivial `f(0 + x) = f(x)` congruence wrappers!
    let mut buckets: HashMap<[u64; 64], Vec<Term>> = HashMap::new();
    for (sig, t) in raw_with_sig {
        if !has_reducible_proper_subterm(&t, &min_dag_by_sig, true) {
            buckets.entry(sig).or_default().push(t);
        }
    }

    let mut cand_eqs: Vec<Equation> = Vec::new();
    let mut boot_seed_eqs: Vec<Equation> = Vec::new();
    let mut seen_eqs: HashSet<Equation> = HashSet::new();

    for (sig, mut terms) in buckets {
        let trivial = is_trivial_grid(&sig);
        terms.sort_by_key(|t| (t.dag_nodes(), t.tree_nodes()));
        terms.dedup();
        let cap_i = terms.len().min(if trivial { 1 } else { 3 });
        let cap_j = terms.len().min(if trivial { 4 } else { 14 });
        for i in 0..cap_i {
            for j in (i + 1)..cap_j {
                let eq = Equation {
                    num_vars: 0,
                    lhs: terms[i].clone(),
                    rhs: terms[j].clone(),
                }
                .canonicalize();
                if eq.lhs == eq.rhs || eq.dag_nodes() > 22 || has_noop_rec(&eq.lhs) || has_noop_rec(&eq.rhs) {
                    continue;
                }
                let rev = Equation {
                    num_vars: eq.num_vars,
                    lhs: eq.rhs.clone(),
                    rhs: eq.lhs.clone(),
                }
                .canonicalize();
                if seen_eqs.contains(&eq) || seen_eqs.contains(&rev) {
                    continue;
                }
                seen_eqs.insert(eq.clone());
                if trivial {
                    // Base identities like `x0 = 0 + x0` live in `sig = x0`: keep as bootstrap lemmas & 4 Epoch-1 anchors!
                    if eq.dag_nodes() <= 9 {
                        boot_seed_eqs.push(eq);
                    }
                } else {
                    cand_eqs.push(eq);
                }
            }
        }
    }

    boot_seed_eqs.sort_by_key(|e| (e.dag_nodes(), e.lhs.tree_nodes() + e.rhs.tree_nodes()));
    cand_eqs.sort_by_key(|e| (e.dag_nodes(), e.lhs.tree_nodes() + e.rhs.tree_nodes()));

    let mut boot_lemmas: Vec<VerifiedLemma> = Vec::new();
    let mut phenomena: Vec<Phenomenon> = Vec::new();

    // First verify small base identities (`0 + x = x`, `1 * x = x`, etc.) for `boot_lemmas` (+ up to 5 Epoch-1 anchors)
    for eq in boot_seed_eqs {
        // Filter degenerate no-op loops (`step = acc_0` or `step = Zero`) cleanly via semantic non-dependence on target var
        if let Some(direct_pf) = prove_equation(&eq, &[], &[], 2, 160) {
            if !matches!(direct_pf, Proof::Refl(_)) {
                let stmt_dag = eq.dag_nodes();
                let pf_dag = direct_pf.dag_nodes();
                if boot_lemmas.len() < 18 && pf_dag <= 36 && proof_induct_depth(&direct_pf) <= 1 {
                    boot_lemmas.push(VerifiedLemma {
                        eq: eq.clone(),
                        proof: direct_pf.clone(),
                    });
                }
                if phenomena.len() < 5 && pf_dag >= 4 {
                    phenomena.push(Phenomenon {
                        eq,
                        vac_proof: direct_pf,
                        vac_stmt_dag: stmt_dag,
                        vac_proof_dag: pf_dag,
                        tension_tau: (pf_dag as f64) - 0.85 * (stmt_dag as f64),
                        epoch_born: 1,
                    });
                }
            }
        }
    }

    let mut ep_counts = [0usize, phenomena.len(), 0usize, 0usize];
    let ep_caps = [0usize, 12usize, 14usize, 14usize];

    for eq in cand_eqs {
        if ep_counts[1] >= ep_caps[1] && ep_counts[2] >= ep_caps[2] && ep_counts[3] >= ep_caps[3] {
            break;
        }
        let stmt_dag = eq.dag_nodes();
        let epoch_born = if stmt_dag <= 10 {
            1
        } else if stmt_dag <= 14 {
            2
        } else {
            3
        };
        if ep_counts[epoch_born] >= ep_caps[epoch_born] {
            continue;
        }

        let vac_pf_opt = if let Some(direct_pf) = prove_equation(&eq, &[], &[], 2, 180) {
            Some(direct_pf)
        } else if let Some(assisted_pf) = prove_equation(&eq, &[], &boot_lemmas, 1, 140) {
            if can_safely_inline(&assisted_pf) {
                Some(inline_lemma_proofs(&assisted_pf, &boot_lemmas))
            } else {
                None
            }
        } else {
            None
        };

        if let Some(vac_pf) = vac_pf_opt {
            if !matches!(vac_pf, Proof::Refl(_)) {
                let pf_dag = vac_pf.dag_nodes();
                let tau = (pf_dag as f64) - 0.85 * (stmt_dag as f64);
                if boot_lemmas.len() < 24 && pf_dag <= 40 && proof_induct_depth(&vac_pf) <= 1 {
                    boot_lemmas.push(VerifiedLemma {
                        eq: eq.clone(),
                        proof: vac_pf.clone(),
                    });
                }
                ep_counts[epoch_born] += 1;
                phenomena.push(Phenomenon {
                    eq,
                    vac_proof: vac_pf,
                    vac_stmt_dag: stmt_dag,
                    vac_proof_dag: pf_dag,
                    tension_tau: tau,
                    epoch_born,
                });
            }
        }
    }

    let lemma_pool: Vec<Equation> = boot_lemmas
        .into_iter()
        .map(|l| l.eq)
        .take(16)
        .collect();
    (phenomena, lemma_pool)
}

/// Filter syntactic no-op loops `p_rec b (fun n acc => acc) t` or `p_rec b (fun n acc => 0) t`
/// whose step body ignores BOTH `n` and `acc` or returns unmodified `acc`.
fn has_noop_rec(t: &Term) -> bool {
    match t {
        Term::Zero | Term::Var(_) => false,
        Term::Succ(a) => has_noop_rec(a),
        Term::Rec {
            depth,
            base,
            step,
            target,
        } => {
            let av = 101 + 2 * (*depth);
            if matches!(**step, Term::Zero) || (**step == Term::Var(av)) {
                return true;
            }
            has_noop_rec(base) || has_noop_rec(step) || has_noop_rec(target)
        }
        Term::Call(_, xs) => xs.iter().any(has_noop_rec),
    }
}

fn can_safely_inline(pf: &Proof) -> bool {
    match pf {
        Proof::Refl(_) | Proof::UseLocalIH(_) => true,
        Proof::Symm(a) | Proof::CongrSucc(a) => can_safely_inline(a),
        Proof::Trans(a, b) => can_safely_inline(a) && can_safely_inline(b),
        Proof::CongrCall(_, ps) => ps.iter().all(can_safely_inline),
        Proof::CongrRec {
            base_pf, target_pf, ..
        } => can_safely_inline(base_pf) && can_safely_inline(target_pf),
        Proof::ApplyLemma { subst_args, .. } => {
            // Require pure, pairwise-distinct variables (either parameter `x_i < 50` or outer induction `v_k in 50..89`)!
            let mut seen = HashSet::new();
            for a in subst_args {
                if let Term::Var(v) = a {
                    if *v >= 90 || !seen.insert(*v) {
                        return false;
                    }
                } else {
                    return false;
                }
            }
            true
        }
        Proof::Typed { inner, .. } => can_safely_inline(inner),
        Proof::Induct {
            base_pf, step_pf, ..
        } => can_safely_inline(base_pf) && can_safely_inline(step_pf),
    }
}

fn proof_induct_depth(pf: &Proof) -> usize {
    match pf {
        Proof::Refl(_) | Proof::UseLocalIH(_) | Proof::ApplyLemma { .. } => 0,
        Proof::Symm(a) | Proof::CongrSucc(a) => proof_induct_depth(a),
        Proof::Typed { inner, .. } => proof_induct_depth(inner),
        Proof::Trans(a, b) => proof_induct_depth(a).max(proof_induct_depth(b)),
        Proof::CongrCall(_, ps) => ps.iter().map(proof_induct_depth).max().unwrap_or(0),
        Proof::CongrRec {
            base_pf, target_pf, ..
        } => proof_induct_depth(base_pf).max(proof_induct_depth(target_pf)),
        Proof::Induct {
            base_pf, step_pf, ..
        } => 1 + proof_induct_depth(base_pf).max(proof_induct_depth(step_pf)),
    }
}

// ============================================================================
// Step 2: 100% Blind Candidate Concept & Lemma Proposal Pool
// ============================================================================

#[derive(Clone, Debug)]
struct CandidateConcept {
    arity: u8,
    raw_body: Term,
    grid_sig: [u64; 64],
}

fn extract_blind_candidate_concepts(phenomena: &[Phenomenon]) -> Vec<CandidateConcept> {
    let mut raw_subterms: Vec<Term> = Vec::new();
    fn collect_recs(t: &Term, out: &mut Vec<Term>) {
        if let Term::Rec {
            base, step, target, ..
        } = t
        {
            out.push(t.clone());
            collect_recs(base, out);
            collect_recs(step, out);
            collect_recs(target, out);
        } else if let Term::Succ(a) = t {
            collect_recs(a, out);
        }
    }
    for p in phenomena {
        collect_recs(&p.eq.lhs, &mut raw_subterms);
        collect_recs(&p.eq.rhs, &mut raw_subterms);
    }

    let mut cands_by_sig: HashMap<[u64; 64], CandidateConcept> = HashMap::new();

    for sub in raw_subterms {
        // Ignore subterms that still capture an outer Rec step variable >= 100
        let mut fvars = Vec::new();
        sub.free_param_vars(&mut fvars);
        if has_unbound_step_vars(&sub) || fvars.is_empty() || fvars.len() > 3 {
            continue;
        }
        // Canonicalize parameter vars to `0..arity`
        let body = canonicalize_concept_vars(&sub, &fvars);
        let arity = fvars.len() as u8;
        try_register_concept(arity, body.clone(), &mut cands_by_sig);

        // Blind Anti-Unification Generalization:
        // If `body` is `Rec { depth: 0, base: Zero, step, target }` with arity <= 2,
        // abstracting `Zero` to a fresh parameter `Var(arity)` blindly proposes accumulator / FMA forms!
        if arity <= 2 {
            if let Term::Rec {
                depth: 0,
                base,
                step,
                target,
            } = &body
            {
                if matches!(**base, Term::Zero) {
                    let gen_body = Term::Rec {
                        depth: 0,
                        base: Box::new(Term::Var(arity)),
                        step: step.clone(),
                        target: target.clone(),
                    };
                    try_register_concept(arity + 1, gen_body, &mut cands_by_sig);
                }
            }
        }
    }

    let mut out: Vec<CandidateConcept> = cands_by_sig.into_values().collect();
    out.sort_by_key(|c| (c.raw_body.dag_nodes(), c.arity));
    if out.len() > 20 {
        out.truncate(20);
    }
    out
}

fn has_unbound_step_vars(t: &Term) -> bool {
    fn chk(t: &Term, bound: &[u8]) -> bool {
        match t {
            Term::Zero => false,
            Term::Var(v) if *v >= 100 => !bound.contains(v),
            Term::Var(v) => *v >= 50,
            Term::Succ(a) => chk(a, bound),
            Term::Rec {
                depth,
                base,
                step,
                target,
            } => {
                let mut nb = bound.to_vec();
                nb.push(100 + 2 * (*depth));
                nb.push(101 + 2 * (*depth));
                chk(base, bound) || chk(target, bound) || chk(step, &nb)
            }
            Term::Call(_, args) => args.iter().any(|a| chk(a, bound)),
        }
    }
    chk(t, &[])
}

fn canonicalize_concept_vars(t: &Term, fvars: &[u8]) -> Term {
    let mut map = HashMap::new();
    for (i, &v) in fvars.iter().enumerate() {
        map.insert(v, i as u8);
    }
    fn rw(t: &Term, map: &HashMap<u8, u8>, depth_base: i16) -> Term {
        match t {
            Term::Zero => Term::Zero,
            Term::Var(v) if *v < 50 => Term::Var(*map.get(v).unwrap_or(v)),
            Term::Var(v) if *v >= 100 => {
                let shifted = ((*v as i16) - 2 * depth_base).max(100) as u8;
                Term::Var(shifted)
            }
            Term::Var(v) => Term::Var(*v),
            Term::Succ(a) => Term::Succ(Box::new(rw(a, map, depth_base))),
            Term::Rec {
                depth,
                base,
                step,
                target,
            } => {
                let new_d = ((*depth as i16) - depth_base).max(0) as u8;
                Term::Rec {
                    depth: new_d,
                    base: Box::new(rw(base, map, depth_base)),
                    step: Box::new(rw(step, map, depth_base)),
                    target: Box::new(rw(target, map, depth_base)),
                }
            }
            Term::Call(c, xs) => {
                Term::Call(*c, xs.iter().map(|x| rw(x, map, depth_base)).collect())
            }
        }
    }
    let min_d = match t {
        Term::Rec { depth, .. } => *depth as i16,
        _ => 0,
    };
    rw(t, &map, min_d)
}

fn try_register_concept(
    arity: u8,
    body: Term,
    cands_by_sig: &mut HashMap<[u64; 64], CandidateConcept>,
) {
    let Some(sig) = eval_grid_64(&body, &[]) else {
        return;
    };
    // Filter degenerate constant or pure single-variable projection `f(x0,x1,x2) == x_i` or `succ(x_i)`
    let is_const = sig.iter().all(|&v| v == sig[0]);
    if is_const {
        return;
    }
    for v_idx in 0..(arity as usize) {
        let mut is_proj = true;
        let mut is_succ_proj = true;
        let mut k = 0;
        for x0 in 0..4u64 {
            for x1 in 0..4u64 {
                for x2 in 0..4u64 {
                    let vals = [x0, x1, x2];
                    if sig[k] != vals[v_idx] {
                        is_proj = false;
                    }
                    if sig[k] != vals[v_idx] + 1 {
                        is_succ_proj = false;
                    }
                    k += 1;
                }
            }
        }
        if is_proj || is_succ_proj {
            return;
        }
    }
    // Check that all declared parameters `0..arity` actually affect output on `{0..3}^3`!
    for v_idx in 0..(arity as usize) {
        let mut matters = false;
        for x0 in 0..4usize {
            for x1 in 0..4usize {
                for x2 in 0..4usize {
                    let base_idx = x0 * 16 + x1 * 4 + x2;
                    let alt_idx = match v_idx {
                        0 => ((x0 + 1) % 4) * 16 + x1 * 4 + x2,
                        1 => x0 * 16 + ((x1 + 1) % 4) * 4 + x2,
                        _ => x0 * 16 + x1 * 4 + ((x2 + 1) % 4),
                    };
                    if sig[base_idx] != sig[alt_idx] {
                        matters = true;
                        break;
                    }
                }
            }
        }
        if !matters {
            return;
        }
    }

    let replace = match cands_by_sig.get(&sig) {
        None => true,
        Some(prev) => body.dag_nodes() < prev.raw_body.dag_nodes(),
    };
    if replace {
        cands_by_sig.insert(
            sig,
            CandidateConcept {
                arity,
                raw_body: body,
                grid_sig: sig,
            },
        );
    }
}

// ============================================================================
// Step 3: Exact Rissanen Energy E(T; Phi_k) & Universe Cosmology
// ============================================================================

#[derive(Clone, Copy, Debug)]
enum PriorKind {
    FlatRissanen,
    BinaryBias,
}

impl PriorKind {
    fn name(&self) -> &'static str {
        match self {
            PriorKind::FlatRissanen => "FlatRissanen",
            PriorKind::BinaryBias => "BinaryBias",
        }
    }
    fn arity_penalty(&self, arity: u8) -> f64 {
        match self {
            PriorKind::FlatRissanen => 0.0,
            PriorKind::BinaryBias => {
                if arity > 2 {
                    8.0 * ((arity - 2) as f64).powi(2)
                } else {
                    0.0
                }
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Cosmology {
    universe_id: usize,
    nu: f64,          // 0.0 = Gibbs, 0.50 = Canonical TOI Droplet, 0.90 = Cliff Droplet
    lambda_data: f64, // 0.45 = Ockham, 1.00 = Pure Rissanen, 2.20 = Bourbaki
    prior: PriorKind,
    seed: u64,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct TheoryGenome {
    concept_mask: u32, // bitset over `cand_concepts` (max 4 active)
    lemma_mask: u32,   // bitset over `cand_lemmas` (max 7 active)
}

#[derive(Clone, Debug)]
struct EvaluatedTheory {
    defs: Vec<ConceptDef>,
    lemmas: Vec<VerifiedLemma>,
    frontier_eqs: Vec<Equation>,
    frontier_proofs: Vec<Proof>,
    vocab_bits: f64,
    lemma_bits: f64,
    data_bits: f64,
    total_energy: f64,
    compressed_count: usize,
}

#[derive(Clone, Debug)]
struct RawEvaluatedTheory {
    defs: Vec<ConceptDef>,
    lemmas: Vec<VerifiedLemma>,
    frontier_eqs: Vec<Equation>,
    frontier_proofs: Vec<Proof>,
    base_vocab_bits: f64,
    lemma_bits: f64,
    data_bits: f64,
    compressed_count: usize,
}

static SHARED_RAW_CACHE: std::sync::OnceLock<
    RwLock<HashMap<(usize, TheoryGenome), RawEvaluatedTheory>>,
> = std::sync::OnceLock::new();

fn evaluate_genome(
    genome: &TheoryGenome,
    cand_concepts: &[CandidateConcept],
    cand_lemmas: &[Equation],
    frontier: &[Phenomenon],
    cosmo: &Cosmology,
) -> EvaluatedTheory {
    let lock = SHARED_RAW_CACHE.get_or_init(|| RwLock::new(HashMap::new()));
    let key = (frontier.len(), genome.clone());
    if let Some(raw) = lock.read().unwrap().get(&key).cloned() {
        let arity_pen: f64 = raw
            .defs
            .iter()
            .map(|d| cosmo.prior.arity_penalty(d.arity))
            .sum();
        let vocab_bits = raw.base_vocab_bits + arity_pen;
        let total_energy = vocab_bits + raw.lemma_bits + cosmo.lambda_data * raw.data_bits;
        return EvaluatedTheory {
            defs: raw.defs,
            lemmas: raw.lemmas,
            frontier_eqs: raw.frontier_eqs,
            frontier_proofs: raw.frontier_proofs,
            vocab_bits,
            lemma_bits: raw.lemma_bits,
            data_bits: raw.data_bits,
            total_energy,
            compressed_count: raw.compressed_count,
        };
    }

    // Base kernel alphabet: `{Zero, Succ, p_rec, MyEq, bound_vars}` = 7 symbols
    let base_sigma = 7usize;

    // 1. Build active concepts `D` (allowing later concepts in `D` to fold through earlier concepts in `D`!)
    let mut defs: Vec<ConceptDef> = Vec::new();
    let mut base_vocab_bits = 0.0;
    let mut arity_pen = 0.0;
    for (c_idx, cc) in cand_concepts.iter().enumerate() {
        if (genome.concept_mask & (1 << c_idx)) != 0 && defs.len() < MAX_ACTIVE_CONCEPTS {
            let folded_body = cc.raw_body.fold_with_concepts(&defs);
            let sigma_i = base_sigma + defs.len() + (cc.arity as usize);
            base_vocab_bits += rissanen_int_bits((cc.arity as usize) + 1)
                + rissanen_dag_bits(folded_body.dag_nodes(), sigma_i);
            arity_pen += cosmo.prior.arity_penalty(cc.arity);
            defs.push(ConceptDef {
                id: c_idx,
                arity: cc.arity,
                body: folded_body,
            });
        }
    }
    let vocab_bits = base_vocab_bits + arity_pen;

    let sigma_d = base_sigma + defs.len();

    // 2. Build active verified lemmas `L` (each must constructively prove itself from `(defs, earlier_lemmas)`!)
    let mut lemmas: Vec<VerifiedLemma> = Vec::new();
    let mut lemma_bits = 0.0;
    for (l_idx, raw_lem_eq) in cand_lemmas.iter().enumerate() {
        if (genome.lemma_mask & (1 << l_idx)) != 0 && lemmas.len() < MAX_ACTIVE_LEMMAS {
            let folded_eq = raw_lem_eq.fold_with_concepts(&defs);
            let rissanen_cap = (4 * folded_eq.dag_nodes() + 16).min(120);
            if let Some(pf) = prove_equation(&folded_eq, &defs, &lemmas, 1, rissanen_cap) {
                let sigma_dl = sigma_d + lemmas.len() + (folded_eq.num_vars as usize);
                let l_cost = rissanen_dag_bits(folded_eq.dag_nodes(), sigma_d + (folded_eq.num_vars as usize))
                    + rissanen_dag_bits(pf.dag_nodes(), sigma_dl);
                lemma_bits += l_cost;
                lemmas.push(VerifiedLemma {
                    eq: folded_eq,
                    proof: pf,
                });
            }
        }
    }

    // 3. Compress Frontier `Phi_k` (Exact Fallback to Vacuum Proof `pi_{m,vac}` -> ZERO arbitrary penalty!)
    let mut frontier_eqs = Vec::with_capacity(frontier.len());
    let mut frontier_proofs = Vec::with_capacity(frontier.len());
    let mut data_bits = 0.0;
    let mut compressed_count = 0usize;

    let sigma_full = sigma_d + lemmas.len();
    for ph in frontier {
        let vac_stmt_cost =
            rissanen_dag_bits(ph.vac_stmt_dag, base_sigma + (ph.eq.num_vars as usize));
        let vac_pf_cost =
            rissanen_dag_bits(ph.vac_proof_dag, base_sigma + (ph.eq.num_vars as usize));

        let folded_eq = ph.eq.fold_with_concepts(&defs);
        let folded_stmt_cost =
            rissanen_dag_bits(folded_eq.dag_nodes(), sigma_d + (folded_eq.num_vars as usize));

        let rissanen_cap = (ph.vac_proof_dag + 8).min(160);
        if let Some(comp_pf) = prove_equation(&folded_eq, &defs, &lemmas, 1, rissanen_cap) {
            let comp_pf_cost =
                rissanen_dag_bits(comp_pf.dag_nodes(), sigma_full + (folded_eq.num_vars as usize));
            if folded_stmt_cost + comp_pf_cost < vac_stmt_cost + vac_pf_cost - 1e-6 {
                compressed_count += 1;
            }
            if folded_stmt_cost + comp_pf_cost <= vac_stmt_cost + vac_pf_cost {
                data_bits += folded_stmt_cost + comp_pf_cost;
                frontier_eqs.push(folded_eq);
                frontier_proofs.push(comp_pf);
                continue;
            }
        }
        // Exact Vacuum Fallback: transmit raw statement + raw vacuum proof verbatim!
        data_bits += vac_stmt_cost + vac_pf_cost;
        frontier_eqs.push(ph.eq.clone());
        frontier_proofs.push(ph.vac_proof.clone());
    }

    let raw_entry = RawEvaluatedTheory {
        defs: defs.clone(),
        lemmas: lemmas.clone(),
        frontier_eqs: frontier_eqs.clone(),
        frontier_proofs: frontier_proofs.clone(),
        base_vocab_bits,
        lemma_bits,
        data_bits,
        compressed_count,
    };
    lock.write().unwrap().insert(key, raw_entry);

    let total_energy = vocab_bits + lemma_bits + cosmo.lambda_data * data_bits;
    EvaluatedTheory {
        defs,
        lemmas,
        frontier_eqs,
        frontier_proofs,
        vocab_bits,
        lemma_bits,
        data_bits,
        total_energy,
        compressed_count,
    }
}

// ============================================================================
// Step 4: Herb Robbins (1951) Stochastic Approximation + TOI Droplet PT Engine
// ============================================================================

#[allow(dead_code)]
#[derive(Clone, Debug)]
struct EpochTelemetry {
    universe_id: usize,
    epoch: usize,
    nu: f64,
    lambda_data: f64,
    prior: String,
    frontier_size: usize,
    horizon_b_nodes: usize,
    vac_energy_bits: f64,
    best_energy_bits: f64,
    vocab_bits: f64,
    lemma_bits: f64,
    data_bits: f64,
    marginal_yield_rho: f64,
    max_residual_tension: f64,
    specific_heat_cv: f64,
    droplet_active_fraction: f64,
    pre_robbins_swap_rate: f64,
    post_robbins_swap_rate: f64,
    adapted_horizons_bits: Vec<f64>,
    level2_fixed_point_de: f64,
    stopping_signal: String,
    active_concept_ids: Vec<usize>,
    active_lemma_count: usize,
}

fn droplet_log_weight(energy: f64, anchor: f64, horizon_bits: f64, nu: f64) -> f64 {
    let exc = (energy - anchor).max(0.0);
    if nu <= 1e-6 {
        // Gibbs limit `nu -> 0`: `beta = 1 / H`
        let beta = 1.0 / horizon_bits.max(1e-6);
        -beta * exc
    } else {
        // Exact TOI Droplet (`arXiv:2603.13613`): `beta * nu = 1 / H_r`!
        // `w_r(E) = [1 - exc / H_r]_+^(1 / nu)`
        let inside = 1.0 - exc / horizon_bits.max(1e-6);
        if inside <= 0.0 {
            f64::NEG_INFINITY
        } else {
            inside.ln() / nu
        }
    }
}

fn propose_neighbor(
    g: &TheoryGenome,
    n_concepts: usize,
    n_lemmas: usize,
    rng: &mut Rng,
) -> TheoryGenome {
    let mut next = g.clone();
    let roll = rng.gen_range(10);
    if roll < 4 && n_concepts > 0 {
        // Flip or swap a concept bit
        let bit = 1u32 << rng.gen_range(n_concepts);
        if (next.concept_mask & bit) != 0 {
            next.concept_mask ^= bit;
        } else if next.concept_mask.count_ones() as usize >= MAX_ACTIVE_CONCEPTS {
            // Swap out an existing concept
            let active: Vec<usize> = (0..n_concepts)
                .filter(|&i| (next.concept_mask & (1 << i)) != 0)
                .collect();
            let drop_i = active[rng.gen_range(active.len())];
            next.concept_mask ^= 1 << drop_i;
            next.concept_mask |= bit;
        } else {
            next.concept_mask |= bit;
        }
    } else if roll < 8 && n_lemmas > 0 {
        // Flip or swap a lemma bit
        let bit = 1u32 << rng.gen_range(n_lemmas);
        if (next.lemma_mask & bit) != 0 {
            next.lemma_mask ^= bit;
        } else if next.lemma_mask.count_ones() as usize >= MAX_ACTIVE_LEMMAS {
            let active: Vec<usize> = (0..n_lemmas)
                .filter(|&i| (next.lemma_mask & (1 << i)) != 0)
                .collect();
            let drop_i = active[rng.gen_range(active.len())];
            next.lemma_mask ^= 1 << drop_i;
            next.lemma_mask |= bit;
        } else {
            next.lemma_mask |= bit;
        }
    } else if n_concepts > 0 && n_lemmas > 0 {
        // Symbiotic joint move: toggle 1 concept + 1 lemma simultaneously!
        let cbit = 1u32 << rng.gen_range(n_concepts);
        let lbit = 1u32 << rng.gen_range(n_lemmas);
        if (next.concept_mask & cbit) != 0 || (next.concept_mask.count_ones() as usize) < MAX_ACTIVE_CONCEPTS {
            next.concept_mask ^= cbit;
        }
        if (next.lemma_mask & lbit) != 0 || (next.lemma_mask.count_ones() as usize) < MAX_ACTIVE_LEMMAS {
            next.lemma_mask ^= lbit;
        }
    }
    next
}

fn run_single_universe(
    cosmo: Cosmology,
    all_phenomena: &[Phenomenon],
    cand_concepts: &[CandidateConcept],
    cand_lemmas: &[Equation],
    global_start: Instant,
) -> (Vec<EpochTelemetry>, EvaluatedTheory) {
    let mut rng = Rng::new(cosmo.seed);
    let mut cache: HashMap<TheoryGenome, EvaluatedTheory> = HashMap::new();
    let mut telemetries = Vec::new();

    let mut prev_best_genome = TheoryGenome {
        concept_mask: 0,
        lemma_mask: 0,
    };
    let mut prev_theory_bits = 0.0f64;
    let mut low_yield_streak = 0usize;

    let mut final_eval = evaluate_genome(
        &prev_best_genome,
        cand_concepts,
        cand_lemmas,
        all_phenomena,
        &cosmo,
    );

    let epoch_horizons = [(1usize, 9usize), (2usize, 13usize), (3usize, 17usize)];

    for &(epoch, b_nodes) in &epoch_horizons {
        if global_start.elapsed().as_secs_f64() > GLOBAL_WALL_CAP_SECS {
            break;
        }
        cache.clear();
        let frontier: Vec<Phenomenon> = all_phenomena
            .iter()
            .filter(|p| p.epoch_born <= epoch)
            .cloned()
            .collect();

        let vac_genome = TheoryGenome {
            concept_mask: 0,
            lemma_mask: 0,
        };
        let vac_eval = evaluate_genome(&vac_genome, cand_concepts, cand_lemmas, &frontier, &cosmo);
        let vac_e = vac_eval.total_energy;
        cache.insert(vac_genome.clone(), vac_eval);

        // Landscape probe (`sim.sage` `auto()` spirit): 16 random moves to gauge 95% uphill step size
        let mut probe_deltas = Vec::with_capacity(16);
        for _ in 0..16 {
            let pg = propose_neighbor(
                &prev_best_genome,
                cand_concepts.len(),
                cand_lemmas.len(),
                &mut rng,
            );
            let ev = cache
                .entry(pg)
                .or_insert_with_key(|k| {
                    evaluate_genome(k, cand_concepts, cand_lemmas, &frontier, &cosmo)
                })
                .total_energy;
            probe_deltas.push((ev - vac_e).abs().max(4.0));
        }
        probe_deltas.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let de_95 = probe_deltas[(probe_deltas.len() * 9 / 10).min(probe_deltas.len() - 1)];

        // TOI Bit-Horizon Endpoints: `H_0 = 2.5 bits`, `H_{R-1} = max(2 * B_bits, 2 * dE_95)`
        let n_rep = 6usize;
        let b_bits = rissanen_dag_bits(b_nodes, 9);
        let h_min = 2.5f64;
        let h_max = (2.2 * b_bits).max(2.0 * de_95).clamp(24.0, 260.0);

        // Initial geometric log-ratios `theta_r = ln(H_{r+1} / H_r)` (scale-free across bit magnitudes!)
        let mut horizons = vec![0.0f64; n_rep];
        for r in 0..n_rep {
            let frac = (r as f64) / ((n_rep - 1) as f64);
            horizons[r] = h_min * (h_max / h_min).powf(frac);
        }
        let mut log_ratios: Vec<f64> = (0..(n_rep - 1))
            .map(|r| (horizons[r + 1] / horizons[r]).max(1.05).ln())
            .collect();
        let mut pair_attempts = vec![0usize; n_rep - 1];

        // Seed replicas (`r = 0` starts from `prev_best_genome`)
        let mut reps: Vec<TheoryGenome> = (0..n_rep)
            .map(|r| {
                if r == 0 {
                    prev_best_genome.clone()
                } else {
                    propose_neighbor(
                        &prev_best_genome,
                        cand_concepts.len(),
                        cand_lemmas.len(),
                        &mut rng,
                    )
                }
            })
            .collect();

        let mut rep_energies = vec![0.0f64; n_rep];
        let mut best_genome = prev_best_genome.clone();
        let mut best_eval = cache
            .entry(best_genome.clone())
            .or_insert_with_key(|k| {
                evaluate_genome(k, cand_concepts, cand_lemmas, &frontier, &cosmo)
            })
            .clone();

        for r in 0..n_rep {
            let ev = cache
                .entry(reps[r].clone())
                .or_insert_with_key(|k| {
                    evaluate_genome(k, cand_concepts, cand_lemmas, &frontier, &cosmo)
                })
                .clone();
            rep_energies[r] = ev.total_energy;
            if ev.total_energy + 1e-9 < best_eval.total_energy {
                best_eval = ev;
                best_genome = reps[r].clone();
            }
        }

        // Droplet floor anchor tracks `best_eval` during the 24-sweep Robbins-Monro warmup,
        // then freezes at `sweep == warmup_sweeps` for exact stationary Detailed Balance!
        let mut static_anchor = best_eval.total_energy;

        let warmup_sweeps = 12usize;
        let stationary_sweeps = 24usize;
        let total_sweeps = warmup_sweeps + stationary_sweeps;

        let mut pre_swap_att = 0usize;
        let mut pre_swap_acc = 0usize;
        let mut post_swap_att = 0usize;
        let mut post_swap_acc = 0usize;

        let mut droplet_alive_samples = 0usize;
        let mut droplet_total_samples = 0usize;
        let mut energy_hist_per_rep: Vec<Vec<f64>> = vec![Vec::new(); n_rep];

        for sweep in 0..total_sweeps {
            if global_start.elapsed().as_secs_f64() > GLOBAL_WALL_CAP_SECS {
                break;
            }
            for r in 0..n_rep {
                let cand = propose_neighbor(
                    &reps[r],
                    cand_concepts.len(),
                    cand_lemmas.len(),
                    &mut rng,
                );
                let cand_ev = cache
                    .entry(cand.clone())
                    .or_insert_with_key(|k| {
                        evaluate_genome(k, cand_concepts, cand_lemmas, &frontier, &cosmo)
                    })
                    .clone();
                let cand_e = cand_ev.total_energy;
                let cur_e = rep_energies[r];

                let lw_cand = droplet_log_weight(cand_e, static_anchor, horizons[r], cosmo.nu);
                droplet_total_samples += 1;
                if lw_cand.is_finite() {
                    droplet_alive_samples += 1;
                }

                let accept = if cand_e <= cur_e {
                    true
                } else if lw_cand.is_infinite() && lw_cand.is_sign_negative() {
                    false
                } else {
                    let lw_cur = droplet_log_weight(cur_e, static_anchor, horizons[r], cosmo.nu);
                    if lw_cur.is_infinite() && lw_cur.is_sign_negative() {
                        true
                    } else {
                        let diff = lw_cand - lw_cur;
                        diff >= 0.0 || rng.next_f64().ln() < diff
                    }
                };

                if accept {
                    reps[r] = cand;
                    rep_energies[r] = cand_e;
                    if cand_e + 1e-9 < best_eval.total_energy {
                        best_eval = cand_ev;
                        best_genome = reps[r].clone();
                        if sweep < warmup_sweeps {
                            static_anchor = best_eval.total_energy;
                        }
                    }
                }
                if sweep >= warmup_sweeps {
                    energy_hist_per_rep[r].push(rep_energies[r]);
                }
            }

            // Coupled Parallel Tempering Swaps + Herb Robbins (1951) Stochastic Approximation!
            let parity = sweep % 2;
            let mut r = parity;
            while r + 1 < n_rep {
                let lw_stay = droplet_log_weight(rep_energies[r], static_anchor, horizons[r], cosmo.nu)
                    + droplet_log_weight(rep_energies[r + 1], static_anchor, horizons[r + 1], cosmo.nu);
                let lw_swap = droplet_log_weight(rep_energies[r + 1], static_anchor, horizons[r], cosmo.nu)
                    + droplet_log_weight(rep_energies[r], static_anchor, horizons[r + 1], cosmo.nu);

                let acc = if lw_swap.is_infinite() && lw_swap.is_sign_negative() {
                    false
                } else if lw_stay.is_infinite() && lw_stay.is_sign_negative() {
                    true
                } else {
                    let d = lw_swap - lw_stay;
                    d >= 0.0 || rng.next_f64().ln() < d
                };

                if sweep < warmup_sweeps {
                    pre_swap_att += 1;
                    if acc {
                        pre_swap_acc += 1;
                    }
                    pair_attempts[r] += 1;
                    // Herb Robbins & Sutton Monro (1951) on dimensionless log-ratio `theta_r = ln(H_{r+1}/H_r)`:
                    // Target equi-acceptance `alpha* = 0.30`; step `a_n = 1.1 / (n + 2)` (`sum a_n = inf, sum a_n^2 < inf`).
                    let a_step = 1.1 / ((pair_attempts[r] as f64) + 2.0);
                    let indicator = if acc { 1.0 } else { 0.0 };
                    log_ratios[r] = (log_ratios[r] + a_step * (indicator - 0.30)).clamp(0.06, 1.85);
                } else {
                    post_swap_att += 1;
                    if acc {
                        post_swap_acc += 1;
                    }
                }

                if acc {
                    reps.swap(r, r + 1);
                    rep_energies.swap(r, r + 1);
                }
                r += 2;
            }

            if sweep < warmup_sweeps {
                let mut cur_h = h_min;
                horizons[0] = cur_h;
                for j in 0..(n_rep - 1) {
                    cur_h *= log_ratios[j].exp();
                    horizons[j + 1] = cur_h;
                }
            }
        }

        // Loop 2 Fixed-Point Verification (`TOI` Conjecture 11.3: `MetaSim(T^*) == T^*`):
        // Check all 1-bit neighbors of `best_genome` to verify local/epoch optimality `dE == 0`!
        let mut fixed_point_de = 0.0f64;
        for c_i in 0..cand_concepts.len() {
            let mut g2 = best_genome.clone();
            g2.concept_mask ^= 1 << c_i;
            if (g2.concept_mask.count_ones() as usize) <= MAX_ACTIVE_CONCEPTS {
                let ev2 = cache
                    .entry(g2.clone())
                    .or_insert_with_key(|k| {
                        evaluate_genome(k, cand_concepts, cand_lemmas, &frontier, &cosmo)
                    })
                    .clone();
                if ev2.total_energy + 1e-9 < best_eval.total_energy {
                    fixed_point_de = ev2.total_energy - best_eval.total_energy;
                    best_eval = ev2;
                    best_genome = g2;
                }
            }
        }

        // Compute Specific Heat `C_V = max_r Var(E_r) / H_r^2`
        let mut max_cv = 0.0f64;
        for r in 0..n_rep {
            let h_vec = &energy_hist_per_rep[r];
            if h_vec.len() > 2 {
                let mean = h_vec.iter().sum::<f64>() / (h_vec.len() as f64);
                let var = h_vec.iter().map(|x| (x - mean).powi(2)).sum::<f64>() / (h_vec.len() as f64);
                let cv = var / (horizons[r].powi(2));
                if cv > max_cv {
                    max_cv = cv;
                }
            }
        }

        // Compute Marginal Epistemic Yield `rho_k` and Residual Gödel Tension
        let cur_theory_bits = best_eval.vocab_bits + best_eval.lemma_bits;
        let prev_eval_on_cur = evaluate_genome(
            &prev_best_genome,
            cand_concepts,
            cand_lemmas,
            &frontier,
            &cosmo,
        );
        let data_saved =
            cosmo.lambda_data * (prev_eval_on_cur.data_bits - best_eval.data_bits).max(0.0);
        let theory_added = (cur_theory_bits - prev_theory_bits).max(0.0);
        let rho_k = if theory_added > 1e-6 {
            data_saved / theory_added
        } else if cur_theory_bits > 0.0 && best_eval.total_energy < vac_e {
            (cosmo.lambda_data * (vac_eval_data_bits(&frontier) - best_eval.data_bits).max(0.0))
                / cur_theory_bits
        } else {
            0.0
        };

        let mut max_res_tau = -999.0f64;
        for (eq_f, pf_f) in best_eval
            .frontier_eqs
            .iter()
            .zip(best_eval.frontier_proofs.iter())
        {
            let res_tau = (pf_f.dag_nodes() as f64) - 1.2 * (eq_f.dag_nodes() as f64);
            if res_tau > max_res_tau {
                max_res_tau = res_tau;
            }
        }

        if rho_k <= 1.0 && theory_added <= 1e-6 && epoch > 1 {
            low_yield_streak += 1;
        } else {
            low_yield_streak = 0;
        }

        let stopping_signal = if low_yield_streak >= 2 {
            "SIGNAL_A_CHAITIN_YIELD_WALL".to_string()
        } else if max_res_tau <= 0.5 {
            "SIGNAL_B_DEDUCTIVE_SATURATION".to_string()
        } else if max_res_tau > 12.0 && cur_theory_bits == prev_theory_bits && epoch == 3 {
            "SIGNAL_C_TYPE_LIFT_BOTTLENECK".to_string()
        } else {
            "CONTINUE_CLIMBING".to_string()
        };

        let active_cids: Vec<usize> = best_eval.defs.iter().map(|d| d.id).collect();
        telemetries.push(EpochTelemetry {
            universe_id: cosmo.universe_id,
            epoch,
            nu: cosmo.nu,
            lambda_data: cosmo.lambda_data,
            prior: cosmo.prior.name().to_string(),
            frontier_size: frontier.len(),
            horizon_b_nodes: b_nodes,
            vac_energy_bits: vac_e,
            best_energy_bits: best_eval.total_energy,
            vocab_bits: best_eval.vocab_bits,
            lemma_bits: best_eval.lemma_bits,
            data_bits: best_eval.data_bits,
            marginal_yield_rho: rho_k,
            max_residual_tension: max_res_tau,
            specific_heat_cv: max_cv,
            droplet_active_fraction: (droplet_alive_samples as f64)
                / (droplet_total_samples.max(1) as f64),
            pre_robbins_swap_rate: (pre_swap_acc as f64) / (pre_swap_att.max(1) as f64),
            post_robbins_swap_rate: (post_swap_acc as f64) / (post_swap_att.max(1) as f64),
            adapted_horizons_bits: horizons,
            level2_fixed_point_de: fixed_point_de,
            stopping_signal: stopping_signal.clone(),
            active_concept_ids: active_cids,
            active_lemma_count: best_eval.lemmas.len(),
        });

        prev_best_genome = best_genome;
        prev_theory_bits = cur_theory_bits;
        final_eval = best_eval;

        if stopping_signal == "SIGNAL_A_CHAITIN_YIELD_WALL" {
            break;
        }
    }

    (telemetries, final_eval)
}

fn vac_eval_data_bits(frontier: &[Phenomenon]) -> f64 {
    let base_sigma = 7usize;
    frontier
        .iter()
        .map(|ph| {
            rissanen_dag_bits(ph.vac_stmt_dag, base_sigma + (ph.eq.num_vars as usize))
                + rissanen_dag_bits(ph.vac_proof_dag, base_sigma + (ph.eq.num_vars as usize))
        })
        .sum()
}

// ============================================================================
// Step 5: Emit Standalone `prelude` Lean 4.36.0 Verification + Telemetry + JSON
// ============================================================================

fn emit_lean_multiverse_file(
    out_path: &Path,
    universes: &[(Cosmology, Vec<EpochTelemetry>, EvaluatedTheory)],
) -> std::io::Result<usize> {
    let mut f = BufWriter::new(File::create(out_path)?);
    writeln!(f, "{}", lean_prelude_header())?;

    let mut total_kernel_decls = 0usize;

    for (cosmo, _tel, ev) in universes {
        let up = format!("u{}", cosmo.universe_id);
        writeln!(
            f,
            "\n-- ============================================================================"
        )?;
        writeln!(
            f,
            "-- Universe {up}: nu = {:.2}, lambda_data = {:.2}, prior = {}",
            cosmo.nu,
            cosmo.lambda_data,
            cosmo.prior.name()
        )?;
        writeln!(
            f,
            "-- ============================================================================"
        )?;

        // 1. Emit invented `noncomputable def` concepts
        for def in &ev.defs {
            let params: Vec<String> = (0..def.arity).map(|i| format!("(x{i} : PNat)")).collect();
            writeln!(
                f,
                "noncomputable def {up}_c{} {} : PNat :=\n  {}",
                def.id,
                params.join(" "),
                def.body.to_lean(&up)
            )?;
            total_kernel_decls += 1;
        }

        // 2. Emit invented reusable `theorem` lemmas
        let mut lemma_names: Vec<String> = Vec::with_capacity(ev.lemmas.len());
        for (j, lem) in ev.lemmas.iter().enumerate() {
            let lname = format!("{up}_lem{j}");
            let binders: Vec<String> = (0..lem.eq.num_vars).map(|i| format!("x{i}")).collect();
            let lam_prefix = if binders.is_empty() {
                String::new()
            } else {
                format!("fun {} => ", binders.join(" "))
            };
            let expected_eq = format!(
                "MyEq {} {}",
                lem.eq.lhs.to_lean(&up),
                lem.eq.rhs.to_lean(&up)
            );
            writeln!(
                f,
                "theorem {lname} : {} :=\n  {lam_prefix}({} : {expected_eq})",
                lem.eq.to_lean_type(&up),
                lem.proof.to_lean(&up, &lemma_names)
            )?;
            lemma_names.push(lname);
            total_kernel_decls += 1;
        }

        // 3. Emit frontier theorems compressed under this universe's theory!
        for (m, (eq, pf)) in ev
            .frontier_eqs
            .iter()
            .zip(ev.frontier_proofs.iter())
            .enumerate()
        {
            let tname = format!("{up}_thm{m}");
            let binders: Vec<String> = (0..eq.num_vars).map(|i| format!("x{i}")).collect();
            let lam_prefix = if binders.is_empty() {
                String::new()
            } else {
                format!("fun {} => ", binders.join(" "))
            };
            let expected_eq = format!("MyEq {} {}", eq.lhs.to_lean(&up), eq.rhs.to_lean(&up));
            writeln!(
                f,
                "theorem {tname} : {} :=\n  {lam_prefix}({} : {expected_eq})",
                eq.to_lean_type(&up),
                pf.to_lean(&up, &lemma_names)
            )?;
            total_kernel_decls += 1;
        }
    }

    // Print axioms of the last theorem of Universe 0 & Universe 15 to certify zero axioms!
    if let Some((c0, _, ev0)) = universes.first() {
        if !ev0.frontier_eqs.is_empty() {
            writeln!(
                f,
                "\n#print axioms u{}_thm{}",
                c0.universe_id,
                ev0.frontier_eqs.len() - 1
            )?;
        }
    }
    f.flush()?;
    Ok(total_kernel_decls)
}

fn escape_json(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

fn main() {
    let start = Instant::now();
    println!("=== Principia Ex Ignorantia: Bounded Peano Multiverse Sandbox ===");

    // 1. Mine endogenous phenomena in the pure vacuum `{Zero, Succ, PNat.rec, MyEq}`
    let (phenomena, cand_lemmas) = mine_vacuum_phenomena();
    println!(
        "[1/4] Mined {} non-trivial vacuum phenomena across 3 horizons ({:.2}s)",
        phenomena.len(),
        start.elapsed().as_secs_f64()
    );

    // 2. Extract blind candidate concepts (subterm + zero-slot anti-unification) & candidate lemmas
    let cand_concepts = extract_blind_candidate_concepts(&phenomena);
    println!(
        "[2/4] Extracted {} blind candidate concepts and {} candidate lemma schemas",
        cand_concepts.len(),
        cand_lemmas.len()
    );

    // 3. Build 36 Mathematical Parallel Universes:
    //    3 `nu` (0.00 Gibbs, 0.50 Canonical Droplet, 0.90 Cliff Droplet)
    //  x 3 `lambda_data` (0.45 Ockham, 1.00 Pure Rissanen, 2.20 Bourbaki)
    //  x 2 `pi_0` (FlatRissanen, BinaryBias)
    //  x 2 stochastic seeds = 36 Universes!
    let mut cosmologies = Vec::with_capacity(36);
    let mut uid = 0usize;
    for &nu in &[0.00f64, 0.50f64, 0.90f64] {
        for &lambda_data in &[0.45f64, 1.00f64, 2.20f64] {
            for &prior in &[PriorKind::FlatRissanen, PriorKind::BinaryBias] {
                for rep_seed in 0..2u64 {
                    let seed = 0x8008_2026_0000u64
                        ^ ((uid as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))
                        ^ (rep_seed * 0x517C_C1B7_2722_0A95);
                    cosmologies.push(Cosmology {
                        universe_id: uid,
                        nu,
                        lambda_data,
                        prior,
                        seed,
                    });
                    uid += 1;
                }
            }
        }
    }

    // Run all 36 isolated parallel universes concurrently across CPU threads!
    let mut results_vec: Vec<(Cosmology, Vec<EpochTelemetry>, EvaluatedTheory)> =
        Vec::with_capacity(cosmologies.len());

    std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(cosmologies.len());
        for cosmo in cosmologies {
            let ph_ref = &phenomena;
            let cc_ref = &cand_concepts;
            let cl_ref = &cand_lemmas;
            handles.push(s.spawn(move || {
                let (tel, ev) = run_single_universe(cosmo, ph_ref, cc_ref, cl_ref, start);
                (cosmo, tel, ev)
            }));
        }
        for h in handles {
            results_vec.push(h.join().expect("Universe thread panicked"));
        }
    });

    println!(
        "[3/4] Evolved all {} Mathematical Parallel Universes in {:.3}s",
        results_vec.len(),
        start.elapsed().as_secs_f64()
    );

    // 4. Write Flight Recorder `telemetry.jsonl`, `checkpoints/multiverse_vacuum.lean`, and `results.json`
    let root = Path::new("/home/crod569/antigravity/simplification/experiments/peano_sandbox");
    let ckpt_dir = root.join("checkpoints");
    fs::create_dir_all(&ckpt_dir).expect("mkdir checkpoints");

    let tel_path = root.join("telemetry.jsonl");
    {
        let mut tf = BufWriter::new(File::create(&tel_path).expect("telemetry.jsonl"));
        for (_, tels, _) in &results_vec {
            for t in tels {
                let h_strs: Vec<String> = t
                    .adapted_horizons_bits
                    .iter()
                    .map(|x| format!("{x:.2}"))
                    .collect();
                let c_strs: Vec<String> =
                    t.active_concept_ids.iter().map(|i| i.to_string()).collect();
                writeln!(
                    tf,
                    "{{\"universe_id\":{},\"epoch\":{},\"nu\":{:.2},\"lambda_data\":{:.2},\"prior\":\"{}\",\"frontier_size\":{},\"vac_energy_bits\":{:.2},\"best_energy_bits\":{:.2},\"vocab_bits\":{:.2},\"lemma_bits\":{:.2},\"data_bits\":{:.2},\"marginal_yield_rho\":{:.3},\"max_residual_tension\":{:.2},\"specific_heat_cv\":{:.4},\"droplet_active_fraction\":{:.4},\"pre_robbins_swap_rate\":{:.4},\"post_robbins_swap_rate\":{:.4},\"adapted_horizons_bits\":[{}],\"level2_fixed_point_de\":{:.4},\"stopping_signal\":\"{}\",\"active_concept_ids\":[{}],\"active_lemma_count\":{}}}",
                    t.universe_id,
                    t.epoch,
                    t.nu,
                    t.lambda_data,
                    t.prior,
                    t.frontier_size,
                    t.vac_energy_bits,
                    t.best_energy_bits,
                    t.vocab_bits,
                    t.lemma_bits,
                    t.data_bits,
                    t.marginal_yield_rho,
                    t.max_residual_tension,
                    t.specific_heat_cv,
                    t.droplet_active_fraction,
                    t.pre_robbins_swap_rate,
                    t.post_robbins_swap_rate,
                    h_strs.join(","),
                    t.level2_fixed_point_de,
                    t.stopping_signal,
                    c_strs.join(","),
                    t.active_lemma_count
                )
                .unwrap();
            }
        }
    }

    let lean_path = ckpt_dir.join("multiverse_vacuum.lean");
    let total_decls = emit_lean_multiverse_file(&lean_path, &results_vec).expect("emit lean");

    // Write `results.json` including blind candidate concept tables (`0..3`^3) for the external Rosetta Spectrometer!
    let res_path = root.join("results.json");
    {
        let mut rf = BufWriter::new(File::create(&res_path).expect("results.json"));
        writeln!(rf, "{{").unwrap();
        writeln!(
            rf,
            "  \"total_rust_seconds\": {:.4},",
            start.elapsed().as_secs_f64()
        )
        .unwrap();
        writeln!(rf, "  \"phenomena_count\": {},", phenomena.len()).unwrap();
        writeln!(rf, "  \"total_lean_kernel_declarations\": {total_decls},").unwrap();

        // Candidate concept catalog (anonymous `c0, c1, ...` + 64-point evaluation table!)
        writeln!(rf, "  \"candidate_concepts\": [").unwrap();
        for (idx, cc) in cand_concepts.iter().enumerate() {
            let g_strs: Vec<String> = cc.grid_sig.iter().map(|v| v.to_string()).collect();
            let comma = if idx + 1 == cand_concepts.len() { "" } else { "," };
            writeln!(
                rf,
                "    {{\"concept_id\": {}, \"arity\": {}, \"dag_nodes\": {}, \"lean_expr\": \"{}\", \"grid_4x4x4\": [{}]}}{comma}",
                idx,
                cc.arity,
                cc.raw_body.dag_nodes(),
                escape_json(&cc.raw_body.to_lean("raw")),
                g_strs.join(",")
            )
            .unwrap();
        }
        writeln!(rf, "  ],").unwrap();

        // Universes summary
        writeln!(rf, "  \"universes\": [").unwrap();
        for (u_i, (cosmo, tels, ev)) in results_vec.iter().enumerate() {
            let last_t = tels.last().unwrap();
            let c_ids: Vec<String> = ev.defs.iter().map(|d| d.id.to_string()).collect();
            let l_strs: Vec<String> = ev
                .lemmas
                .iter()
                .map(|l| format!("\"{}\"", escape_json(&l.eq.to_lean_type(&format!("u{}", cosmo.universe_id)))))
                .collect();
            let comma = if u_i + 1 == results_vec.len() { "" } else { "," };
            writeln!(
                rf,
                "    {{\"universe_id\": {}, \"nu\": {:.2}, \"lambda_data\": {:.2}, \"prior\": \"{}\", \"epochs_run\": {}, \"vac_energy_bits\": {:.2}, \"final_energy_bits\": {:.2}, \"vocab_bits\": {:.2}, \"lemma_bits\": {:.2}, \"data_bits\": {:.2}, \"compressed_theorems\": {}, \"marginal_yield_rho\": {:.3}, \"pre_robbins_swap_rate\": {:.4}, \"post_robbins_swap_rate\": {:.4}, \"droplet_active_fraction\": {:.4}, \"specific_heat_cv\": {:.4}, \"stopping_signal\": \"{}\", \"invented_concept_ids\": [{}], \"invented_lemmas\": [{}]}}{comma}",
                cosmo.universe_id,
                cosmo.nu,
                cosmo.lambda_data,
                cosmo.prior.name(),
                tels.len(),
                last_t.vac_energy_bits,
                ev.total_energy,
                ev.vocab_bits,
                ev.lemma_bits,
                ev.data_bits,
                ev.compressed_count,
                last_t.marginal_yield_rho,
                last_t.pre_robbins_swap_rate,
                last_t.post_robbins_swap_rate,
                last_t.droplet_active_fraction,
                last_t.specific_heat_cv,
                last_t.stopping_signal,
                c_ids.join(","),
                l_strs.join(",")
            )
            .unwrap();
        }
        writeln!(rf, "  ]").unwrap();
        writeln!(rf, "}}").unwrap();
    }

    println!(
        "[4/4] Emitted {} pure `prelude` declarations to {} ({:.3}s total)",
        total_decls,
        lean_path.display(),
        start.elapsed().as_secs_f64()
    );
}
