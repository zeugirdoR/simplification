//! Baseline compilers for fair comparison against `Sim`:
//! - `(A) Naive`: Flat row-by-row evaluation of `Y_k = sum_j C_{k,j} x_j` with zero sharing.
//! - `(B1) Greedy Syntactic CSE`: Shares identical literal scalar-input terms `(C, x_j)` and
//!   greedily extracts the most frequent identical 2-term `+` subexpressions across outputs,
//!   without sign-inversion (`-(u - v) = v - u`) or distributive twiddle factoring (`c*(u +- v)`).
//! - `(B2) Sign-Canonical Paar (1997) Greedy CSE`: Full sign-canonicalized scalar deduplication
//!   (`+c*x_j` and `-c*x_j` share one multiplier; `+i*x_j` and `-i*x_j` share one `(-i)` flip)
//!   followed by iterative sign-canonical 2-term Paar (1997) CSE (`+(u +- v)` matched with
//!   `-(u +- v)`, e.g. `-(u - v) = v - u`) until convergence — identical to `Sim`'s zero-step
//!   output lowering without Parallel Tempering or distributive twiddle/syzygy search.

use std::collections::HashMap;
use crate::cyclotomic::{CycElem, CycRing};
use crate::dag::{lower_scalar_term, lower_signed_sum, DagOp, DagProgram};
use crate::sim_pt::emit_paar_cse;

/// `(A) Naive` unfactored compiler: evaluates each output row independently left-to-right.
pub fn compile_naive(ring: &CycRing, target_matrix: &[Vec<CycElem>]) -> DagProgram {
    let n_out = target_matrix.len();
    let n_in = if n_out > 0 { target_matrix[0].len() } else { 0 };
    let mut ops: Vec<DagOp> = Vec::new();
    let mut next_wire = n_in;
    let mut outputs = Vec::with_capacity(n_out);

    for row in target_matrix {
        let mut row_terms: Vec<(i8, usize)> = Vec::new();
        for (j, &c) in row.iter().enumerate() {
            if !c.is_zero() {
                let ts = lower_scalar_term(ring, c, j, &mut ops, &mut next_wire, None, None);
                row_terms.extend(ts);
            }
        }
        let out_w = lower_signed_sum(&row_terms, &mut ops, &mut next_wire);
        outputs.push(out_w);
    }

    let mut prog = DagProgram {
        num_inputs: n_in,
        cyc_n: ring.n,
        ops,
        outputs,
    };
    prog.prune_dead_ops();
    prog
}

/// `(B1) Greedy Syntactic CSE`:
/// 1. Deduplicates identical literal `(C, x_j)` terms across rows (exact `C` match only; `+c*x_j`
///    and `-c*x_j` are distinct syntactic literals).
/// 2. Iteratively finds the 2-literal pair `(T_a, T_b)` occurring together in the largest number
///    of rows (`>= 2`), binds `z = T_a + T_b`, and replaces `{T_a, T_b} -> {+z}` until no pair repeats.
pub fn compile_greedy_syntactic_cse(ring: &CycRing, target_matrix: &[Vec<CycElem>]) -> DagProgram {
    let n_out = target_matrix.len();
    let n_in = if n_out > 0 { target_matrix[0].len() } else { 0 };
    let mut ops: Vec<DagOp> = Vec::new();
    let mut next_wire = n_in;

    // Map each distinct literal `(j, C)` (with `C != 0`) to a signed wire `(sgn, wire_id)`,
    // without sharing `C` and `-C`!
    let mut literal_cache: HashMap<(usize, CycElem), Vec<(i8, usize)>> = HashMap::new();
    let mut row_lits: Vec<Vec<(i8, usize)>> = Vec::with_capacity(n_out);

    for row in target_matrix {
        let mut terms: Vec<(i8, usize)> = Vec::new();
        for (j, &c) in row.iter().enumerate() {
            if c.is_zero() {
                continue;
            }
            let mapped = if let Some(existing) = literal_cache.get(&(j, c)) {
                existing.clone()
            } else {
                let created = lower_scalar_term(ring, c, j, &mut ops, &mut next_wire, None, None);
                literal_cache.insert((j, c), created.clone());
                created
            };
            terms.extend(mapped);
        }
        row_lits.push(terms);
    }

    // Iteratively extract the most frequent identical 2-literal pair `(t1, t2)` (`t1 <= t2` ordered)
    // without sign-flipping (`(-x1, +x2)` does NOT match `(+x1, -x2)`).
    loop {
        let mut pair_counts: HashMap<((i8, usize), (i8, usize)), usize> = HashMap::new();
        for terms in &row_lits {
            // Collect distinct pairs in this row
            let mut seen_in_row = std::collections::HashSet::new();
            for a in 0..terms.len() {
                for b in (a + 1)..terms.len() {
                    let (p1, p2) = if terms[a] <= terms[b] {
                        (terms[a], terms[b])
                    } else {
                        (terms[b], terms[a])
                    };
                    // Require at least one `+1` or allow `(-w1 - w2)`? Standard `+`/`-` binary expression
                    // `w_a + w_b` or `w_a - w_b` requires at least one `+1` sign without unary negation refactoring!
                    if p1.0 < 0 && p2.0 < 0 {
                        continue;
                    }
                    if seen_in_row.insert((p1, p2)) {
                        *pair_counts.entry((p1, p2)).or_insert(0) += 1;
                    }
                }
            }
        }

        let best = pair_counts
            .into_iter()
            .filter(|&(_, cnt)| cnt >= 2)
            .max_by_key(|&(pair, cnt)| (cnt, std::cmp::Reverse(pair)));

        let Some(((t1, t2), _cnt)) = best else {
            break;
        };

        // Emit `z = t1 + t2` (at least one of t1.0, t2.0 is `+1`)
        let z_wire = *&mut next_wire;
        next_wire += 1;
        match (t1.0, t2.0) {
            (1, 1) => ops.push(DagOp::Add {
                out: z_wire,
                lhs: t1.1,
                rhs: t2.1,
            }),
            (1, -1) => ops.push(DagOp::Sub {
                out: z_wire,
                lhs: t1.1,
                rhs: t2.1,
            }),
            (-1, 1) => ops.push(DagOp::Sub {
                out: z_wire,
                lhs: t2.1,
                rhs: t1.1,
            }),
            _ => unreachable!(),
        }

        // Replace `{t1, t2}` in every row containing both
        for terms in &mut row_lits {
            if let Some(i1) = terms.iter().position(|&x| x == t1) {
                // Find t2 at index != i1
                if let Some(i2) = terms
                    .iter()
                    .enumerate()
                    .find(|&(idx, &x)| idx != i1 && x == t2)
                    .map(|(idx, _)| idx)
                {
                    let (hi, lo) = if i1 > i2 { (i1, i2) } else { (i2, i1) };
                    terms.remove(hi);
                    terms.remove(lo);
                    terms.push((1, z_wire));
                }
            }
        }
    }

    let mut outputs = Vec::with_capacity(n_out);
    for terms in &row_lits {
        let out_w = lower_signed_sum(terms, &mut ops, &mut next_wire);
        outputs.push(out_w);
    }

    let mut prog = DagProgram {
        num_inputs: n_in,
        cyc_n: ring.n,
        ops,
        outputs,
    };
    prog.prune_dead_ops();
    prog
}

/// `(B2) Sign-Canonical Paar (1997) Greedy CSE`:
/// 1. Sign-canonicalizes all scalar-input terms across rows (`+c*x_j` and `-c*x_j` share one
///    multiplier wire with `+1`/`-1` sign; `+i*x_j` and `-i*x_j` share one `(-i)` flip wire).
/// 2. Iteratively extracts the most frequent sign-canonical 2-term linear combination `u +- v`
///    (matching both `+(u +- v)` and `-(u +- v)`) across all rows until no pair repeats.
pub fn compile_sign_canonical_paar_cse(
    ring: &CycRing,
    target_matrix: &[Vec<CycElem>],
) -> DagProgram {
    let n_out = target_matrix.len();
    let n_in = if n_out > 0 { target_matrix[0].len() } else { 0 };
    let mut ops: Vec<DagOp> = Vec::new();
    let mut next_wire = n_in;

    let mut neg_i_cache: HashMap<usize, usize> = HashMap::new();
    let mut twiddle_cache: HashMap<(usize, CycElem), (i8, usize)> = HashMap::new();
    let mut signed_rows: Vec<Vec<(i8, usize)>> = Vec::with_capacity(n_out);

    for row in target_matrix {
        let mut terms: Vec<(i8, usize)> = Vec::new();
        for (j, &c) in row.iter().enumerate() {
            if c.is_zero() {
                continue;
            }
            let lowered = lower_scalar_term(
                ring,
                c,
                j,
                &mut ops,
                &mut next_wire,
                Some(&mut neg_i_cache),
                Some(&mut twiddle_cache),
            );
            terms.extend(lowered);
        }
        signed_rows.push(terms);
    }

    emit_paar_cse(&mut signed_rows, &mut ops, &mut next_wire);

    let mut outputs = Vec::with_capacity(n_out);
    for terms in &signed_rows {
        let out_w = lower_signed_sum(terms, &mut ops, &mut next_wire);
        outputs.push(out_w);
    }

    let mut prog = DagProgram {
        num_inputs: n_in,
        cyc_n: ring.n,
        ops,
        outputs,
    };
    prog.prune_dead_ops();
    prog
}
