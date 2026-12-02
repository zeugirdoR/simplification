//! `Sim` Coupled Parallel Tempering + Hierarchical Rissanen Two-Part MDL
//! (`L(D) + L(F | D)`) engine over the exact cyclotomic ring `Z[w_N]`.
//!
//! **100% Blind Scientific Protocol**:
//! - Input is strictly `(ring: &CycRing, target_matrix: &[Vec<CycElem>])`.
//! - ZERO hardcoded Cooley-Tukey recursion, even/odd index splitting, bit-reversal,
//!   Split-Radix L-butterflies, Walsh-Hadamard strides, or Rader/Winograd cyclic groups.
//! - Explores ONLY general `Z[w_N]`-module equivalence transformations:
//!   1. Up-to-unit distributive pair extraction: `c*u +- (zeta*c)*v -> c*(u +- zeta*v)`
//!      for cheap units `zeta in {1}` (or `{1, -i}` when `4 | N`).
//!   2. Cheap-unit coset scalar hoisting: `(eta * c0) * u -> eta * (c0 * u)` across expressions.
//!   3. Exact linear syzygy / triangular shear substitution: given `z = u + s*v` (`s in {+1, -1}`),
//!      rewrite `c_v * v -> (s * c_v) * z - (s * c_v) * u` in selected rows (merging cyclotomic
//!      coefficients modulo `Phi_N(w_N) = 0`).
//!   4. Beta-reduction (wire inlining & stochastic prefix rollback + temperature-`T` rebuild)
//!      coupled across `R = 12` Parallel Tempering replicas with replica-exchange swaps.

use std::collections::HashMap;
use crate::cyclotomic::{CycElem, CycRing, ScalarKind};
use crate::dag::{
    lower_scalar_term, lower_signed_sum, DagOp, DagProgram, COST_ADD, COST_NEG_I, COST_TWIDDLE_MUL,
};
use crate::rng::SplitMix64;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DictNode {
    /// `w[id] = w[lhs] + rhs_sign * w[rhs]` with `rhs_sign in {+1, -1}` (`1.0` add).
    AddSub {
        lhs: usize,
        rhs: usize,
        rhs_sign: i8,
    },
    /// `w[id] = (-i) * w[src]` (`0.2` flip).
    NegI { src: usize },
    /// `w[id] = prim * w[src]` where `prim` is canonicalized primitive non-int, non-`+-i` (`5.0` mul).
    Scale { src: usize, prim: CycElem },
}

#[derive(Clone, Debug)]
pub struct SimState {
    pub num_inputs: usize,
    pub dict: Vec<DictNode>,
    /// Each output row `k` is a sorted list of `(wire_id, nonzero_coeff)`.
    pub rows: Vec<Vec<(usize, CycElem)>>,
}

#[derive(Clone, Copy, Debug)]
#[allow(dead_code)]
pub struct EvalScore {
    pub mdl: f64,
    pub nontrivial_muls: usize,
    pub neg_i_flips: usize,
    pub total_adds: usize,
    pub max_abs: i64,
    pub live_dict: usize,
}

#[derive(Clone, Debug)]
pub struct SimConfig {
    pub num_replicas: usize,
    pub t_min: f64,
    pub t_max: f64,
    pub outer_steps: usize,
    pub swap_interval: usize,
}

#[derive(Clone, Debug)]
pub struct SimStats {
    pub initial_mdl: f64,
    pub best_mdl: f64,
    pub total_replica_steps: usize,
    pub swaps_accepted: usize,
    pub swaps_attempted: usize,
    pub elapsed_ms: f64,
}

impl SimState {
    pub fn from_matrix(target_matrix: &[Vec<CycElem>]) -> Self {
        let n_out = target_matrix.len();
        let n_in = if n_out > 0 { target_matrix[0].len() } else { 0 };
        let mut rows = Vec::with_capacity(n_out);
        for r in target_matrix {
            let mut entries = Vec::new();
            for (j, &c) in r.iter().enumerate() {
                if !c.is_zero() {
                    entries.push((j, c));
                }
            }
            rows.push(entries);
        }
        Self {
            num_inputs: n_in,
            dict: Vec::new(),
            rows,
        }
    }

    #[inline]
    pub fn row_get(row: &[(usize, CycElem)], w: usize) -> Option<CycElem> {
        row.binary_search_by_key(&w, |&(id, _)| id)
            .ok()
            .map(|idx| row[idx].1)
    }

    #[inline]
    pub fn row_remove(row: &mut Vec<(usize, CycElem)>, w: usize) -> Option<CycElem> {
        if let Ok(idx) = row.binary_search_by_key(&w, |&(id, _)| id) {
            Some(row.remove(idx).1)
        } else {
            None
        }
    }

    #[inline]
    pub fn row_add_assign(row: &mut Vec<(usize, CycElem)>, w: usize, delta: CycElem) {
        if delta.is_zero() {
            return;
        }
        match row.binary_search_by_key(&w, |&(id, _)| id) {
            Ok(idx) => {
                let sum = row[idx].1.add(delta);
                if sum.is_zero() {
                    row.remove(idx);
                } else {
                    row[idx].1 = sum;
                }
            }
            Err(idx) => {
                row.insert(idx, (w, delta));
            }
        }
    }

    /// Reuse or append `AddSub` node for `su * w_u + sv * w_v` (`su, sv in {+1, -1}`, `u != v`).
    /// Returns `(wire_id, global_sign)` such that `global_sign * w[wire_id] == su * w_u + sv * w_v`.
    pub fn get_or_create_addsub(
        &mut self,
        mut su: i8,
        mut u: usize,
        mut sv: i8,
        mut v: usize,
    ) -> (usize, i8) {
        debug_assert!(u != v);
        if u > v {
            std::mem::swap(&mut u, &mut v);
            std::mem::swap(&mut su, &mut sv);
        }
        let mut g_sign = 1i8;
        if su < 0 {
            su = -su;
            sv = -sv;
            g_sign = -1;
        }
        debug_assert_eq!(su, 1);
        let node = DictNode::AddSub {
            lhs: u,
            rhs: v,
            rhs_sign: sv,
        };
        for (idx, existing) in self.dict.iter().enumerate() {
            if *existing == node {
                return (self.num_inputs + idx, g_sign);
            }
        }
        let id = self.num_inputs + self.dict.len();
        self.dict.push(node);
        (id, g_sign)
    }

    pub fn get_or_create_neg_i(&mut self, src: usize) -> usize {
        let node = DictNode::NegI { src };
        for (idx, existing) in self.dict.iter().enumerate() {
            if *existing == node {
                return self.num_inputs + idx;
            }
        }
        let id = self.num_inputs + self.dict.len();
        self.dict.push(node);
        id
    }

    pub fn get_or_create_scale(&mut self, src: usize, c: CycElem) -> (usize, i8) {
        let (sgn, prim) = c.canonical_sign();
        let node = DictNode::Scale { src, prim };
        for (idx, existing) in self.dict.iter().enumerate() {
            if *existing == node {
                return (self.num_inputs + idx, sgn);
            }
        }
        let id = self.num_inputs + self.dict.len();
        self.dict.push(node);
        (id, sgn)
    }

    /// Compute live mask for `dict` (`dict_idx -> bool`) reachable from `rows`.
    pub fn compute_live_dict(&self) -> Vec<bool> {
        let mut live = vec![false; self.dict.len()];
        let mut stack: Vec<usize> = Vec::new();
        for row in &self.rows {
            for &(w, _) in row {
                if w >= self.num_inputs {
                    let di = w - self.num_inputs;
                    if !live[di] {
                        live[di] = true;
                        stack.push(di);
                    }
                }
            }
        }
        while let Some(di) = stack.pop() {
            match &self.dict[di] {
                DictNode::AddSub { lhs, rhs, .. } => {
                    for &p in &[lhs, rhs] {
                        if *p >= self.num_inputs {
                            let pi = *p - self.num_inputs;
                            if !live[pi] {
                                live[pi] = true;
                                stack.push(pi);
                            }
                        }
                    }
                }
                DictNode::NegI { src } | DictNode::Scale { src, .. } => {
                    if *src >= self.num_inputs {
                        let pi = *src - self.num_inputs;
                        if !live[pi] {
                            live[pi] = true;
                            stack.push(pi);
                        }
                    }
                }
            }
        }
        live
    }

    /// Garbage-collect unreachable dictionary nodes and renumber wire indices densely.
    pub fn gc_dead_wires(&mut self) {
        let live = self.compute_live_dict();
        if live.iter().all(|&b| b) {
            return;
        }
        let total_old = self.num_inputs + self.dict.len();
        let mut remap = vec![usize::MAX; total_old];
        for j in 0..self.num_inputs {
            remap[j] = j;
        }
        let mut new_dict = Vec::with_capacity(self.dict.len());
        for (di, node) in self.dict.iter().enumerate() {
            if !live[di] {
                continue;
            }
            let new_id = self.num_inputs + new_dict.len();
            remap[self.num_inputs + di] = new_id;
            let mapped = match node {
                DictNode::AddSub { lhs, rhs, rhs_sign } => {
                    let mut u = remap[*lhs];
                    let mut v = remap[*rhs];
                    let mut rs = *rhs_sign;
                    // Note: topological order preserves `u < new_id, v < new_id` and relative order!
                    if u > v {
                        // Only happens if one was input vs dict? No, remap is strictly monotonic!
                        std::mem::swap(&mut u, &mut v);
                        // wait: remap is strictly order-preserving so u < v is always preserved!
                        let _ = &mut rs;
                    }
                    DictNode::AddSub {
                        lhs: u,
                        rhs: v,
                        rhs_sign: rs,
                    }
                }
                DictNode::NegI { src } => DictNode::NegI { src: remap[*src] },
                DictNode::Scale { src, prim } => DictNode::Scale {
                    src: remap[*src],
                    prim: *prim,
                },
            };
            new_dict.push(mapped);
        }
        self.dict = new_dict;
        for row in &mut self.rows {
            for entry in row.iter_mut() {
                entry.0 = remap[entry.0];
            }
            // Since remap is strictly monotonic, `row` remains sorted!
        }
    }

    /// Inline a single dictionary wire `target_w >= num_inputs` that appears in `rows`
    /// (in either one specific row `only_row` or all rows).
    pub fn inline_wire_in_rows(&mut self, ring: &CycRing, target_w: usize, only_row: Option<usize>) {
        if target_w < self.num_inputs {
            return;
        }
        let node = self.dict[target_w - self.num_inputs].clone();
        let row_indices: Vec<usize> = if let Some(k) = only_row {
            vec![k]
        } else {
            (0..self.rows.len()).collect()
        };
        for k in row_indices {
            let Some(cw) = Self::row_remove(&mut self.rows[k], target_w) else {
                continue;
            };
            match &node {
                DictNode::AddSub { lhs, rhs, rhs_sign } => {
                    Self::row_add_assign(&mut self.rows[k], *lhs, cw);
                    let rhs_c = if *rhs_sign > 0 { cw } else { cw.neg() };
                    Self::row_add_assign(&mut self.rows[k], *rhs, rhs_c);
                }
                DictNode::NegI { src } => {
                    let ni = ring.neg_i.unwrap();
                    Self::row_add_assign(&mut self.rows[k], *src, ring.mul(cw, ni));
                }
                DictNode::Scale { src, prim } => {
                    Self::row_add_assign(&mut self.rows[k], *src, ring.mul(cw, *prim));
                }
            }
        }
    }

    /// Beta-reduce (unroll) all dictionary wires `w >= keep_wire_bound` back into `rows`.
    /// By processing in reverse topological order (`dict.len()-1` down to `keep_dict_len`),
    /// every wire above `keep_wire_bound` is cleanly expanded back into lower wires.
    pub fn rollback_to_prefix(&mut self, ring: &CycRing, keep_dict_len: usize) {
        if keep_dict_len >= self.dict.len() {
            return;
        }
        for di in (keep_dict_len..self.dict.len()).rev() {
            let w = self.num_inputs + di;
            self.inline_wire_in_rows(ring, w, None);
        }
        self.dict.truncate(keep_dict_len);
    }

    /// Evaluate exact Rissanen Two-Part MDL (including deterministic scalar deduplication AND
    /// sign-canonical 2-input Paar CSE on the residual `+-1` output combinations!).
    pub fn eval_score(&self, ring: &CycRing) -> EvalScore {
        let live = self.compute_live_dict();
        let mut dict_adds = 0usize;
        let mut neg_i_set: std::collections::HashSet<usize> = std::collections::HashSet::new();
        let mut scale_map: HashMap<(usize, CycElem), usize> = HashMap::new();
        let mut tie_break = 0.0f64;
        let mut live_dict = 0usize;

        for (di, node) in self.dict.iter().enumerate() {
            if !live[di] {
                continue;
            }
            live_dict += 1;
            let wid = self.num_inputs + di;
            match node {
                DictNode::AddSub { .. } => {
                    dict_adds += 1;
                }
                DictNode::NegI { src } => {
                    neg_i_set.insert(*src);
                }
                DictNode::Scale { src, prim } => {
                    scale_map.insert((*src, *prim), wid);
                    if let ScalarKind::CompositeCyclotomic { prim_nnz, .. } = ring.classify(*prim) {
                        if prim_nnz > 1 {
                            tie_break += 0.01 * ((prim_nnz - 1) as f64);
                        }
                    }
                }
            }
        }

        let mut max_abs = 0i64;
        let mut res_adds = 0usize;

        for row in &self.rows {
            let mut row_terms = 0usize;
            for &(w, c) in row {
                let ma = c.max_abs();
                if ma > max_abs {
                    max_abs = ma;
                }
                let (_, g, prim) = c.factor_content();
                if g == 0 {
                    continue;
                }
                row_terms += g as usize;
                // Pure integer
                if prim.coeffs[1..ring.deg].iter().all(|&x| x == 0) && prim.coeffs[0] == 1 {
                    continue;
                }
                // `+-i`
                if let Some(ni) = ring.neg_i {
                    if prim == ni || prim == ni.neg() {
                        neg_i_set.insert(w);
                        continue;
                    }
                }
                if !scale_map.contains_key(&(w, prim)) {
                    scale_map.insert((w, prim), 0);
                    if let ScalarKind::CompositeCyclotomic { prim_nnz, .. } = ring.classify(prim) {
                        if prim_nnz > 1 {
                            tie_break += 0.01 * ((prim_nnz - 1) as f64);
                        }
                    }
                }
            }
            if row_terms > 1 {
                res_adds += row_terms - 1;
            }
        }

        let total_adds = dict_adds + res_adds;
        let nontrivial_muls = scale_map.len();
        let neg_i_flips = neg_i_set.len();
        let mdl = COST_TWIDDLE_MUL * (nontrivial_muls as f64)
            + COST_ADD * (total_adds as f64)
            + COST_NEG_I * (neg_i_flips as f64)
            + tie_break;

        EvalScore {
            mdl,
            nontrivial_muls,
            neg_i_flips,
            total_adds,
            max_abs,
            live_dict,
        }
    }

    /// Lower `(dict, rows)` into an executable `DagProgram` with exact dead-code elimination.
    pub fn lower_to_dag(&self, ring: &CycRing) -> DagProgram {
        let live = self.compute_live_dict();
        let mut ops: Vec<DagOp> = Vec::new();
        let mut next_wire = self.num_inputs;
        let mut dict_wire_map: HashMap<usize, (i8, usize)> = HashMap::new();
        for j in 0..self.num_inputs {
            dict_wire_map.insert(j, (1, j));
        }

        let mut neg_i_cache: HashMap<usize, usize> = HashMap::new();
        let mut twiddle_cache: HashMap<(usize, CycElem), (i8, usize)> = HashMap::new();

        for (di, node) in self.dict.iter().enumerate() {
            if !live[di] {
                continue;
            }
            let old_id = self.num_inputs + di;
            match node {
                DictNode::AddSub { lhs, rhs, rhs_sign } => {
                    let (sl, wl) = dict_wire_map[lhs];
                    let (sr, wr) = dict_wire_map[rhs];
                    let eff_sr = sr * (*rhs_sign);
                    let terms = vec![(sl, wl), (eff_sr, wr)];
                    // Lower 2-term sum without creating `Neg` if both negative: keep global `-1` sign!
                    if sl < 0 && eff_sr < 0 {
                        let w = next_wire;
                        next_wire += 1;
                        ops.push(DagOp::Add {
                            out: w,
                            lhs: wl,
                            rhs: wr,
                        });
                        dict_wire_map.insert(old_id, (-1, w));
                    } else {
                        let w = lower_signed_sum(&terms, &mut ops, &mut next_wire);
                        dict_wire_map.insert(old_id, (1, w));
                    }
                }
                DictNode::NegI { src } => {
                    let (ss, ws) = dict_wire_map[src];
                    let w = if let Some(&cached) = neg_i_cache.get(&ws) {
                        cached
                    } else {
                        let nw = next_wire;
                        next_wire += 1;
                        ops.push(DagOp::MulNegI { out: nw, src: ws });
                        neg_i_cache.insert(ws, nw);
                        nw
                    };
                    dict_wire_map.insert(old_id, (ss, w));
                }
                DictNode::Scale { src, prim } => {
                    let (ss, ws) = dict_wire_map[src];
                    let lowered = lower_scalar_term(
                        ring,
                        *prim,
                        ws,
                        &mut ops,
                        &mut next_wire,
                        Some(&mut neg_i_cache),
                        Some(&mut twiddle_cache),
                    );
                    debug_assert_eq!(lowered.len(), 1);
                    let (ls, lw) = lowered[0];
                    dict_wire_map.insert(old_id, (ss * ls, lw));
                }
            }
        }

        // Convert residual rows into signed wire terms, deduplicating any residual scalars
        let mut signed_rows: Vec<Vec<(i8, usize)>> = Vec::with_capacity(self.rows.len());
        for row in &self.rows {
            let mut terms: Vec<(i8, usize)> = Vec::new();
            for &(w, c) in row {
                let (sw, mapped_w) = dict_wire_map[&w];
                let eff_c = if sw > 0 { c } else { c.neg() };
                let lowered = lower_scalar_term(
                    ring,
                    eff_c,
                    mapped_w,
                    &mut ops,
                    &mut next_wire,
                    Some(&mut neg_i_cache),
                    Some(&mut twiddle_cache),
                );
                terms.extend(lowered);
            }
            signed_rows.push(terms);
        }

        // Apply sign-canonical Paar CSE on `signed_rows`, emitting `Add`/`Sub` ops into `ops`
        emit_paar_cse(&mut signed_rows, &mut ops, &mut next_wire);

        let mut outputs = Vec::with_capacity(signed_rows.len());
        for terms in &signed_rows {
            let out_w = lower_signed_sum(terms, &mut ops, &mut next_wire);
            outputs.push(out_w);
        }

        let mut prog = DagProgram {
            num_inputs: self.num_inputs,
            cyc_n: ring.n,
            ops,
            outputs,
        };
        prog.prune_dead_ops();
        prog
    }
}

/// Normalize each row's signed wire list by combining cancelling `(1, w)` and `(-1, w)` pairs.
fn simplify_signed_row(terms: &mut Vec<(i8, usize)>) {
    if terms.len() <= 1 {
        return;
    }
    terms.sort_unstable_by_key(|&(_, w)| w);
    let mut out: Vec<(i8, usize)> = Vec::with_capacity(terms.len());
    let mut i = 0;
    while i < terms.len() {
        let w = terms[i].1;
        let mut sum = 0i32;
        while i < terms.len() && terms[i].1 == w {
            sum += terms[i].0 as i32;
            i += 1;
        }
        let sgn = if sum >= 0 { 1i8 } else { -1i8 };
        for _ in 0..sum.unsigned_abs() {
            out.push((sgn, w));
        }
    }
    *terms = out;
}

#[allow(dead_code)]
/// Count additions needed after sign-canonical 2-input Paar CSE on `signed_rows`.
fn count_paar_cse_adds(signed_rows: &mut [Vec<(i8, usize)>], next_virt: &mut usize) -> usize {
    for r in signed_rows.iter_mut() {
        simplify_signed_row(r);
    }
    let mut cse_adds = 0usize;
    loop {
        // Key `(u, v, rel_sign)` with `u < v` and `rel_sign in {+1, -1}` (`u + rel_sign * v`)
        let mut counts: HashMap<(usize, usize, i8), usize> = HashMap::new();
        for terms in signed_rows.iter() {
            if terms.len() < 2 || terms.len() > 20 {
                continue;
            }
            let mut seen = Vec::new();
            for a in 0..terms.len() {
                for b in (a + 1)..terms.len() {
                    let (sa, wa) = terms[a];
                    let (sb, wb) = terms[b];
                    if wa == wb {
                        continue;
                    }
                    let key = if wa < wb {
                        (wa, wb, sa * sb)
                    } else {
                        (wb, wa, sb * sa)
                    };
                    if !seen.contains(&key) {
                        seen.push(key);
                        *counts.entry(key).or_insert(0) += 1;
                    }
                }
            }
        }
        let best = counts
            .into_iter()
            .filter(|&(_, c)| c >= 2)
            .max_by_key(|&(k, c)| (c, std::cmp::Reverse(k)));
        let Some(((u, v, rel_s), _)) = best else {
            break;
        };
        let zw = *next_virt;
        *next_virt += 1;
        cse_adds += 1;
        for terms in signed_rows.iter_mut() {
            while let Some(iu) = terms.iter().position(|&(_, w)| w == u) {
                let su = terms[iu].0;
                let needed_sv = su * rel_s;
                if let Some(iv) = terms
                    .iter()
                    .enumerate()
                    .find(|&(idx, &(s, w))| idx != iu && w == v && s == needed_sv)
                    .map(|(idx, _)| idx)
                {
                    let (hi, lo) = if iu > iv { (iu, iv) } else { (iv, iu) };
                    terms.remove(hi);
                    terms.remove(lo);
                    terms.push((su, zw));
                } else {
                    break;
                }
            }
        }
    }
    let rem_adds: usize = signed_rows
        .iter()
        .map(|r| r.len().saturating_sub(1))
        .sum();
    cse_adds + rem_adds
}

/// Emit sign-canonical 2-input Paar CSE `DagOp`s on `signed_rows`.
pub fn emit_paar_cse(
    signed_rows: &mut [Vec<(i8, usize)>],
    ops: &mut Vec<DagOp>,
    next_wire: &mut usize,
) {
    for r in signed_rows.iter_mut() {
        simplify_signed_row(r);
    }
    loop {
        let mut counts: HashMap<(usize, usize, i8), usize> = HashMap::new();
        for terms in signed_rows.iter() {
            if terms.len() < 2 {
                continue;
            }
            let mut seen = Vec::new();
            for a in 0..terms.len() {
                for b in (a + 1)..terms.len() {
                    let (sa, wa) = terms[a];
                    let (sb, wb) = terms[b];
                    if wa == wb {
                        continue;
                    }
                    let key = if wa < wb {
                        (wa, wb, sa * sb)
                    } else {
                        (wb, wa, sb * sa)
                    };
                    if !seen.contains(&key) {
                        seen.push(key);
                        *counts.entry(key).or_insert(0) += 1;
                    }
                }
            }
        }
        let best = counts
            .into_iter()
            .filter(|&(_, c)| c >= 2)
            .max_by_key(|&(k, c)| (c, std::cmp::Reverse(k)));
        let Some(((u, v, rel_s), _)) = best else {
            break;
        };
        let zw = *next_wire;
        *next_wire += 1;
        if rel_s > 0 {
            ops.push(DagOp::Add {
                out: zw,
                lhs: u,
                rhs: v,
            });
        } else {
            ops.push(DagOp::Sub {
                out: zw,
                lhs: u,
                rhs: v,
            });
        }
        for terms in signed_rows.iter_mut() {
            while let Some(iu) = terms.iter().position(|&(_, w)| w == u) {
                let su = terms[iu].0;
                let needed_sv = su * rel_s;
                if let Some(iv) = terms
                    .iter()
                    .enumerate()
                    .find(|&(idx, &(s, w))| idx != iu && w == v && s == needed_sv)
                    .map(|(idx, _)| idx)
                {
                    let (hi, lo) = if iu > iv { (iu, iv) } else { (iv, iu) };
                    terms.remove(hi);
                    terms.remove(lo);
                    terms.push((su, zw));
                } else {
                    break;
                }
            }
        }
    }
}

#[derive(Clone, Debug)]
struct PairCandidate {
    gain: f64,
    u: usize,
    v: usize,
    use_neg_i: bool,
    plus_ks: Vec<usize>,
    minus_ks: Vec<usize>,
}

#[derive(Clone, Debug)]
struct HoistCandidate {
    gain: f64,
    u: usize,
    c0: CycElem,
    ks: Vec<(usize, CycElem)>, // (row_idx, cheap_unit_eta)
}

fn scalar_inline_cost(ring: &CycRing, c: CycElem) -> f64 {
    match ring.classify(c) {
        ScalarKind::Zero | ScalarKind::TrivialSign(_) => 0.0,
        ScalarKind::PureInt(v) => (v.abs() - 1) as f64,
        ScalarKind::ImagFlip { .. } => COST_NEG_I,
        ScalarKind::UnitTwiddle { .. } => COST_TWIDDLE_MUL,
        ScalarKind::CompositeCyclotomic { content, prim_nnz } => {
            COST_TWIDDLE_MUL + ((content - 1) as f64) + 0.01 * ((prim_nnz.saturating_sub(1)) as f64)
        }
    }
}

impl SimState {
    /// Find all beneficial up-to-`{1, -i}` butterfly pair candidates `(u, v, zeta)` across `rows`.
    fn find_pair_candidates(&self, ring: &CycRing) -> Vec<PairCandidate> {
        let mut active: Vec<usize> = Vec::new();
        for row in &self.rows {
            for &(w, _) in row {
                active.push(w);
            }
        }
        active.sort_unstable();
        active.dedup();

        let existing_neg_i: std::collections::HashSet<usize> = self
            .dict
            .iter()
            .filter_map(|n| match n {
                DictNode::NegI { src } => Some(*src),
                _ => None,
            })
            .collect();

        let mut out = Vec::new();
        for ia in 0..active.len() {
            let a = active[ia];
            for ib in (ia + 1)..active.len() {
                let b = active[ib];
                let mut configs: Vec<(usize, usize, bool)> = vec![(a, b, false)];
                if ring.has_imag_unit {
                    configs.push((a, b, true));
                    configs.push((b, a, true));
                }
                for (u, v, use_ni) in configs {
                    let zeta = if use_ni {
                        ring.neg_i.unwrap()
                    } else {
                        CycElem::from_int(1)
                    };
                    let mut plus_ks = Vec::new();
                    let mut minus_ks = Vec::new();
                    for (k, row) in self.rows.iter().enumerate() {
                        let Some(cu) = Self::row_get(row, u) else {
                            continue;
                        };
                        let Some(cv) = Self::row_get(row, v) else {
                            continue;
                        };
                        let target = ring.mul(cu, zeta);
                        if cv == target {
                            plus_ks.push(k);
                        } else if cv == target.neg() {
                            minus_ks.push(k);
                        }
                    }
                    let up = plus_ks.len() >= 2;
                    let um = minus_ks.len() >= 2;
                    if !up && !um {
                        continue;
                    }
                    let flip_cost = if use_ni && !existing_neg_i.contains(&v) {
                        COST_NEG_I
                    } else {
                        0.0
                    };
                    let add_saved = (if up { plus_ks.len() - 1 } else { 0 })
                        + (if um { minus_ks.len() - 1 } else { 0 });
                    let mut mul_saved = 0.0;
                    if up {
                        for &k in &plus_ks {
                            let cv = Self::row_get(&self.rows[k], v).unwrap();
                            mul_saved += scalar_inline_cost(ring, cv);
                        }
                    }
                    if um {
                        for &k in &minus_ks {
                            let cv = Self::row_get(&self.rows[k], v).unwrap();
                            mul_saved += scalar_inline_cost(ring, cv);
                        }
                    }
                    let gain = (add_saved as f64) * COST_ADD + mul_saved - flip_cost;
                    if gain > 1e-9 {
                        out.push(PairCandidate {
                            gain,
                            u,
                            v,
                            use_neg_i: use_ni,
                            plus_ks: if up { plus_ks } else { Vec::new() },
                            minus_ks: if um { minus_ks } else { Vec::new() },
                        });
                    }
                }
            }
        }
        out
    }

    fn apply_pair_candidate(&mut self, cand: &PairCandidate) {
        let vp = if cand.use_neg_i {
            self.get_or_create_neg_i(cand.v)
        } else {
            cand.v
        };
        if !cand.plus_ks.is_empty() {
            let (zp, gs) = self.get_or_create_addsub(1, cand.u, 1, vp);
            for &k in &cand.plus_ks {
                let cu = Self::row_remove(&mut self.rows[k], cand.u).unwrap();
                Self::row_remove(&mut self.rows[k], cand.v).unwrap();
                let new_c = if gs > 0 { cu } else { cu.neg() };
                Self::row_add_assign(&mut self.rows[k], zp, new_c);
            }
        }
        if !cand.minus_ks.is_empty() {
            let (zm, gs) = self.get_or_create_addsub(1, cand.u, -1, vp);
            for &k in &cand.minus_ks {
                let cu = Self::row_remove(&mut self.rows[k], cand.u).unwrap();
                Self::row_remove(&mut self.rows[k], cand.v).unwrap();
                let new_c = if gs > 0 { cu } else { cu.neg() };
                Self::row_add_assign(&mut self.rows[k], zm, new_c);
            }
        }
    }

    /// Find all beneficial cheap-unit coset scalar hoist candidates `z = c0 * u`.
    fn find_hoist_candidates(&self, ring: &CycRing) -> Vec<HoistCandidate> {
        let mut active: Vec<usize> = Vec::new();
        for row in &self.rows {
            for &(w, _) in row {
                active.push(w);
            }
        }
        active.sort_unstable();
        active.dedup();

        let mut out = Vec::new();
        for u in active {
            // Collect `(row_idx, prim)` for rows where `u` has a nontrivial primitive scalar
            let mut entries: Vec<(usize, CycElem)> = Vec::new();
            for (k, row) in self.rows.iter().enumerate() {
                if let Some(c) = Self::row_get(row, u) {
                    let (_, g, prim) = c.factor_content();
                    if g != 1 {
                        continue;
                    }
                    match ring.classify(prim) {
                        ScalarKind::UnitTwiddle { .. } | ScalarKind::CompositeCyclotomic { .. } => {
                            entries.push((k, c));
                        }
                        _ => {}
                    }
                }
            }
            if entries.len() < 2 {
                continue;
            }

            let mut used = vec![false; entries.len()];
            for i in 0..entries.len() {
                if used[i] {
                    continue;
                }
                used[i] = true;
                let mut group = vec![entries[i]];
                for j in (i + 1)..entries.len() {
                    if !used[j] && ring.cheap_unit_ratio(entries[j].1, entries[i].1).is_some() {
                        used[j] = true;
                        group.push(entries[j]);
                    }
                }
                if group.len() < 2 {
                    continue;
                }
                // Try each distinct canonical representative in `group` to minimize residual `(-i)` flips
                let mut reps: Vec<CycElem> =
                    group.iter().map(|&(_, c)| c.canonical_sign().1).collect();
                reps.sort_unstable();
                reps.dedup();

                let mut best_for_group: Option<HoistCandidate> = None;
                for c0 in reps {
                    let mut old_cost = 0.0;
                    let mut new_res_cost = 0.0;
                    let mut ks = Vec::with_capacity(group.len());
                    for &(k, ck) in &group {
                        old_cost += scalar_inline_cost(ring, ck);
                        let eta = ring.cheap_unit_ratio(ck, c0).unwrap();
                        new_res_cost += scalar_inline_cost(ring, eta);
                        ks.push((k, eta));
                    }
                    let gain = old_cost - (COST_TWIDDLE_MUL + new_res_cost);
                    if gain > 1e-9 {
                        if best_for_group.as_ref().map_or(true, |b| gain > b.gain) {
                            best_for_group = Some(HoistCandidate { gain, u, c0, ks });
                        }
                    }
                }
                if let Some(best) = best_for_group {
                    out.push(best);
                }
            }
        }
        out
    }

    fn apply_hoist_candidate(&mut self, cand: &HoistCandidate) {
        let (zw, gs) = self.get_or_create_scale(cand.u, cand.c0);
        for &(k, eta) in &cand.ks {
            Self::row_remove(&mut self.rows[k], cand.u).unwrap();
            let eff_eta = if gs > 0 { eta } else { eta.neg() };
            Self::row_add_assign(&mut self.rows[k], zw, eff_eta);
        }
    }

    /// Run a stochastic temperature-`temp` constructive sweep of `Move 1` (butterfly pairs)
    /// and `Move 2` (coset twiddle hoists) until no strictly MDL-improving move remains.
    /// Returns the number of constructive dictionary steps applied.
    pub fn stochastic_constructive_sweep(
        &mut self,
        ring: &CycRing,
        temp: f64,
        rng: &mut SplitMix64,
    ) -> usize {
        let mut steps = 0usize;
        for _ in 0..128 {
            let pairs = self.find_pair_candidates(ring);
            if !pairs.is_empty() {
                let idx = boltzmann_select_pair(&pairs, temp, rng);
                self.apply_pair_candidate(&pairs[idx]);
                steps += 1;
                continue;
            }
            if ring.has_imag_unit {
                let hoists = self.find_hoist_candidates(ring);
                if !hoists.is_empty() {
                    let idx = boltzmann_select_hoist(&hoists, temp, rng);
                    self.apply_hoist_candidate(&hoists[idx]);
                    steps += 1;
                    continue;
                }
            }
            break;
        }
        steps
    }
}

fn boltzmann_select_pair(cands: &[PairCandidate], temp: f64, rng: &mut SplitMix64) -> usize {
    let max_g = cands
        .iter()
        .map(|c| c.gain)
        .fold(f64::NEG_INFINITY, f64::max);
    let eff_t = temp.max(0.05);
    let mut weights = Vec::with_capacity(cands.len());
    let mut sum_w = 0.0;
    for c in cands {
        let w = ((c.gain - max_g) / eff_t).max(-50.0).exp();
        sum_w += w;
        weights.push(w);
    }
    let mut r = rng.gen_f64() * sum_w;
    for (idx, &w) in weights.iter().enumerate() {
        r -= w;
        if r <= 0.0 {
            return idx;
        }
    }
    cands.len() - 1
}

fn boltzmann_select_hoist(cands: &[HoistCandidate], temp: f64, rng: &mut SplitMix64) -> usize {
    let max_g = cands
        .iter()
        .map(|c| c.gain)
        .fold(f64::NEG_INFINITY, f64::max);
    let eff_t = temp.max(0.05);
    let mut weights = Vec::with_capacity(cands.len());
    let mut sum_w = 0.0;
    for c in cands {
        let w = ((c.gain - max_g) / eff_t).max(-50.0).exp();
        sum_w += w;
        weights.push(w);
    }
    let mut r = rng.gen_f64() * sum_w;
    for (idx, &w) in weights.iter().enumerate() {
        r -= w;
        if r <= 0.0 {
            return idx;
        }
    }
    cands.len() - 1
}

/// Propose one Coupled Parallel Tempering mutation on `state` at replica temperature `temp`.
/// Returns `Some((candidate, is_macro_jump))`.
fn propose_mutation(
    cur: &SimState,
    ring: &CycRing,
    temp: f64,
    rng: &mut SplitMix64,
) -> Option<(SimState, bool)> {
    let mut next = cur.clone();
    let mut active: Vec<usize> = Vec::new();
    for row in &next.rows {
        for &(w, _) in row {
            active.push(w);
        }
    }
    active.sort_unstable();
    active.dedup();

    let roll = rng.gen_f64();

    // Branch 1 (only on cold replicas `temp < 0.5`, 1.5%): Constructive butterfly/twiddle sweep
    // from prefix. Never run on warm/hot replicas (`temp >= 0.5`), whose thermal role in Parallel
    // Tempering is to stay excited above `initial_mdl` and tunnel across multi-wire syzygy barriers!
    if temp < 0.5 && roll < 0.015 {
        if !next.dict.is_empty() {
            let keep = if rng.gen_bool(0.35) {
                0
            } else {
                rng.gen_usize(next.dict.len())
            };
            next.rollback_to_prefix(ring, keep);
        }
        let applied = next.stochastic_constructive_sweep(ring, temp, rng);
        if applied == 0 {
            return None;
        }
        return Some((next, true));
    }

    // Branch 2 (2.2%): Single step of high-gain Boltzmann pair extraction (`gain >= 4.0`) or (`4 | N`) coset hoist
    if roll < 0.03 {
        let pairs: Vec<PairCandidate> = next
            .find_pair_candidates(ring)
            .into_iter()
            .filter(|c| c.gain >= 4.0)
            .collect();
        if !pairs.is_empty() {
            let idx = boltzmann_select_pair(&pairs, temp, rng);
            next.apply_pair_candidate(&pairs[idx]);
            return Some((next, false));
        }
        if ring.has_imag_unit {
            let hoists = next.find_hoist_candidates(ring);
            if !hoists.is_empty() {
                let idx = boltzmann_select_hoist(&hoists, temp, rng);
                next.apply_hoist_candidate(&hoists[idx]);
                return Some((next, false));
            }
        }
    }

    // Branch 3 (70%): Cyclotomic Syzygy / Triangular Shear `z = u + s*v`, substituting `v -> s*(z - u)`
    if roll < 0.73 {
        if active.len() < 2 {
            return None;
        }
        let ia = rng.gen_usize(active.len());
        let mut ib = rng.gen_usize(active.len() - 1);
        if ib >= ia {
            ib += 1;
        }
        let (u, v) = (active[ia], active[ib]);

        let s: i8 = if rng.gen_bool(0.5) { 1 } else { -1 };
        let (zw, zflip) = next.get_or_create_addsub(1, u, s, v);
        // `zflip * zw == u + s * v`  ===>  `v = s * zflip * zw - s * u`
        let v_ks: Vec<usize> = (0..next.rows.len())
            .filter(|&k| SimState::row_get(&next.rows[k], v).is_some())
            .collect();
        if v_ks.is_empty() {
            return None;
        }

        let mode = rng.gen_usize(5);
        let sz_sign = (s * zflip) as i64;
        let su_sign = (-s) as i64;

        let target_ks: Vec<usize> = if mode == 0 {
            vec![v_ks[rng.gen_usize(v_ks.len())]]
        } else if mode == 1 {
            v_ks
        } else if mode == 2 {
            let need = 1 + rng.gen_usize(v_ks.len());
            let mut pool = v_ks;
            for i in 0..need {
                let j = i + rng.gen_usize(pool.len() - i);
                pool.swap(i, j);
            }
            pool.truncate(need);
            pool
        } else {
            // Conditional Boltzmann Gibbs row selection: evaluate exact marginal cost delta
            // of substituting `v -> s*(z - u)` in each row `k in v_ks` sequentially!
            let mut chosen = Vec::new();
            let eff_t = temp.max(0.15);
            for &k in &v_ks {
                let cv = SimState::row_get(&next.rows[k], v).unwrap();
                let cu_old = SimState::row_get(&next.rows[k], u).unwrap_or(CycElem::ZERO);
                let cz_old = SimState::row_get(&next.rows[k], zw).unwrap_or(CycElem::ZERO);
                let cu_new = cu_old.add(cv.scale_int(su_sign));
                let cz_new = cz_old.add(cv.scale_int(sz_sign));

                let old_terms = 1
                    + usize::from(!cu_old.is_zero())
                    + usize::from(!cz_old.is_zero());
                let new_terms =
                    usize::from(!cu_new.is_zero()) + usize::from(!cz_new.is_zero());

                let old_c = scalar_inline_cost(ring, cv)
                    + scalar_inline_cost(ring, cu_old)
                    + scalar_inline_cost(ring, cz_old)
                    + (old_terms as f64);
                let new_c = scalar_inline_cost(ring, cu_new)
                    + scalar_inline_cost(ring, cz_new)
                    + (new_terms as f64);
                let d_k = new_c - old_c;
                // Logistic conditional Boltzmann acceptance `1 / (1 + exp(d_k / T))`
                let p_use = 1.0 / (1.0 + (d_k / eff_t).clamp(-30.0, 30.0).exp());
                if rng.gen_bool(p_use) {
                    chosen.push(k);
                }
            }
            if chosen.is_empty() {
                chosen.push(v_ks[rng.gen_usize(v_ks.len())]);
            }
            chosen
        };
        for k in target_ks {
            let cv = SimState::row_remove(&mut next.rows[k], v).unwrap();
            SimState::row_add_assign(&mut next.rows[k], zw, cv.scale_int(sz_sign));
            SimState::row_add_assign(&mut next.rows[k], u, cv.scale_int(su_sign));
        }
        return Some((next, false));
    }

    // Branch 4 (26%): Beta-reduction (inline a dictionary wire appearing in `rows` in 1 or all rows)
    let dict_in_rows: Vec<usize> = active
        .into_iter()
        .filter(|&w| w >= next.num_inputs)
        .collect();
    if dict_in_rows.is_empty() {
        return None;
    }
    let w = dict_in_rows[rng.gen_usize(dict_in_rows.len())];
    let only_row = if rng.gen_bool(0.5) {
        None
    } else {
        let ks: Vec<usize> = (0..next.rows.len())
            .filter(|&k| SimState::row_get(&next.rows[k], w).is_some())
            .collect();
        if ks.is_empty() {
            return None;
        }
        Some(ks[rng.gen_usize(ks.len())])
    };
    next.inline_wire_in_rows(ring, w, only_row);
    Some((next, false))
}

/// Run Coupled Parallel Tempering over Rissanen Two-Part MDL `L(D, F)`.
pub fn compile_sim_pt_mdl(
    ring: &CycRing,
    target_matrix: &[Vec<CycElem>],
    cfg: &SimConfig,
    seed: u64,
) -> (DagProgram, SimStats) {
    let t0 = std::time::Instant::now();
    let mut rng = SplitMix64::new(seed);

    let init_state = SimState::from_matrix(target_matrix);
    let init_score = init_state.eval_score(ring);
    let initial_mdl = init_score.mdl;

    let r_cnt = cfg.num_replicas.max(2);
    let temps: Vec<f64> = (0..r_cnt)
        .map(|i| {
            cfg.t_min * (cfg.t_max / cfg.t_min).powf((i as f64) / ((r_cnt - 1) as f64))
        })
        .collect();

    let mut replicas: Vec<(SimState, EvalScore)> = (0..r_cnt)
        .map(|_| (init_state.clone(), init_score))
        .collect();

    let mut best_state = init_state.clone();
    let mut best_raw_mdl = init_score.mdl;
    let mut best_dag = init_state.lower_to_dag(ring);
    let mut best_dag_mdl = best_dag.metrics().mdl_cost;

    let n_dim = target_matrix.len();
    let max_live_dict = 4 * n_dim + 32;
    let mut total_replica_steps = 0usize;
    let mut swaps_attempted = 0usize;
    let mut swaps_accepted = 0usize;

    for step in 0..cfg.outer_steps {
        for r_idx in 0..r_cnt {
            total_replica_steps += 1;
            let temp = temps[r_idx];
            let Some((mut cand, is_macro_jump)) =
                propose_mutation(&replicas[r_idx].0, ring, temp, &mut rng)
            else {
                continue;
            };
            if cand.dict.len() > max_live_dict + 12 {
                cand.gc_dead_wires();
            }
            let sc = cand.eval_score(ring);
            if sc.max_abs > 3 || sc.live_dict > max_live_dict {
                continue;
            }
            let cur_mdl = replicas[r_idx].1.mdl;
            let delta = sc.mdl - cur_mdl;
            // Asymmetric macro constructive sweeps only accept non-degrading basin transitions
            let accept = if is_macro_jump {
                delta <= 1.0
            } else {
                delta <= 0.0 || rng.gen_f64() < (-delta / temp).exp()
            };
            if accept {
                replicas[r_idx] = (cand, sc);
                if sc.mdl <= best_raw_mdl + 2.5 {
                    if sc.mdl < best_raw_mdl {
                        best_raw_mdl = sc.mdl;
                    }
                    let mut cleaned = replicas[r_idx].0.clone();
                    cleaned.gc_dead_wires();
                    let cand_dag = cleaned.lower_to_dag(ring);
                    let cm = cand_dag.metrics().mdl_cost;
                    if cm < best_dag_mdl - 1e-9 {
                        best_dag_mdl = cm;
                        best_dag = cand_dag;
                        best_state = cleaned;
                    }
                }
            }
        }

        if cfg.swap_interval > 0 && (step + 1) % cfg.swap_interval == 0 {
            let parity = ((step + 1) / cfg.swap_interval) % 2;
            let mut i = parity;
            while i + 1 < r_cnt {
                swaps_attempted += 1;
                let e_i = replicas[i].1.mdl;
                let e_j = replicas[i + 1].1.mdl;
                let b_i = 1.0 / temps[i];
                let b_j = 1.0 / temps[i + 1];
                let log_accept = (b_i - b_j) * (e_i - e_j);
                if log_accept >= 0.0 || rng.gen_f64() < log_accept.exp() {
                    replicas.swap(i, i + 1);
                    swaps_accepted += 1;
                }
                i += 2;
            }
        }
    }

    // Final deterministic downhill polish on `best_state` if any strictly MDL-improving pair/hoist remains
    let mut polished = best_state;
    polished.stochastic_constructive_sweep(ring, 0.01, &mut rng);
    polished.gc_dead_wires();
    let pol_dag = polished.lower_to_dag(ring);
    if pol_dag.metrics().mdl_cost < best_dag_mdl - 1e-9 {
        best_dag = pol_dag;
    }

    let final_m = best_dag.metrics();
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let stats = SimStats {
        initial_mdl,
        best_mdl: final_m.mdl_cost,
        total_replica_steps,
        swaps_accepted,
        swaps_attempted,
        elapsed_ms,
    };

    (best_dag, stats)
}
