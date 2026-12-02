//! Bilinear Complexity, Tensor-Rank Compression, and Fermat-Ring Schönhage–Strassen NTT Discovery
//! via `Sim` Coupled Parallel Tempering and Rissanen Two-Part MDL (`L(D) + L(F | D)`).
//!
//! Zero hardcoded Karatsuba, Toom, Strassen, Winograd, CRT, or NTT/FFT matrices exist anywhere in this file.
//! Every benchmark initializes strictly from the naive elementary schoolbook bilinear tensor.

use std::collections::HashMap;
use crate::rng::SplitMix64;

pub const LAMBDA_MULT: f64 = 50.0;
pub const LAMBDA_WIRE: f64 = 1.0;
pub const LAMBDA_RESIDUAL: f64 = 1000.0;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoeffDomain {
    /// Exact integers Z with ternary factors u, v, w in {-1, 0, +1}.
    TernaryInt,
    /// Binary field F_2 with factors u, v, w in {0, 1} and arithmetic mod 2.
    Gf2,
    /// Dyadic CRT integers for 4*C(x): u, v in {-1, 0, +1} and scaled 4*w in {0, +-1, +-2, +-4}
    /// (i.e. exact rational reconstruction C_k = (1/4) * sum_r w_tilde[r][k] * m_r using only bit-shifts).
    DyadicQuarterInt,
    /// Schönhage–Strassen Fermat ring Z / 17Z (F_2 = 2^4 + 1 = 17) where all coefficients u, v, w
    /// are restricted to signed powers of 2 (pure bit-shifts): {0, +-1, +-2, +-4, +-8} (mod 17).
    Fermat17Shift,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WireMetric {
    /// Standard Rissanen wire count `|u|_0 + |v|_0 + |w|_0` (1.0 bit per nonzero entry).
    RawNonzeros,
    /// Hierarchical Two-Part MDL: `2*R + p + L_CSE(U) + L_CSE(V) + L_CSE(W^T)` where shared
    /// 2-input linear/butterfly subexpressions (Paar sign/shift-canonical CSE) reduce description length.
    HierarchicalLinearCse,
}

#[inline]
pub fn mod17_signed(x: i32) -> i8 {
    let m = x.rem_euclid(17) as i8;
    if m > 8 {
        m - 17
    } else {
        m
    }
}

#[inline]
pub fn is_pow2_shift17(x: i8) -> bool {
    matches!(x, 0 | 1 | -1 | 2 | -2 | 4 | -4 | 8 | -8)
}

#[inline]
pub fn inv_mod17_shift(x: i8) -> Option<i8> {
    match x {
        1 => Some(1),
        -1 => Some(-1),
        2 => Some(-8),  // 2 * (-8) = -16 ≡ 1 (mod 17)
        -2 => Some(8),
        4 => Some(-4),  // 4 * (-4) = -16 ≡ 1 (mod 17)
        -4 => Some(4),
        8 => Some(-2),
        -8 => Some(2),
        _ => None,
    }
}

#[inline]
pub fn is_dyadic4_val(x: i8) -> bool {
    matches!(x, 0 | 1 | -1 | 2 | -2 | 4 | -4)
}

/// Target 3-way bilinear tensor: `F_k(a, b) = sum_{i=0}^{m-1} sum_{j=0}^{n-1} T[i][j][k] * a_i * b_j`
/// (with `T` scaled by 4 for `DyadicQuarterInt`, or reduced into `[-8, 8]` mod 17 for `Fermat17Shift`).
#[derive(Clone, Debug)]
pub struct BilinearProblem {
    pub name: &'static str,
    pub description: &'static str,
    pub m: usize,
    pub n: usize,
    pub p: usize,
    pub a_names: Vec<String>,
    pub b_names: Vec<String>,
    pub f_names: Vec<String>,
    /// Flat tensor `target[i * n * p + j * p + k]`.
    pub target: Vec<i8>,
    pub domain: CoeffDomain,
    pub wire_metric: WireMetric,
}

impl BilinearProblem {
    #[inline]
    pub fn idx(&self, i: usize, j: usize, k: usize) -> usize {
        (i * self.n + j) * self.p + k
    }

    pub fn trivial_initial_state(&self, max_slots: usize, split_per_output_term: bool) -> BilinearState {
        let mut u = vec![vec![0i8; self.m]; max_slots];
        let mut v = vec![vec![0i8; self.n]; max_slots];
        let mut w = vec![vec![0i8; self.p]; max_slots];
        let mut slot = 0;

        if split_per_output_term {
            for k in 0..self.p {
                for i in 0..self.m {
                    for j in 0..self.n {
                        let t = self.target[self.idx(i, j, k)];
                        if t != 0 {
                            assert!(slot < max_slots, "increase max_slots for trivial state");
                            u[slot][i] = 1;
                            v[slot][j] = 1;
                            w[slot][k] = match self.domain {
                                CoeffDomain::Gf2 => t.rem_euclid(2),
                                CoeffDomain::Fermat17Shift => mod17_signed(t as i32),
                                _ => t,
                            };
                            slot += 1;
                        }
                    }
                }
            }
        } else {
            for i in 0..self.m {
                for j in 0..self.n {
                    let mut has_any = false;
                    for k in 0..self.p {
                        if self.target[self.idx(i, j, k)] != 0 {
                            has_any = true;
                            break;
                        }
                    }
                    if has_any {
                        assert!(slot < max_slots, "increase max_slots for trivial state");
                        u[slot][i] = 1;
                        v[slot][j] = 1;
                        for k in 0..self.p {
                            let t = self.target[self.idx(i, j, k)];
                            w[slot][k] = match self.domain {
                                CoeffDomain::Gf2 => t.rem_euclid(2),
                                CoeffDomain::Fermat17Shift => mod17_signed(t as i32),
                                _ => t,
                            };
                        }
                        slot += 1;
                    }
                }
            }
        }

        let mut st = BilinearState { u, v, w };
        st.canonicalize(self.domain);
        st
    }
}

/// Candidate Two-Part MDL Bilinear Decomposition:
/// `m_r = (sum_i u[r][i] a_i) * (sum_j v[r][j] b_j)`, `F_k = sum_r w[r][k] m_r`
/// (with overall 1/4 shift on `F_k` when `domain == DyadicQuarterInt`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BilinearState {
    pub u: Vec<Vec<i8>>,
    pub v: Vec<Vec<i8>>,
    pub w: Vec<Vec<i8>>,
}

#[derive(Clone, Debug)]
pub struct LinearAddStep {
    pub out_name: String,
    pub lhs_name: String,
    pub lhs_sign: i8,
    pub rhs_name: String,
    pub rhs_sign: i8,
}

#[derive(Clone, Debug)]
pub struct LinearCseProgram {
    pub steps: Vec<LinearAddStep>,
    pub row_exprs: Vec<Option<(String, i8)>>,
}

impl BilinearState {
    pub fn max_slots(&self) -> usize {
        self.u.len()
    }

    #[inline]
    pub fn is_active(&self, r: usize) -> bool {
        self.u[r].iter().any(|&x| x != 0)
            && self.v[r].iter().any(|&x| x != 0)
            && self.w[r].iter().any(|&x| x != 0)
    }

    pub fn active_rank(&self) -> usize {
        (0..self.max_slots()).filter(|&r| self.is_active(r)).count()
    }

    pub fn raw_nnz(&self) -> (usize, usize, usize) {
        let mut nu = 0;
        let mut nv = 0;
        let mut nw = 0;
        for r in 0..self.max_slots() {
            if self.is_active(r) {
                nu += self.u[r].iter().filter(|&&x| x != 0).count();
                nv += self.v[r].iter().filter(|&&x| x != 0).count();
                nw += self.w[r].iter().filter(|&&x| x != 0).count();
            }
        }
        (nu, nv, nw)
    }

    pub fn naive_additions(&self, num_outputs: usize) -> usize {
        let mut adds = 0usize;
        for r in 0..self.max_slots() {
            if self.is_active(r) {
                let cu = self.u[r].iter().filter(|&&x| x != 0).count();
                let cv = self.v[r].iter().filter(|&&x| x != 0).count();
                adds += cu.saturating_sub(1) + cv.saturating_sub(1);
            }
        }
        for k in 0..num_outputs {
            let cw = (0..self.max_slots())
                .filter(|&r| self.is_active(r) && self.w[r][k] != 0)
                .count();
            adds += cw.saturating_sub(1);
        }
        adds
    }

    /// Canonicalize inactive slots to zero, and normalize active `u[r]` and `v[r]` to be monic
    /// (`first_nonzero == +1`), absorbing the unit/shift factor into `w[r]`.
    pub fn canonicalize(&mut self, domain: CoeffDomain) {
        for r in 0..self.max_slots() {
            match domain {
                CoeffDomain::Gf2 => {
                    for x in &mut self.u[r] {
                        *x = x.rem_euclid(2);
                    }
                    for x in &mut self.v[r] {
                        *x = x.rem_euclid(2);
                    }
                    for x in &mut self.w[r] {
                        *x = x.rem_euclid(2);
                    }
                }
                CoeffDomain::Fermat17Shift => {
                    for x in &mut self.u[r] {
                        *x = mod17_signed(*x as i32);
                    }
                    for x in &mut self.v[r] {
                        *x = mod17_signed(*x as i32);
                    }
                    for x in &mut self.w[r] {
                        *x = mod17_signed(*x as i32);
                    }
                }
                _ => {}
            }

            if !self.is_active(r) {
                self.u[r].fill(0);
                self.v[r].fill(0);
                self.w[r].fill(0);
                continue;
            }

            match domain {
                CoeffDomain::Gf2 => {}
                CoeffDomain::TernaryInt | CoeffDomain::DyadicQuarterInt => {
                    let mut flip_w = 1i8;
                    if let Some(&first_u) = self.u[r].iter().find(|&&x| x != 0) {
                        if first_u < 0 {
                            for x in &mut self.u[r] {
                                *x = -*x;
                            }
                            flip_w = -flip_w;
                        }
                    }
                    if let Some(&first_v) = self.v[r].iter().find(|&&x| x != 0) {
                        if first_v < 0 {
                            for x in &mut self.v[r] {
                                *x = -*x;
                            }
                            flip_w = -flip_w;
                        }
                    }
                    if flip_w < 0 {
                        for x in &mut self.w[r] {
                            *x = -*x;
                        }
                    }
                }
                CoeffDomain::Fermat17Shift => {
                    let mut scale_w: i32 = 1;
                    if let Some(&fu) = self.u[r].iter().find(|&&x| x != 0) {
                        let inv_u = inv_mod17_shift(fu).expect("u entry in shift group") as i32;
                        for x in &mut self.u[r] {
                            *x = mod17_signed((*x as i32) * inv_u);
                        }
                        scale_w = (scale_w * (fu as i32)).rem_euclid(17);
                    }
                    if let Some(&fv) = self.v[r].iter().find(|&&x| x != 0) {
                        let inv_v = inv_mod17_shift(fv).expect("v entry in shift group") as i32;
                        for x in &mut self.v[r] {
                            *x = mod17_signed((*x as i32) * inv_v);
                        }
                        scale_w = (scale_w * (fv as i32)).rem_euclid(17);
                    }
                    for x in &mut self.w[r] {
                        *x = mod17_signed((*x as i32) * scale_w);
                    }
                }
            }
        }
    }

    /// Compute exact L1 residual error against `prob.target`.
    pub fn residual_l1(&self, prob: &BilinearProblem) -> usize {
        let mut err = 0usize;
        for i in 0..prob.m {
            for j in 0..prob.n {
                for k in 0..prob.p {
                    let mut acc: i32 = 0;
                    for r in 0..self.max_slots() {
                        acc += (self.u[r][i] as i32)
                            * (self.v[r][j] as i32)
                            * (self.w[r][k] as i32);
                    }
                    let t = prob.target[prob.idx(i, j, k)] as i32;
                    match prob.domain {
                        CoeffDomain::Gf2 => {
                            if acc.rem_euclid(2) != t.rem_euclid(2) {
                                err += 1;
                            }
                        }
                        CoeffDomain::Fermat17Shift => {
                            let diff = mod17_signed(t - acc);
                            err += diff.unsigned_abs() as usize;
                        }
                        CoeffDomain::TernaryInt | CoeffDomain::DyadicQuarterInt => {
                            err += (t - acc).unsigned_abs() as usize;
                        }
                    }
                }
            }
        }
        err
    }

    pub fn synthesize_cse_programs(
        &self,
        prob: &BilinearProblem,
    ) -> (LinearCseProgram, LinearCseProgram, LinearCseProgram) {
        let active: Vec<usize> = (0..self.max_slots()).filter(|&r| self.is_active(r)).collect();
        let u_mat: Vec<Vec<i8>> = active.iter().map(|&r| self.u[r].clone()).collect();
        let v_mat: Vec<Vec<i8>> = active.iter().map(|&r| self.v[r].clone()).collect();
        let mut w_mat: Vec<Vec<i8>> = vec![vec![0i8; active.len()]; prob.p];
        for (ar_idx, &r) in active.iter().enumerate() {
            for k in 0..prob.p {
                w_mat[k][ar_idx] = self.w[r][k];
            }
        }
        let m_names: Vec<String> = (0..active.len()).map(|idx| format!("m{}", idx + 1)).collect();

        let uv_domain = if prob.domain == CoeffDomain::DyadicQuarterInt {
            CoeffDomain::TernaryInt
        } else {
            prob.domain
        };
        let u_prog = synthesize_linear_cse(&u_mat, &prob.a_names, "sA", uv_domain);
        let v_prog = synthesize_linear_cse(&v_mat, &prob.b_names, "sB", uv_domain);
        let w_prog = synthesize_linear_cse(&w_mat, &m_names, "sC", prob.domain);
        (u_prog, v_prog, w_prog)
    }

    pub fn cse_additions(&self, prob: &BilinearProblem) -> usize {
        let active: Vec<usize> = (0..self.max_slots()).filter(|&r| self.is_active(r)).collect();
        let u_mat: Vec<Vec<i8>> = active.iter().map(|&r| self.u[r].clone()).collect();
        let v_mat: Vec<Vec<i8>> = active.iter().map(|&r| self.v[r].clone()).collect();
        let mut w_mat: Vec<Vec<i8>> = vec![vec![0i8; active.len()]; prob.p];
        for (ar_idx, &r) in active.iter().enumerate() {
            for k in 0..prob.p {
                w_mat[k][ar_idx] = self.w[r][k];
            }
        }
        let uv_domain = if prob.domain == CoeffDomain::DyadicQuarterInt {
            CoeffDomain::TernaryInt
        } else {
            prob.domain
        };
        count_linear_cse_fast(&u_mat, uv_domain)
            + count_linear_cse_fast(&v_mat, uv_domain)
            + count_linear_cse_fast(&w_mat, prob.domain)
    }

    pub fn mdl_energy(&self, prob: &BilinearProblem) -> f64 {
        let rank = self.active_rank();
        let res = self.residual_l1(prob);
        let wire_bits = match prob.wire_metric {
            WireMetric::RawNonzeros => {
                let (nu, nv, nw) = self.raw_nnz();
                (nu + nv + nw) as f64
            }
            WireMetric::HierarchicalLinearCse => {
                let cse_adds = self.cse_additions(prob);
                let (nu, nv, nw) = self.raw_nnz();
                ((2 * rank + prob.p + cse_adds) as f64) + 0.01 * ((nu + nv + nw) as f64)
            }
        };
        LAMBDA_MULT * (rank as f64)
            + LAMBDA_WIRE * wire_bits
            + LAMBDA_RESIDUAL * (res as f64)
    }
}

/// Canonical relative ratio `(norm_s1, rel)` for a pair of entries `(s1, s2)` in a linear row so that
/// `s1 * x1 + s2 * x2 == norm_s1 * (lhs_c * x1 + rhs_c * x2)`.
#[inline]
fn canonical_pair_ratio(s1: i8, s2: i8, domain: CoeffDomain) -> Option<(i8, i8, i8)> {
    // Returns `Some((outer_scale, lhs_coeff, rhs_coeff))`
    match domain {
        CoeffDomain::Gf2 => Some((1, 1, 1)),
        CoeffDomain::TernaryInt => Some((s1, 1, s1 * s2)),
        CoeffDomain::DyadicQuarterInt => {
            // Factor out GCD power of 2 and sign of s1 so `s1*x1 + s2*x2 = outer * (l*x1 + r*x2)`
            let g = gcd_i8(s1.abs(), s2.abs());
            let outer = if s1 < 0 { -g } else { g };
            Some((outer, s1 / outer, s2 / outer))
        }
        CoeffDomain::Fermat17Shift => {
            let inv1 = inv_mod17_shift(s1)?;
            let rel = mod17_signed((inv1 as i32) * (s2 as i32));
            Some((s1, 1, rel))
        }
    }
}

#[inline]
fn gcd_i8(mut a: i8, mut b: i8) -> i8 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a.max(1)
}

pub fn count_linear_cse_fast(rows: &[Vec<i8>], domain: CoeffDomain) -> usize {
    if rows.is_empty() || rows[0].is_empty() {
        return 0;
    }
    let mut cur_rows: Vec<Vec<(usize, i8)>> = rows
        .iter()
        .map(|r| {
            r.iter()
                .enumerate()
                .filter_map(|(c, &v)| if v != 0 { Some((c, v)) } else { None })
                .collect()
        })
        .collect();
    let mut next_col = rows[0].len();
    let mut adds = 0usize;

    loop {
        let mut freq: HashMap<(usize, usize, i8, i8), usize> = HashMap::new();
        for r in &cur_rows {
            if r.len() < 2 {
                continue;
            }
            for a in 0..r.len() {
                for b in (a + 1)..r.len() {
                    let (c1, s1) = r[a];
                    let (c2, s2) = r[b];
                    if let Some((_, lc, rc)) = canonical_pair_ratio(s1, s2, domain) {
                        *freq.entry((c1, c2, lc, rc)).or_insert(0) += 1;
                    }
                }
            }
        }
        let best = freq
            .into_iter()
            .filter(|&(_, count)| count >= 2)
            .max_by_key(|&(key, count)| (count, std::cmp::Reverse(key)));

        let Some(((c1, c2, lc, rc), _)) = best else {
            break;
        };

        let new_col = next_col;
        next_col += 1;
        adds += 1;

        for r in &mut cur_rows {
            let pos1 = r.iter().position(|&(c, _)| c == c1);
            let pos2 = r.iter().position(|&(c, _)| c == c2);
            if let (Some(p1), Some(p2)) = (pos1, pos2) {
                let s1 = r[p1].1;
                let s2 = r[p2].1;
                if let Some((outer, mlc, mrc)) = canonical_pair_ratio(s1, s2, domain) {
                    if mlc == lc && mrc == rc {
                        let hi = p1.max(p2);
                        let lo = p1.min(p2);
                        r.remove(hi);
                        r.remove(lo);
                        r.push((new_col, outer));
                    }
                }
            }
        }
    }

    for r in &cur_rows {
        adds += r.len().saturating_sub(1);
    }
    adds
}

pub fn synthesize_linear_cse(
    rows: &[Vec<i8>],
    in_names: &[String],
    prefix: &str,
    domain: CoeffDomain,
) -> LinearCseProgram {
    let mut wire_names: Vec<String> = in_names.to_vec();
    let mut steps: Vec<LinearAddStep> = Vec::new();
    if rows.is_empty() {
        return LinearCseProgram {
            steps,
            row_exprs: Vec::new(),
        };
    }

    let mut cur_rows: Vec<Vec<(usize, i8)>> = rows
        .iter()
        .map(|r| {
            r.iter()
                .enumerate()
                .filter_map(|(c, &v)| if v != 0 { Some((c, v)) } else { None })
                .collect()
        })
        .collect();

    loop {
        let mut freq: HashMap<(usize, usize, i8, i8), usize> = HashMap::new();
        for r in &cur_rows {
            if r.len() < 2 {
                continue;
            }
            for a in 0..r.len() {
                for b in (a + 1)..r.len() {
                    let (c1, s1) = r[a];
                    let (c2, s2) = r[b];
                    if let Some((_, lc, rc)) = canonical_pair_ratio(s1, s2, domain) {
                        *freq.entry((c1, c2, lc, rc)).or_insert(0) += 1;
                    }
                }
            }
        }
        let best = freq
            .into_iter()
            .filter(|&(_, count)| count >= 2)
            .max_by_key(|&(key, count)| (count, std::cmp::Reverse(key)));

        let Some(((c1, c2, lc, rc), _)) = best else {
            break;
        };

        let new_col = wire_names.len();
        let out_name = format!("{}{}", prefix, steps.len() + 1);
        steps.push(LinearAddStep {
            out_name: out_name.clone(),
            lhs_name: wire_names[c1].clone(),
            lhs_sign: lc,
            rhs_name: wire_names[c2].clone(),
            rhs_sign: rc,
        });
        wire_names.push(out_name);

        for r in &mut cur_rows {
            let pos1 = r.iter().position(|&(c, _)| c == c1);
            let pos2 = r.iter().position(|&(c, _)| c == c2);
            if let (Some(p1), Some(p2)) = (pos1, pos2) {
                let s1 = r[p1].1;
                let s2 = r[p2].1;
                if let Some((outer, mlc, mrc)) = canonical_pair_ratio(s1, s2, domain) {
                    if mlc == lc && mrc == rc {
                        let hi = p1.max(p2);
                        let lo = p1.min(p2);
                        r.remove(hi);
                        r.remove(lo);
                        r.push((new_col, outer));
                    }
                }
            }
        }
    }

    let mut row_exprs = Vec::with_capacity(cur_rows.len());
    for r in &mut cur_rows {
        if r.is_empty() {
            row_exprs.push(None);
            continue;
        }
        while r.len() >= 2 {
            let (c1, s1) = r.remove(0);
            let (c2, s2) = r.remove(0);
            let new_col = wire_names.len();
            let out_name = format!("{}{}", prefix, steps.len() + 1);
            steps.push(LinearAddStep {
                out_name: out_name.clone(),
                lhs_name: wire_names[c1].clone(),
                lhs_sign: s1,
                rhs_name: wire_names[c2].clone(),
                rhs_sign: if domain == CoeffDomain::Gf2 { 1 } else { s2 },
            });
            wire_names.push(out_name);
            r.insert(0, (new_col, 1));
        }
        let (final_col, final_sign) = r[0];
        row_exprs.push(Some((wire_names[final_col].clone(), final_sign)));
    }

    LinearCseProgram { steps, row_exprs }
}

// ============================================================================
// General Bilinear Tensor Proposal Moves for `Sim` Parallel Tempering
// ============================================================================

#[inline]
fn valid_vec_axis(v: &[i8], domain: CoeffDomain, is_w: bool) -> bool {
    match domain {
        CoeffDomain::Gf2 => true,
        CoeffDomain::TernaryInt => v.iter().all(|&x| (-1..=1).contains(&x)),
        CoeffDomain::DyadicQuarterInt => {
            if is_w {
                v.iter().all(|&x| is_dyadic4_val(x))
            } else {
                v.iter().all(|&x| (-1..=1).contains(&x))
            }
        }
        CoeffDomain::Fermat17Shift => v.iter().all(|&x| is_pow2_shift17(x)),
    }
}

#[inline]
fn combine_vecs_axis(a: &[i8], b: &[i8], b_scale: i8, domain: CoeffDomain, is_w: bool) -> Option<Vec<i8>> {
    let mut out = Vec::with_capacity(a.len());
    for idx in 0..a.len() {
        let val = match domain {
            CoeffDomain::Gf2 => (a[idx] + b_scale * b[idx]).rem_euclid(2),
            CoeffDomain::Fermat17Shift => {
                mod17_signed((a[idx] as i32) + (b_scale as i32) * (b[idx] as i32))
            }
            CoeffDomain::TernaryInt | CoeffDomain::DyadicQuarterInt => {
                let raw = (a[idx] as i32) + (b_scale as i32) * (b[idx] as i32);
                if !(-16..=16).contains(&raw) {
                    return None;
                }
                raw as i8
            }
        };
        out.push(val);
    }
    if valid_vec_axis(&out, domain, is_w) {
        Some(out)
    } else {
        None
    }
}

#[inline]
fn half_combine_vecs_axis(
    a: &[i8],
    b: &[i8],
    b_scale: i8,
    domain: CoeffDomain,
    is_w: bool,
) -> Option<Vec<i8>> {
    let mut out = Vec::with_capacity(a.len());
    for idx in 0..a.len() {
        let val = match domain {
            CoeffDomain::Gf2 => return None,
            CoeffDomain::Fermat17Shift => {
                // 1/2 ≡ -8 (mod 17)
                let sum = (a[idx] as i32) + (b_scale as i32) * (b[idx] as i32);
                mod17_signed(-8 * sum)
            }
            CoeffDomain::TernaryInt | CoeffDomain::DyadicQuarterInt => {
                let sum = (a[idx] as i32) + (b_scale as i32) * (b[idx] as i32);
                if sum % 2 != 0 {
                    return None;
                }
                let h = sum / 2;
                if !(-16..=16).contains(&h) {
                    return None;
                }
                h as i8
            }
        };
        out.push(val);
    }
    if valid_vec_axis(&out, domain, is_w) {
        Some(out)
    } else {
        None
    }
}

/// Returns `Some(g)` iff `b == g * a` for an invertible shift `g` in `domain`.
/// (`g in {1}` for GF2, `{-1, +1}` for Ternary/Dyadic, `{+-1, +-2, +-4, +-8}` for Fermat17Shift).
#[inline]
fn ratio_b_over_a(a: &[i8], b: &[i8], domain: CoeffDomain) -> Option<i8> {
    if a == b {
        return Some(1);
    }
    match domain {
        CoeffDomain::Gf2 => None,
        CoeffDomain::TernaryInt | CoeffDomain::DyadicQuarterInt => {
            if a.iter().zip(b.iter()).all(|(&x, &y)| y == -x) {
                Some(-1)
            } else {
                None
            }
        }
        CoeffDomain::Fermat17Shift => {
            let pos = a.iter().position(|&x| x != 0)?;
            let b_pos = b[pos];
            if b_pos == 0 {
                return None;
            }
            let inv_a = inv_mod17_shift(a[pos])?;
            let g = mod17_signed((b_pos as i32) * (inv_a as i32));
            if !is_pow2_shift17(g) || g == 0 {
                return None;
            }
            for i in 0..a.len() {
                if mod17_signed((g as i32) * (a[i] as i32)) != b[i] {
                    return None;
                }
            }
            Some(g)
        }
    }
}

#[inline]
fn invert_shift(g: i8, domain: CoeffDomain) -> Option<i8> {
    match domain {
        CoeffDomain::Gf2 => Some(1),
        CoeffDomain::TernaryInt | CoeffDomain::DyadicQuarterInt => match g {
            1 => Some(1),
            -1 => Some(-1),
            _ => None,
        },
        CoeffDomain::Fermat17Shift => inv_mod17_shift(g),
    }
}

/// Returns `Some(g)` iff `b == g * a` for a shift `g` (`{+-1, +-2, +-4}` in DyadicQuarterInt on `w`).
#[inline]
fn ratio_dyadic_w(a: &[i8], b: &[i8]) -> Option<i8> {
    for g in [1i8, -1, 2, -2, 4, -4] {
        if a.iter().zip(b.iter()).all(|(&x, &y)| (y as i32) == (g as i32) * (x as i32)) {
            return Some(g);
        }
    }
    None
}

/// Opportunistically merge any pair of slots sharing 2 factors up to invertible/dyadic shift (`R -> R - 1`).
pub fn try_exact_merges(st: &mut BilinearState, domain: CoeffDomain) -> bool {
    let slots = st.max_slots();
    let mut changed = false;
    loop {
        let mut merged_pair = false;
        'outer: for r1 in 0..slots {
            if !st.is_active(r1) {
                continue;
            }
            for r2 in (r1 + 1)..slots {
                if !st.is_active(r2) {
                    continue;
                }
                let gu = ratio_b_over_a(&st.u[r1], &st.u[r2], domain);
                let gv = ratio_b_over_a(&st.v[r1], &st.v[r2], domain);
                let gw = if domain == CoeffDomain::DyadicQuarterInt {
                    ratio_dyadic_w(&st.w[r1], &st.w[r2])
                } else {
                    ratio_b_over_a(&st.w[r1], &st.w[r2], domain)
                };
                let gw_rev = if domain == CoeffDomain::DyadicQuarterInt {
                    ratio_dyadic_w(&st.w[r2], &st.w[r1])
                } else {
                    None
                };

                if let (Some(su), Some(sv)) = (gu, gv) {
                    let scale = if domain == CoeffDomain::Fermat17Shift {
                        mod17_signed((su as i32) * (sv as i32))
                    } else {
                        su * sv
                    };
                    if let Some(nw) = combine_vecs_axis(&st.w[r1], &st.w[r2], scale, domain, true) {
                        st.w[r1] = nw;
                        st.u[r2].fill(0);
                        st.v[r2].fill(0);
                        st.w[r2].fill(0);
                        st.canonicalize(domain);
                        merged_pair = true;
                        changed = true;
                        break 'outer;
                    }
                }
                if let (Some(su), Some(sw)) = (gu, gw) {
                    let scale = if domain == CoeffDomain::Fermat17Shift {
                        mod17_signed((su as i32) * (sw as i32))
                    } else {
                        su * sw
                    };
                    if let Some(nv) = combine_vecs_axis(&st.v[r1], &st.v[r2], scale, domain, false) {
                        st.v[r1] = nv;
                        st.u[r2].fill(0);
                        st.v[r2].fill(0);
                        st.w[r2].fill(0);
                        st.canonicalize(domain);
                        merged_pair = true;
                        changed = true;
                        break 'outer;
                    }
                }
                if let (Some(su), Some(sw_r)) = (gu, gw_rev) {
                    if let Some(nv) = combine_vecs_axis(&st.v[r2], &st.v[r1], su * sw_r, domain, false) {
                        st.v[r1] = nv;
                        st.w[r1] = st.w[r2].clone();
                        st.u[r2].fill(0);
                        st.v[r2].fill(0);
                        st.w[r2].fill(0);
                        st.canonicalize(domain);
                        merged_pair = true;
                        changed = true;
                        break 'outer;
                    }
                }
                if let (Some(sv), Some(sw)) = (gv, gw) {
                    let scale = if domain == CoeffDomain::Fermat17Shift {
                        mod17_signed((sv as i32) * (sw as i32))
                    } else {
                        sv * sw
                    };
                    if let Some(nu) = combine_vecs_axis(&st.u[r1], &st.u[r2], scale, domain, false) {
                        st.u[r1] = nu;
                        st.u[r2].fill(0);
                        st.v[r2].fill(0);
                        st.w[r2].fill(0);
                        st.canonicalize(domain);
                        merged_pair = true;
                        changed = true;
                        break 'outer;
                    }
                }
                if let (Some(sv), Some(sw_r)) = (gv, gw_rev) {
                    if let Some(nu) = combine_vecs_axis(&st.u[r2], &st.u[r1], sv * sw_r, domain, false) {
                        st.u[r1] = nu;
                        st.w[r1] = st.w[r2].clone();
                        st.u[r2].fill(0);
                        st.v[r2].fill(0);
                        st.w[r2].fill(0);
                        st.canonicalize(domain);
                        merged_pair = true;
                        changed = true;
                        break 'outer;
                    }
                }
            }
        }
        if !merged_pair {
            break;
        }
    }
    changed
}

fn propose_bilinear_move(
    st: &BilinearState,
    prob: &BilinearProblem,
    beta: f64,
    rng: &mut SplitMix64,
) -> Option<BilinearState> {
    let domain = prob.domain;
    let roll = rng.gen_usize(100);

    // Keep exact legacy move probabilities for TernaryInt & Gf2 so Part 2 benchmarks are 100% unchanged!
    if matches!(domain, CoeffDomain::TernaryInt | CoeffDomain::Gf2) {
        if roll < 78 {
            propose_flip_shear(st, domain, rng)
        } else if roll < 92 {
            propose_rank1_split(st, domain, rng)
        } else {
            propose_gibbs_block(st, prob, beta, rng)
        }
    } else {
        // DyadicQuarterInt & Fermat17Shift: include symmetric 1-step dyadic/butterfly rotation!
        if roll < 45 {
            propose_flip_shear(st, domain, rng)
        } else if roll < 82 {
            propose_butterfly_tunnel(st, domain, rng)
        } else if roll < 93 {
            propose_rank1_split(st, domain, rng)
        } else {
            propose_gibbs_block(st, prob, beta, rng)
        }
    }
}

fn sample_shift_scalar(domain: CoeffDomain, rng: &mut SplitMix64) -> i8 {
    match domain {
        CoeffDomain::Gf2 => 1,
        CoeffDomain::TernaryInt | CoeffDomain::DyadicQuarterInt => {
            if rng.gen_bool(0.5) { 1 } else { -1 }
        }
        CoeffDomain::Fermat17Shift => {
            const SHIFTS: [i8; 8] = [1, -1, 2, -2, 4, -4, 8, -8];
            SHIFTS[rng.gen_usize(8)]
        }
    }
}

fn propose_flip_shear(
    st: &BilinearState,
    domain: CoeffDomain,
    rng: &mut SplitMix64,
) -> Option<BilinearState> {
    let slots = st.max_slots();
    // `(r1, r2, axis, ratio_r2_over_r1)`
    let mut cands: Vec<(usize, usize, u8, i8)> = Vec::new();
    for r1 in 0..slots {
        if !st.is_active(r1) {
            continue;
        }
        for r2 in (r1 + 1)..slots {
            if !st.is_active(r2) {
                continue;
            }
            if let Some(gu) = ratio_b_over_a(&st.u[r1], &st.u[r2], domain) {
                cands.push((r1, r2, 0, gu));
            }
            if let Some(gv) = ratio_b_over_a(&st.v[r1], &st.v[r2], domain) {
                cands.push((r1, r2, 1, gv));
            }
            if let Some(gw) = ratio_b_over_a(&st.w[r1], &st.w[r2], domain) {
                cands.push((r1, r2, 2, gw));
            }
        }
    }
    if cands.is_empty() {
        return None;
    }

    for _ in 0..6 {
        let &(mut r1, mut r2, axis, mut g_ratio) = &cands[rng.gen_usize(cands.len())];
        if rng.gen_bool(0.5) {
            std::mem::swap(&mut r1, &mut r2);
            g_ratio = invert_shift(g_ratio, domain).unwrap_or(g_ratio);
        }
        let s = sample_shift_scalar(domain, rng);
        let swap_roles = rng.gen_bool(0.5);
        let g_inv = invert_shift(g_ratio, domain)?;

        let neg_s_ginv = if domain == CoeffDomain::Fermat17Shift {
            mod17_signed(-(s as i32) * (g_inv as i32))
        } else {
            -s * g_inv
        };

        let mut next = st.clone();
        // Exact identity when `factor[r2] == g_ratio * factor[r1]`:
        // `A_1 (x) B_1 + g_ratio * A_2 (x) B_2 = (A_1 + s*A_2) (x) B_1 + g_ratio * A_2 (x) (B_2 - s * g_inv * B_1)`
        let ok = match axis {
            0 => {
                if !swap_roles {
                    if let (Some(nv1), Some(nw2)) = (
                        combine_vecs_axis(&st.v[r1], &st.v[r2], s, domain, false),
                        combine_vecs_axis(&st.w[r2], &st.w[r1], neg_s_ginv, domain, true),
                    ) {
                        next.v[r1] = nv1;
                        next.w[r2] = nw2;
                        true
                    } else {
                        false
                    }
                } else if let (Some(nw1), Some(nv2)) = (
                    combine_vecs_axis(&st.w[r1], &st.w[r2], s, domain, true),
                    combine_vecs_axis(&st.v[r2], &st.v[r1], neg_s_ginv, domain, false),
                ) {
                    next.w[r1] = nw1;
                    next.v[r2] = nv2;
                    true
                } else {
                    false
                }
            }
            1 => {
                if !swap_roles {
                    if let (Some(nu1), Some(nw2)) = (
                        combine_vecs_axis(&st.u[r1], &st.u[r2], s, domain, false),
                        combine_vecs_axis(&st.w[r2], &st.w[r1], neg_s_ginv, domain, true),
                    ) {
                        next.u[r1] = nu1;
                        next.w[r2] = nw2;
                        true
                    } else {
                        false
                    }
                } else if let (Some(nw1), Some(nu2)) = (
                    combine_vecs_axis(&st.w[r1], &st.w[r2], s, domain, true),
                    combine_vecs_axis(&st.u[r2], &st.u[r1], neg_s_ginv, domain, false),
                ) {
                    next.w[r1] = nw1;
                    next.u[r2] = nu2;
                    true
                } else {
                    false
                }
            }
            _ => {
                if !swap_roles {
                    if let (Some(nu1), Some(nv2)) = (
                        combine_vecs_axis(&st.u[r1], &st.u[r2], s, domain, false),
                        combine_vecs_axis(&st.v[r2], &st.v[r1], neg_s_ginv, domain, false),
                    ) {
                        next.u[r1] = nu1;
                        next.v[r2] = nv2;
                        true
                    } else {
                        false
                    }
                } else if let (Some(nv1), Some(nu2)) = (
                    combine_vecs_axis(&st.v[r1], &st.v[r2], s, domain, false),
                    combine_vecs_axis(&st.u[r2], &st.u[r1], neg_s_ginv, domain, false),
                ) {
                    next.v[r1] = nv1;
                    next.u[r2] = nu2;
                    true
                } else {
                    false
                }
            }
        };

        if ok {
            next.canonicalize(domain);
            try_exact_merges(&mut next, domain);
            if &next != st {
                return Some(next);
            }
        }
    }
    None
}

/// Exact 1-Step Symmetric Butterfly Rotation on two slots sharing 1 factor:
/// `A_1 (x) B_1 + g * A_2 (x) B_2 = (A_1 + s*A_2) (x) ((B_1 + s^{-1}*g*B_2)/2) + (A_1 - s*A_2) (x) ((B_1 - s^{-1}*g*B_2)/2)`.
fn propose_butterfly_tunnel(
    st: &BilinearState,
    domain: CoeffDomain,
    rng: &mut SplitMix64,
) -> Option<BilinearState> {
    let slots = st.max_slots();
    let mut cands: Vec<(usize, usize, u8, i8)> = Vec::new();
    for r1 in 0..slots {
        if !st.is_active(r1) {
            continue;
        }
        for r2 in (r1 + 1)..slots {
            if !st.is_active(r2) {
                continue;
            }
            if let Some(gu) = ratio_b_over_a(&st.u[r1], &st.u[r2], domain) {
                cands.push((r1, r2, 0, gu));
            }
            if let Some(gv) = ratio_b_over_a(&st.v[r1], &st.v[r2], domain) {
                cands.push((r1, r2, 1, gv));
            }
            if let Some(gw) = ratio_b_over_a(&st.w[r1], &st.w[r2], domain) {
                cands.push((r1, r2, 2, gw));
            }
        }
    }
    if cands.is_empty() {
        return None;
    }

    for _ in 0..8 {
        let &(r1, r2, axis, g_ratio) = &cands[rng.gen_usize(cands.len())];
        let s = sample_shift_scalar(domain, rng);
        let s_inv = invert_shift(s, domain)?;

        // Collect `(r1, r2)` plus (with 75% prob) all disjoint pairs sharing the same 2D factor subspace
        // so a 2D change-of-basis rotates the entire subspace coherently across the tensor!
        let coherent_subspace = rng.gen_bool(0.75);
        let mut pairs_to_rotate: Vec<(usize, usize, i8)> = vec![(r1, r2, g_ratio)];
        let mut used_slots = vec![false; slots];
        used_slots[r1] = true;
        used_slots[r2] = true;

        if coherent_subspace {
            for a in 0..slots {
                if used_slots[a] || !st.is_active(a) {
                    continue;
                }
                for b in 0..slots {
                    if a == b || used_slots[b] || !st.is_active(b) {
                        continue;
                    }
                    let matched = match axis {
                        0 => {
                            if let Some(gu) = ratio_b_over_a(&st.u[a], &st.u[b], domain) {
                                ratio_b_over_a(&st.v[r1], &st.v[a], domain) == Some(1)
                                    && ratio_b_over_a(&st.v[r2], &st.v[b], domain) == Some(1)
                                    && {
                                        pairs_to_rotate.push((a, b, gu));
                                        true
                                    }
                            } else {
                                false
                            }
                        }
                        1 => {
                            if let Some(gv) = ratio_b_over_a(&st.v[a], &st.v[b], domain) {
                                ratio_b_over_a(&st.u[r1], &st.u[a], domain) == Some(1)
                                    && ratio_b_over_a(&st.u[r2], &st.u[b], domain) == Some(1)
                                    && {
                                        pairs_to_rotate.push((a, b, gv));
                                        true
                                    }
                            } else {
                                false
                            }
                        }
                        _ => {
                            if let Some(gw) = ratio_b_over_a(&st.w[a], &st.w[b], domain) {
                                ratio_b_over_a(&st.u[r1], &st.u[a], domain) == Some(1)
                                    && ratio_b_over_a(&st.u[r2], &st.u[b], domain) == Some(1)
                                    && {
                                        pairs_to_rotate.push((a, b, gw));
                                        true
                                    }
                            } else {
                                false
                            }
                        }
                    };
                    if matched {
                        used_slots[a] = true;
                        used_slots[b] = true;
                        break;
                    }
                }
            }
        }

        let mut next = st.clone();
        let mut any_rotated = false;
        for (pa, pb, pg) in pairs_to_rotate {
            let sinv_g = if domain == CoeffDomain::Fermat17Shift {
                mod17_signed((s_inv as i32) * (pg as i32))
            } else {
                s_inv * pg
            };
            match axis {
                0 => {
                    if let (Some(nv1), Some(nv2), Some(nw1), Some(nw2)) = (
                        combine_vecs_axis(&next.v[pa], &next.v[pb], s, domain, false),
                        combine_vecs_axis(&next.v[pa], &next.v[pb], -s, domain, false),
                        half_combine_vecs_axis(&next.w[pa], &next.w[pb], sinv_g, domain, true),
                        half_combine_vecs_axis(&next.w[pa], &next.w[pb], -sinv_g, domain, true),
                    ) {
                        next.u[pb] = next.u[pa].clone();
                        next.v[pa] = nv1;
                        next.v[pb] = nv2;
                        next.w[pa] = nw1;
                        next.w[pb] = nw2;
                        any_rotated = true;
                    }
                }
                1 => {
                    if let (Some(nu1), Some(nu2), Some(nw1), Some(nw2)) = (
                        combine_vecs_axis(&next.u[pa], &next.u[pb], s, domain, false),
                        combine_vecs_axis(&next.u[pa], &next.u[pb], -s, domain, false),
                        half_combine_vecs_axis(&next.w[pa], &next.w[pb], sinv_g, domain, true),
                        half_combine_vecs_axis(&next.w[pa], &next.w[pb], -sinv_g, domain, true),
                    ) {
                        next.v[pb] = next.v[pa].clone();
                        next.u[pa] = nu1;
                        next.u[pb] = nu2;
                        next.w[pa] = nw1;
                        next.w[pb] = nw2;
                        any_rotated = true;
                    }
                }
                _ => {
                    if let (Some(nu1), Some(nu2), Some(nv1), Some(nv2)) = (
                        combine_vecs_axis(&next.u[pa], &next.u[pb], s, domain, false),
                        combine_vecs_axis(&next.u[pa], &next.u[pb], -s, domain, false),
                        half_combine_vecs_axis(&next.v[pa], &next.v[pb], sinv_g, domain, false),
                        half_combine_vecs_axis(&next.v[pa], &next.v[pb], -sinv_g, domain, false),
                    ) {
                        next.w[pb] = next.w[pa].clone();
                        next.u[pa] = nu1;
                        next.u[pb] = nu2;
                        next.v[pa] = nv1;
                        next.v[pb] = nv2;
                        any_rotated = true;
                    }
                }
            }
        }

        if any_rotated {
            next.canonicalize(domain);
            try_exact_merges(&mut next, domain);
            if &next != st {
                return Some(next);
            }
        }
    }
    None
}

fn propose_rank1_split(
    st: &BilinearState,
    domain: CoeffDomain,
    rng: &mut SplitMix64,
) -> Option<BilinearState> {
    let free_slot = (0..st.max_slots()).find(|&r| !st.is_active(r))?;
    let mut splittable: Vec<(usize, u8)> = Vec::new();
    for r in 0..st.max_slots() {
        if !st.is_active(r) {
            continue;
        }
        if st.u[r].iter().filter(|&&x| x != 0).count() >= 2 {
            splittable.push((r, 0));
        }
        if st.v[r].iter().filter(|&&x| x != 0).count() >= 2 {
            splittable.push((r, 1));
        }
        if st.w[r].iter().filter(|&&x| x != 0).count() >= 2 {
            splittable.push((r, 2));
        }
    }
    if splittable.is_empty() {
        return None;
    }
    let (r, axis) = splittable[rng.gen_usize(splittable.len())];
    let vec_ref = match axis {
        0 => &st.u[r],
        1 => &st.v[r],
        _ => &st.w[r],
    };
    let nz_pos: Vec<usize> = vec_ref
        .iter()
        .enumerate()
        .filter_map(|(i, &x)| if x != 0 { Some(i) } else { None })
        .collect();
    let pick = nz_pos[rng.gen_usize(nz_pos.len())];

    let mut part1 = vec![0i8; vec_ref.len()];
    part1[pick] = vec_ref[pick];
    let mut part2 = vec_ref.clone();
    part2[pick] = 0;
    let is_w = axis == 2;
    if !valid_vec_axis(&part1, domain, is_w) || !valid_vec_axis(&part2, domain, is_w) {
        return None;
    }

    let mut next = st.clone();
    next.u[free_slot] = st.u[r].clone();
    next.v[free_slot] = st.v[r].clone();
    next.w[free_slot] = st.w[r].clone();
    match axis {
        0 => {
            next.u[r] = part1;
            next.u[free_slot] = part2;
        }
        1 => {
            next.v[r] = part1;
            next.v[free_slot] = part2;
        }
        _ => {
            next.w[r] = part1;
            next.w[free_slot] = part2;
        }
    }
    next.canonicalize(domain);
    if matches!(domain, CoeffDomain::DyadicQuarterInt | CoeffDomain::Fermat17Shift) && rng.gen_bool(0.5) {
        if let Some(bf) = propose_butterfly_tunnel(&next, domain, rng) {
            return Some(bf);
        }
    }
    if let Some(flipped) = propose_flip_shear(&next, domain, rng) {
        Some(flipped)
    } else {
        Some(next)
    }
}

fn propose_gibbs_block(
    st: &BilinearState,
    prob: &BilinearProblem,
    beta: f64,
    rng: &mut SplitMix64,
) -> Option<BilinearState> {
    let mut next = st.clone();
    let r = rng.gen_usize(next.max_slots());
    let domain = prob.domain;

    if !next.is_active(r) {
        let i0 = rng.gen_usize(prob.m);
        let j0 = rng.gen_usize(prob.n);
        next.u[r][i0] = 1;
        next.v[r][j0] = 1;
    }

    let mut rem = vec![0i32; prob.m * prob.n * prob.p];
    for i in 0..prob.m {
        for j in 0..prob.n {
            for k in 0..prob.p {
                let mut acc = 0i32;
                for q in 0..next.max_slots() {
                    if q != r {
                        acc += (next.u[q][i] as i32) * (next.v[q][j] as i32) * (next.w[q][k] as i32);
                    }
                }
                rem[prob.idx(i, j, k)] = (prob.target[prob.idx(i, j, k)] as i32) - acc;
            }
        }
    }

    let axis = rng.gen_usize(3);
    let choices: &[i8] = match (domain, axis == 2) {
        (CoeffDomain::Gf2, _) => &[0, 1],
        (CoeffDomain::TernaryInt, _) | (CoeffDomain::DyadicQuarterInt, false) => &[-1, 0, 1],
        (CoeffDomain::DyadicQuarterInt, true) => &[-4, -2, -1, 0, 1, 2, 4],
        (CoeffDomain::Fermat17Shift, _) => &[-8, -4, -2, -1, 0, 1, 2, 4, 8],
    };

    let cell_err = |e: i32| -> usize {
        match domain {
            CoeffDomain::Gf2 => usize::from(e.rem_euclid(2) != 0),
            CoeffDomain::Fermat17Shift => mod17_signed(e).unsigned_abs() as usize,
            _ => e.unsigned_abs() as usize,
        }
    };

    let mut energies = [0.0f64; 9];
    match axis {
        0 => {
            for i in 0..prob.m {
                for (c_idx, &val) in choices.iter().enumerate() {
                    let mut err = 0usize;
                    for j in 0..prob.n {
                        for k in 0..prob.p {
                            let e = rem[prob.idx(i, j, k)]
                                - (val as i32) * (next.v[r][j] as i32) * (next.w[r][k] as i32);
                            err += cell_err(e);
                        }
                    }
                    energies[c_idx] =
                        LAMBDA_RESIDUAL * (err as f64) + if val != 0 { LAMBDA_WIRE } else { 0.0 };
                }
                next.u[r][i] = sample_boltzmann(choices, &energies[..choices.len()], beta, rng);
            }
        }
        1 => {
            for j in 0..prob.n {
                for (c_idx, &val) in choices.iter().enumerate() {
                    let mut err = 0usize;
                    for i in 0..prob.m {
                        for k in 0..prob.p {
                            let e = rem[prob.idx(i, j, k)]
                                - (next.u[r][i] as i32) * (val as i32) * (next.w[r][k] as i32);
                            err += cell_err(e);
                        }
                    }
                    energies[c_idx] =
                        LAMBDA_RESIDUAL * (err as f64) + if val != 0 { LAMBDA_WIRE } else { 0.0 };
                }
                next.v[r][j] = sample_boltzmann(choices, &energies[..choices.len()], beta, rng);
            }
        }
        _ => {
            for k in 0..prob.p {
                for (c_idx, &val) in choices.iter().enumerate() {
                    let mut err = 0usize;
                    for i in 0..prob.m {
                        for j in 0..prob.n {
                            let e = rem[prob.idx(i, j, k)]
                                - (next.u[r][i] as i32) * (next.v[r][j] as i32) * (val as i32);
                            err += cell_err(e);
                        }
                    }
                    energies[c_idx] =
                        LAMBDA_RESIDUAL * (err as f64) + if val != 0 { LAMBDA_WIRE } else { 0.0 };
                }
                next.w[r][k] = sample_boltzmann(choices, &energies[..choices.len()], beta, rng);
            }
        }
    }

    next.canonicalize(domain);
    try_exact_merges(&mut next, domain);
    if &next == st {
        None
    } else {
        Some(next)
    }
}

fn sample_boltzmann(choices: &[i8], energies: &[f64], beta: f64, rng: &mut SplitMix64) -> i8 {
    let min_e = energies.iter().copied().fold(f64::INFINITY, f64::min);
    let mut weights = [0.0f64; 9];
    let mut sum = 0.0;
    for (i, &e) in energies.iter().enumerate() {
        let w = (-beta * (e - min_e)).exp();
        weights[i] = w;
        sum += w;
    }
    let u = rng.gen_f64() * sum;
    let mut acc = 0.0;
    for (i, &c) in choices.iter().enumerate() {
        acc += weights[i];
        if u <= acc {
            return c;
        }
    }
    choices[choices.len() - 1]
}

#[derive(Clone)]
struct BilinearReplica {
    state: BilinearState,
    energy: f64,
    beta: f64,
}

pub fn optimize_bilinear_parallel_tempering(
    prob: &BilinearProblem,
    split_per_output_term: bool,
    num_replicas: usize,
    steps_per_replica: usize,
    seed: u64,
) -> (BilinearState, BilinearState) {
    let tmp_count = {
        let mut cnt = 0;
        if split_per_output_term {
            for &x in &prob.target {
                if x != 0 {
                    cnt += 1;
                }
            }
        } else {
            for i in 0..prob.m {
                for j in 0..prob.n {
                    if (0..prob.p).any(|k| prob.target[prob.idx(i, j, k)] != 0) {
                        cnt += 1;
                    }
                }
            }
        }
        cnt
    };
    let max_slots = tmp_count + 1;
    let init_state = prob.trivial_initial_state(max_slots, split_per_output_term);
    let init_energy = init_state.mdl_energy(prob);

    let mut best_exact = init_state.clone();
    let mut best_exact_energy = init_energy;

    let t_min = 0.15_f64;
    let t_max = 45.0_f64;
    let mut replicas = Vec::with_capacity(num_replicas);
    for r in 0..num_replicas {
        let frac = if num_replicas > 1 {
            (r as f64) / ((num_replicas - 1) as f64)
        } else {
            0.0
        };
        let temp = t_min * (t_max / t_min).powf(frac);
        replicas.push(BilinearReplica {
            state: init_state.clone(),
            energy: init_energy,
            beta: 1.0 / temp,
        });
    }

    let mut rng = SplitMix64::new(seed);
    let num_restarts = if steps_per_replica >= 16_000 { 3 } else { 1 };
    let steps_per_run = steps_per_replica / num_restarts;

    for run_idx in 0..num_restarts {
        if run_idx > 0 {
            for r in 0..num_replicas {
                replicas[r].state = init_state.clone();
                replicas[r].energy = init_energy;
            }
        }
        for step in 0..steps_per_run {
            for r in 0..num_replicas {
                let beta = replicas[r].beta;
                if let Some(cand) = propose_bilinear_move(&replicas[r].state, prob, beta, &mut rng) {
                    let cand_e = cand.mdl_energy(prob);
                    let de = cand_e - replicas[r].energy;
                    if de <= 0.0 || rng.gen_f64() < (-beta * de).exp() {
                        replicas[r].state = cand;
                        replicas[r].energy = cand_e;
                        if cand_e < best_exact_energy - 1e-12 && replicas[r].state.residual_l1(prob) == 0 {
                            best_exact = replicas[r].state.clone();
                            best_exact_energy = cand_e;
                        }
                    }
                }
            }

            if step % 4 == 0 && num_replicas >= 2 {
                let parity = (step / 4) % 2;
                let mut i = parity;
                while i + 1 < num_replicas {
                    let log_acc = (replicas[i].beta - replicas[i + 1].beta)
                        * (replicas[i].energy - replicas[i + 1].energy);
                    if log_acc >= 0.0 || rng.gen_f64() < log_acc.exp() {
                        let ts = replicas[i].state.clone();
                        let te = replicas[i].energy;
                        replicas[i].state = replicas[i + 1].state.clone();
                        replicas[i].energy = replicas[i + 1].energy;
                        replicas[i + 1].state = ts;
                        replicas[i + 1].energy = te;
                    }
                    i += 2;
                }
            }
        }
    }

    let mut improved = true;
    while improved {
        improved = false;
        let mut qrng = SplitMix64::new(0xA11CE_5EED_9999);
        for _ in 0..1200 {
            let cand_opt = if matches!(prob.domain, CoeffDomain::DyadicQuarterInt | CoeffDomain::Fermat17Shift)
                && qrng.gen_bool(0.5)
            {
                propose_butterfly_tunnel(&best_exact, prob.domain, &mut qrng)
            } else {
                propose_flip_shear(&best_exact, prob.domain, &mut qrng)
            };
            if let Some(cand) = cand_opt {
                let ce = cand.mdl_energy(prob);
                if ce < best_exact_energy - 1e-12 && cand.residual_l1(prob) == 0 {
                    best_exact = cand;
                    best_exact_energy = ce;
                    improved = true;
                    break;
                }
            }
        }
    }

    (init_state, best_exact)
}

// ============================================================================
// Part 2: Flagship Bilinear Complexity Problems (Karatsuba, Skew, Poly, Strassen)
// ============================================================================

pub fn build_bilinear_problems() -> Vec<(BilinearProblem, bool, usize)> {
    let mut probs = Vec::new();

    // 1. Gauss Complex / Karatsuba 2-term Multiplication: (a0 + a1*i)*(b0 + b1*i)
    {
        let (m, n, p) = (2, 2, 2);
        let mut target = vec![0i8; m * n * p];
        let idx = |i: usize, j: usize, k: usize| (i * n + j) * p + k;
        target[idx(0, 0, 0)] = 1;
        target[idx(1, 1, 0)] = -1;
        target[idx(0, 1, 1)] = 1;
        target[idx(1, 0, 1)] = 1;
        probs.push((
            BilinearProblem {
                name: "gauss_complex_karatsuba_2",
                description: "Gauss complex / Karatsuba 2-term multiplication (a0 + a1*i)(b0 + b1*i): 4 -> 3 mults",
                m,
                n,
                p,
                a_names: vec!["a0".into(), "a1".into()],
                b_names: vec!["b0".into(), "b1".into()],
                f_names: vec!["re".into(), "im".into()],
                target,
                domain: CoeffDomain::TernaryInt,
                wire_metric: WireMetric::RawNonzeros,
            },
            false,
            2_500,
        ));
    }

    // 2. 3x3 Skew-Symmetric Lie Bracket / 3D Cross Product
    {
        let (m, n, p) = (3, 3, 3);
        let mut target = vec![0i8; m * n * p];
        let idx = |i: usize, j: usize, k: usize| (i * n + j) * p + k;
        target[idx(1, 2, 0)] = 1;
        target[idx(2, 1, 0)] = -1;
        target[idx(2, 0, 1)] = 1;
        target[idx(0, 2, 1)] = -1;
        target[idx(0, 1, 2)] = 1;
        target[idx(1, 0, 2)] = -1;
        probs.push((
            BilinearProblem {
                name: "skew_3x3_lie_cross_prod",
                description: "3x3 skew-symmetric Lie bracket / 3D cross product (a x b): 6 -> 5 multiplications over Z",
                m,
                n,
                p,
                a_names: vec!["a0".into(), "a1".into(), "a2".into()],
                b_names: vec!["b0".into(), "b1".into(), "b2".into()],
                f_names: vec!["c0".into(), "c1".into(), "c2".into()],
                target,
                domain: CoeffDomain::TernaryInt,
                wire_metric: WireMetric::RawNonzeros,
            },
            false,
            5_000,
        ));
    }

    // 3. Polynomial Degree-2 (Toom-like 3-term Cauchy Product)
    {
        let (m, n, p) = (3, 3, 5);
        let mut target = vec![0i8; m * n * p];
        let idx = |i: usize, j: usize, k: usize| (i * n + j) * p + k;
        for i in 0..3 {
            for j in 0..3 {
                target[idx(i, j, i + j)] = 1;
            }
        }
        probs.push((
            BilinearProblem {
                name: "poly_deg2_mult_3x3",
                description: "Degree-2 polynomial multiplication (a0 + a1*x + a2*x^2)(b0 + b1*x + b2*x^2): 9 -> 6 mults over Z",
                m,
                n,
                p,
                a_names: vec!["a0".into(), "a1".into(), "a2".into()],
                b_names: vec!["b0".into(), "b1".into(), "b2".into()],
                f_names: vec!["c0".into(), "c1".into(), "c2".into(), "c3".into(), "c4".into()],
                target,
                domain: CoeffDomain::TernaryInt,
                wire_metric: WireMetric::RawNonzeros,
            },
            false,
            6_000,
        ));
    }

    // 4. Symmetric 2x2 Matrix Multiplication
    {
        let (m, n, p) = (3, 3, 4);
        let mut target = vec![0i8; m * n * p];
        let idx = |i: usize, j: usize, k: usize| (i * n + j) * p + k;
        target[idx(0, 0, 0)] = 1;
        target[idx(1, 1, 0)] = 1;
        target[idx(0, 1, 1)] = 1;
        target[idx(1, 2, 1)] = 1;
        target[idx(1, 0, 2)] = 1;
        target[idx(2, 1, 2)] = 1;
        target[idx(1, 1, 3)] = 1;
        target[idx(2, 2, 3)] = 1;
        probs.push((
            BilinearProblem {
                name: "sym_mat2x2_mult",
                description: "2x2 symmetric matrix multiplication [[a0,a1],[a1,a2]] * [[b0,b1],[b1,b2]]: 8 -> 6 mults",
                m,
                n,
                p,
                a_names: vec!["a0".into(), "a1".into(), "a2".into()],
                b_names: vec!["b0".into(), "b1".into(), "b2".into()],
                f_names: vec!["c00".into(), "c01".into(), "c10".into(), "c11".into()],
                target,
                domain: CoeffDomain::TernaryInt,
                wire_metric: WireMetric::RawNonzeros,
            },
            true,
            8_000,
        ));
    }

    let mat2x2_target = || -> Vec<i8> {
        let mut target = vec![0i8; 4 * 4 * 4];
        let a_idx = |r: usize, c: usize| r * 2 + c;
        let idx = |ia: usize, ib: usize, ic: usize| (ia * 4 + ib) * 4 + ic;
        for i in 0..2 {
            for j in 0..2 {
                for k in 0..2 {
                    target[idx(a_idx(i, k), a_idx(k, j), a_idx(i, j))] = 1;
                }
            }
        }
        target
    };

    // 5. Strassen 2x2 Matrix Multiplication <2, 2, 2> over F_2
    probs.push((
        BilinearProblem {
            name: "strassen_2x2_gf2",
            description: "2x2 matrix multiplication <2,2,2> over F_2: autonomous 8 -> 7 rank collapse",
            m: 4,
            n: 4,
            p: 4,
            a_names: vec!["a11".into(), "a12".into(), "a21".into(), "a22".into()],
            b_names: vec!["b11".into(), "b12".into(), "b21".into(), "b22".into()],
            f_names: vec!["c11".into(), "c12".into(), "c21".into(), "c22".into()],
            target: mat2x2_target(),
            domain: CoeffDomain::Gf2,
            wire_metric: WireMetric::RawNonzeros,
        },
        false,
        12_000,
    ));

    // 6. Strassen 2x2 Matrix Multiplication <2, 2, 2> over Z (RawNonzeros MDL)
    probs.push((
        BilinearProblem {
            name: "strassen_2x2_int_canonical",
            description: "2x2 matrix multiplication <2,2,2> over Z (raw wire MDL): 8 -> 7 mults, 36 nonzeros (18 additions)",
            m: 4,
            n: 4,
            p: 4,
            a_names: vec!["a11".into(), "a12".into(), "a21".into(), "a22".into()],
            b_names: vec!["b11".into(), "b12".into(), "b21".into(), "b22".into()],
            f_names: vec!["c11".into(), "c12".into(), "c21".into(), "c22".into()],
            target: mat2x2_target(),
            domain: CoeffDomain::TernaryInt,
            wire_metric: WireMetric::RawNonzeros,
        },
        false,
        32_000,
    ));

    // 7. Strassen-Winograd 2x2 Matrix Multiplication <2, 2, 2> over Z (Hierarchical Linear-CSE MDL)
    probs.push((
        BilinearProblem {
            name: "strassen_2x2_int_winograd_mdl",
            description: "2x2 matrix multiplication <2,2,2> over Z (hierarchical linear-CSE MDL): 8 -> 7 mults + 15 additions",
            m: 4,
            n: 4,
            p: 4,
            a_names: vec!["a11".into(), "a12".into(), "a21".into(), "a22".into()],
            b_names: vec!["b11".into(), "b12".into(), "b21".into(), "b22".into()],
            f_names: vec!["c11".into(), "c12".into(), "c21".into(), "c22".into()],
            target: mat2x2_target(),
            domain: CoeffDomain::TernaryInt,
            wire_metric: WireMetric::HierarchicalLinearCse,
        },
        false,
        24_000,
    ));

    probs
}

// ============================================================================
// Part 3: Polynomial Convolution & Fermat-Ring Schönhage–Strassen Discovery
// ============================================================================

pub fn build_schonhage_strassen_problems() -> Vec<(BilinearProblem, bool, usize)> {
    let mut probs = Vec::new();
    let a_names = vec!["a0".into(), "a1".into(), "a2".into(), "a3".into()];
    let b_names = vec!["b0".into(), "b1".into(), "b2".into(), "b3".into()];
    let f_names = vec!["c0".into(), "c1".into(), "c2".into(), "c3".into()];

    // 1. 4-Point Cyclic Polynomial Convolution C(x) = A(x)*B(x) mod (x^4 - 1) over Z / dyadic Q:
    //    Target scaled by 4 (`4 * C(x)`) so CRT bit-shift weights {0, +-1/4, +-1/2, +-1} are exact integers
    //    in {0, +-1, +-2, +-4} while u, v in {-1, 0, +1}. Winograd's theorem over Q gives exact rank 5!
    {
        let mut target = vec![0i8; 4 * 4 * 4];
        let idx = |i: usize, j: usize, k: usize| (i * 4 + j) * 4 + k;
        for i in 0..4 {
            for j in 0..4 {
                target[idx(i, j, (i + j) % 4)] = 4;
            }
        }
        probs.push((
            BilinearProblem {
                name: "cyclic_conv4_int",
                description: "4-point cyclic convolution A(x)B(x) mod (x^4 - 1) over Z[1/2] (u,v in {-1,0,+1}): 16 -> 5 Winograd CRT mults",
                m: 4,
                n: 4,
                p: 4,
                a_names: a_names.clone(),
                b_names: b_names.clone(),
                f_names: f_names.clone(),
                target,
                domain: CoeffDomain::DyadicQuarterInt,
                wire_metric: WireMetric::HierarchicalLinearCse,
            },
            false,
            3_500,
        ));
    }

    // 2. Schönhage–Strassen 4-Point Cyclic Convolution mod (x^4 - 1) over Fermat Ring Z/17Z (F_2 = 2^4 + 1):
    //    Powers of 2 (`omega = 4 = 2^2`) supply exact 4th roots of unity mod 17, collapsing 16 -> 4 mults + 8-add NTT butterflies!
    {
        let mut target = vec![0i8; 4 * 4 * 4];
        let idx = |i: usize, j: usize, k: usize| (i * 4 + j) * 4 + k;
        for i in 0..4 {
            for j in 0..4 {
                target[idx(i, j, (i + j) % 4)] = 1;
            }
        }
        probs.push((
            BilinearProblem {
                name: "schonhage_strassen_fermat17_conv4",
                description: "Schönhage–Strassen cyclic convolution A(x)B(x) mod (x^4 - 1, 17): 16 -> 4 pointwise mults + 8-butterfly Radix-2 NTT",
                m: 4,
                n: 4,
                p: 4,
                a_names: a_names.clone(),
                b_names: b_names.clone(),
                f_names: f_names.clone(),
                target,
                domain: CoeffDomain::Fermat17Shift,
                wire_metric: WireMetric::HierarchicalLinearCse,
            },
            false,
            4_500,
        ));
    }

    // 3. Schönhage–Strassen 4-Point Negacyclic Convolution mod (x^4 + 1) over Fermat Ring Z/17Z (F_2 = 2^4 + 1):
    //    Odd powers of 2 (`{2, 8, -2, -8}` mod 17) satisfy zeta^4 ≡ -1 (mod 17), collapsing 16 -> 4 mults + 8-butterfly Radix-2 NTT!
    {
        let mut target = vec![0i8; 4 * 4 * 4];
        let idx = |i: usize, j: usize, k: usize| (i * 4 + j) * 4 + k;
        for i in 0..4 {
            for j in 0..4 {
                let sign: i8 = if i + j >= 4 { -1 } else { 1 };
                target[idx(i, j, (i + j) % 4)] = sign;
            }
        }
        probs.push((
            BilinearProblem {
                name: "negacyclic_fermat17_conv4",
                description: "Schönhage–Strassen negacyclic convolution A(x)B(x) mod (x^4 + 1, 17): 16 -> 4 pointwise mults + 8-butterfly Radix-2 NTT",
                m: 4,
                n: 4,
                p: 4,
                a_names,
                b_names,
                f_names,
                target,
                domain: CoeffDomain::Fermat17Shift,
                wire_metric: WireMetric::HierarchicalLinearCse,
            },
            false,
            5_000,
        ));
    }

    probs
}

pub fn format_signed_linform(coeffs: &[i8], names: &[String], domain: CoeffDomain) -> String {
    let mut parts = Vec::new();
    for (i, &c) in coeffs.iter().enumerate() {
        if c == 0 {
            continue;
        }
        if domain == CoeffDomain::Gf2 {
            if parts.is_empty() {
                parts.push(names[i].clone());
            } else {
                parts.push(format!("+ {}", names[i]));
            }
        } else if parts.is_empty() {
            if c == 1 {
                parts.push(names[i].clone());
            } else if c == -1 {
                parts.push(format!("-{}", names[i]));
            } else {
                parts.push(format!("{}*{}", c, names[i]));
            }
        } else if c == 1 {
            parts.push(format!("+ {}", names[i]));
        } else if c == -1 {
            parts.push(format!("- {}", names[i]));
        } else if c < 0 {
            parts.push(format!("- {}*{}", -c, names[i]));
        } else {
            parts.push(format!("+ {}*{}", c, names[i]));
        }
    }
    if parts.is_empty() {
        "0".to_string()
    } else {
        parts.join(" ")
    }
}
