//! Bilinear & Binary-Tower Tensor-Rank Compression for Lean Ethereum (`eth_zkvm`):
//! - Plonky3 / leanVM WHIR Quartic Extension F_{p^4} = F_p[X]/(X^4 - 3) over KoalaBear:
//!     * Unit-Ternary Tower MDL (`16 -> 9` mults, rediscovering Plonky3's nested Karatsuba)
//!     * Recursive-SNARK R1CS Witness MDL (`16 -> 7` witness mults, -22.2% vs Plonky3!)
//! - Binary leanVM / Binius Wiedemann Tower F_{2^4} over F_2:
//!     * 1-Part Raw Wire MDL vs 2-Part Paar XOR-CSE MDL (`16 -> 9` ANDs + minimal shared XORs)
//! - Legacy EVM 256-bit 4-Limb Cauchy Product (`16 -> 9` Karatsuba & `16 -> 7` Toom-4 R1CS)
//! - EIP-197 BN254 Pairing Tower Gadgets: F_{p^2} (`4 -> 3`), F_{p^3} (`9 -> 6` & `9 -> 5` R1CS).
//!
//! Zero hardcoded Karatsuba, Toom-Cook, Vandermonde, or Wiedemann-tower formulas exist anywhere here.

use std::collections::HashMap;
use crate::r1cs::{format_sparse_row, R1csSystem, COST_PER_CONSTRAINT, COST_PER_R1CS_NNZ};
use crate::rng::{fp_add, fp_from_i64, fp_inv, fp_mul, fp_sub, SplitMix64, KOALABEAR_P};

pub const LAMBDA_MULT: f64 = 50.0;
pub const LAMBDA_WIRE: f64 = 1.0;
pub const LAMBDA_RESIDUAL: f64 = 1000.0;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TowerDomain {
    /// Exact integers Z with ternary u, v, w in {-1, 0, +1}.
    TernaryInt,
    /// Exact integers Z for X^k - c extensions: u, v in {-1, 0, +1} and w in {-3..=3}.
    TernaryExtSmallW,
    /// Binary field F_2 with u, v, w in {0, 1} (AND + XOR gates).
    Gf2,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WireMode {
    OnePartRawNnz,
    TwoPartLinearCse,
}

#[derive(Clone, Debug)]
pub struct BilinearSpec {
    pub name: &'static str,
    pub description: &'static str,
    pub m: usize,
    pub n: usize,
    pub p: usize,
    pub a_names: Vec<String>,
    pub b_names: Vec<String>,
    pub f_names: Vec<String>,
    pub target: Vec<i8>,
    pub domain: TowerDomain,
    pub wire_mode: WireMode,
    pub steps_per_replica: usize,
    pub reference_karatsuba_mults: Option<usize>,
}

impl BilinearSpec {
    #[inline]
    pub fn idx(&self, i: usize, j: usize, k: usize) -> usize {
        (i * self.n + j) * self.p + k
    }

    pub fn trivial_state(&self, max_slots: usize) -> DiscreteTensorState {
        let mut u = vec![vec![0i8; self.m]; max_slots];
        let mut v = vec![vec![0i8; self.n]; max_slots];
        let mut w = vec![vec![0i8; self.p]; max_slots];
        let mut slot = 0;
        for i in 0..self.m {
            for j in 0..self.n {
                if (0..self.p).any(|k| self.target[self.idx(i, j, k)] != 0) {
                    u[slot][i] = 1;
                    v[slot][j] = 1;
                    for k in 0..self.p {
                        let t = self.target[self.idx(i, j, k)];
                        w[slot][k] = if self.domain == TowerDomain::Gf2 {
                            t.rem_euclid(2)
                        } else {
                            t
                        };
                    }
                    slot += 1;
                }
            }
        }
        let mut st = DiscreteTensorState { u, v, w };
        st.canonicalize(self.domain);
        st
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiscreteTensorState {
    pub u: Vec<Vec<i8>>,
    pub v: Vec<Vec<i8>>,
    pub w: Vec<Vec<i8>>,
}

#[derive(Clone, Debug)]
pub struct LinearStep {
    pub out_name: String,
    pub lhs_name: String,
    pub lhs_sign: i8,
    pub rhs_name: String,
    pub rhs_sign: i8,
}

#[derive(Clone, Debug)]
pub struct LinearCseCircuit {
    pub steps: Vec<LinearStep>,
    pub row_exprs: Vec<Option<(String, i8)>>,
}

impl DiscreteTensorState {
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
        let (mut nu, mut nv, mut nw) = (0, 0, 0);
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
                adds += self.u[r].iter().filter(|&&x| x != 0).count().saturating_sub(1);
                adds += self.v[r].iter().filter(|&&x| x != 0).count().saturating_sub(1);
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

    pub fn canonicalize(&mut self, domain: TowerDomain) {
        for r in 0..self.max_slots() {
            if domain == TowerDomain::Gf2 {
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
            if !self.is_active(r) {
                self.u[r].fill(0);
                self.v[r].fill(0);
                self.w[r].fill(0);
                continue;
            }
            if domain != TowerDomain::Gf2 {
                let mut flip_w = 1i8;
                if let Some(&fu) = self.u[r].iter().find(|&&x| x != 0) {
                    if fu < 0 {
                        for x in &mut self.u[r] {
                            *x = -*x;
                        }
                        flip_w = -flip_w;
                    }
                }
                if let Some(&fv) = self.v[r].iter().find(|&&x| x != 0) {
                    if fv < 0 {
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
        }
    }

    pub fn residual_l1(&self, spec: &BilinearSpec) -> usize {
        let mut err = 0usize;
        for i in 0..spec.m {
            for j in 0..spec.n {
                for k in 0..spec.p {
                    let mut acc: i32 = 0;
                    for r in 0..self.max_slots() {
                        acc += (self.u[r][i] as i32)
                            * (self.v[r][j] as i32)
                            * (self.w[r][k] as i32);
                    }
                    let t = spec.target[spec.idx(i, j, k)] as i32;
                    if spec.domain == TowerDomain::Gf2 {
                        if acc.rem_euclid(2) != t.rem_euclid(2) {
                            err += 1;
                        }
                    } else {
                        err += (t - acc).unsigned_abs() as usize;
                    }
                }
            }
        }
        err
    }

    pub fn synthesize_cse(&self, spec: &BilinearSpec) -> (LinearCseCircuit, LinearCseCircuit, LinearCseCircuit) {
        let active: Vec<usize> = (0..self.max_slots()).filter(|&r| self.is_active(r)).collect();
        let u_mat: Vec<Vec<i8>> = active.iter().map(|&r| self.u[r].clone()).collect();
        let v_mat: Vec<Vec<i8>> = active.iter().map(|&r| self.v[r].clone()).collect();
        let mut w_mat: Vec<Vec<i8>> = vec![vec![0i8; active.len()]; spec.p];
        for (ar_idx, &r) in active.iter().enumerate() {
            for k in 0..spec.p {
                w_mat[k][ar_idx] = self.w[r][k];
            }
        }
        let m_names: Vec<String> = (0..active.len()).map(|idx| format!("m{}", idx + 1)).collect();
        let is_gf2 = spec.domain == TowerDomain::Gf2;
        (
            synthesize_paar_cse(&u_mat, &spec.a_names, "sA", is_gf2),
            synthesize_paar_cse(&v_mat, &spec.b_names, "sB", is_gf2),
            synthesize_paar_cse(&w_mat, &m_names, "sC", is_gf2),
        )
    }

    pub fn cse_additions(&self, spec: &BilinearSpec) -> usize {
        let active: Vec<usize> = (0..self.max_slots()).filter(|&r| self.is_active(r)).collect();
        let u_mat: Vec<Vec<i8>> = active.iter().map(|&r| self.u[r].clone()).collect();
        let v_mat: Vec<Vec<i8>> = active.iter().map(|&r| self.v[r].clone()).collect();
        let mut w_mat: Vec<Vec<i8>> = vec![vec![0i8; active.len()]; spec.p];
        for (ar_idx, &r) in active.iter().enumerate() {
            for k in 0..spec.p {
                w_mat[k][ar_idx] = self.w[r][k];
            }
        }
        let is_gf2 = spec.domain == TowerDomain::Gf2;
        count_paar_cse_fast(&u_mat, is_gf2)
            + count_paar_cse_fast(&v_mat, is_gf2)
            + count_paar_cse_fast(&w_mat, is_gf2)
    }

    pub fn mdl_energy(&self, spec: &BilinearSpec) -> f64 {
        let rank = self.active_rank();
        let res = self.residual_l1(spec);
        let (nu, nv, nw) = self.raw_nnz();
        let wire_bits = match spec.wire_mode {
            WireMode::OnePartRawNnz => (nu + nv + nw) as f64,
            WireMode::TwoPartLinearCse => {
                let cse = self.cse_additions(spec);
                ((2 * rank + spec.p + cse) as f64) + 0.01 * ((nu + nv + nw) as f64)
            }
        };
        LAMBDA_MULT * (rank as f64) + LAMBDA_WIRE * wire_bits + LAMBDA_RESIDUAL * (res as f64)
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

#[inline]
fn pair_ratio_int(s1: i8, s2: i8, is_gf2: bool) -> (i8, i8, i8) {
    if is_gf2 {
        (1, 1, 1)
    } else {
        let g = gcd_i8(s1.abs(), s2.abs());
        let outer = if s1 < 0 { -g } else { g };
        (outer, s1 / outer, s2 / outer)
    }
}

pub fn count_paar_cse_fast(rows: &[Vec<i8>], is_gf2: bool) -> usize {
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
                    let (_, lc, rc) = pair_ratio_int(s1, s2, is_gf2);
                    *freq.entry((c1, c2, lc, rc)).or_insert(0) += 1;
                }
            }
        }
        let best = freq
            .into_iter()
            .filter(|&(_, cnt)| cnt >= 2)
            .max_by_key(|&(k, cnt)| (cnt, std::cmp::Reverse(k)));
        let Some(((c1, c2, lc, rc), _)) = best else {
            break;
        };
        let new_col = next_col;
        next_col += 1;
        adds += 1;

        for r in &mut cur_rows {
            let p1 = r.iter().position(|&(c, _)| c == c1);
            let p2 = r.iter().position(|&(c, _)| c == c2);
            if let (Some(i1), Some(i2)) = (p1, p2) {
                let (outer, mlc, mrc) = pair_ratio_int(r[i1].1, r[i2].1, is_gf2);
                if mlc == lc && mrc == rc {
                    let hi = i1.max(i2);
                    let lo = i1.min(i2);
                    r.remove(hi);
                    r.remove(lo);
                    r.push((new_col, outer));
                }
            }
        }
    }
    for r in &cur_rows {
        adds += r.len().saturating_sub(1);
    }
    adds
}

pub fn synthesize_paar_cse(
    rows: &[Vec<i8>],
    in_names: &[String],
    prefix: &str,
    is_gf2: bool,
) -> LinearCseCircuit {
    let mut wire_names = in_names.to_vec();
    let mut steps = Vec::new();
    if rows.is_empty() {
        return LinearCseCircuit {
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
                    let (_, lc, rc) = pair_ratio_int(s1, s2, is_gf2);
                    *freq.entry((c1, c2, lc, rc)).or_insert(0) += 1;
                }
            }
        }
        let best = freq
            .into_iter()
            .filter(|&(_, cnt)| cnt >= 2)
            .max_by_key(|&(k, cnt)| (cnt, std::cmp::Reverse(k)));
        let Some(((c1, c2, lc, rc), _)) = best else {
            break;
        };
        let new_col = wire_names.len();
        let out_name = format!("{}{}", prefix, steps.len() + 1);
        steps.push(LinearStep {
            out_name: out_name.clone(),
            lhs_name: wire_names[c1].clone(),
            lhs_sign: lc,
            rhs_name: wire_names[c2].clone(),
            rhs_sign: rc,
        });
        wire_names.push(out_name);

        for r in &mut cur_rows {
            let p1 = r.iter().position(|&(c, _)| c == c1);
            let p2 = r.iter().position(|&(c, _)| c == c2);
            if let (Some(i1), Some(i2)) = (p1, p2) {
                let (outer, mlc, mrc) = pair_ratio_int(r[i1].1, r[i2].1, is_gf2);
                if mlc == lc && mrc == rc {
                    let hi = i1.max(i2);
                    let lo = i1.min(i2);
                    r.remove(hi);
                    r.remove(lo);
                    r.push((new_col, outer));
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
            steps.push(LinearStep {
                out_name: out_name.clone(),
                lhs_name: wire_names[c1].clone(),
                lhs_sign: s1,
                rhs_name: wire_names[c2].clone(),
                rhs_sign: if is_gf2 { 1 } else { s2 },
            });
            wire_names.push(out_name);
            r.insert(0, (new_col, 1));
        }
        let (fc, fs) = r[0];
        row_exprs.push(Some((wire_names[fc].clone(), fs)));
    }
    LinearCseCircuit { steps, row_exprs }
}

// ============================================================================
// General Discrete Flip/Shear + Merge + Split + Gibbs Parallel Tempering
// ============================================================================

#[inline]
fn valid_axis_vec(v: &[i8], domain: TowerDomain, is_w: bool) -> bool {
    match domain {
        TowerDomain::Gf2 => true,
        TowerDomain::TernaryInt => v.iter().all(|&x| (-1..=1).contains(&x)),
        TowerDomain::TernaryExtSmallW => {
            if is_w {
                v.iter().all(|&x| matches!(x, -3 | -2 | -1 | 0 | 1 | 2 | 3))
            } else {
                v.iter().all(|&x| (-1..=1).contains(&x))
            }
        }
    }
}

#[inline]
fn combine_axis(a: &[i8], b: &[i8], b_scale: i8, domain: TowerDomain, is_w: bool) -> Option<Vec<i8>> {
    let mut out = Vec::with_capacity(a.len());
    for i in 0..a.len() {
        let v = if domain == TowerDomain::Gf2 {
            (a[i] + b_scale * b[i]).rem_euclid(2)
        } else {
            let s = (a[i] as i32) + (b_scale as i32) * (b[i] as i32);
            if !(-16..=16).contains(&s) {
                return None;
            }
            s as i8
        };
        out.push(v);
    }
    if valid_axis_vec(&out, domain, is_w) {
        Some(out)
    } else {
        None
    }
}

#[inline]
fn unit_sign_match(a: &[i8], b: &[i8], domain: TowerDomain) -> Option<i8> {
    if a == b {
        return Some(1);
    }
    if domain != TowerDomain::Gf2 && a.iter().zip(b.iter()).all(|(&x, &y)| y == -x) {
        return Some(-1);
    }
    None
}

pub fn try_discrete_merges(st: &mut DiscreteTensorState, domain: TowerDomain) -> bool {
    let slots = st.max_slots();
    let mut changed = false;
    loop {
        let mut merged = false;
        'outer: for r1 in 0..slots {
            if !st.is_active(r1) {
                continue;
            }
            for r2 in (r1 + 1)..slots {
                if !st.is_active(r2) {
                    continue;
                }
                let mu = unit_sign_match(&st.u[r1], &st.u[r2], domain);
                let mv = unit_sign_match(&st.v[r1], &st.v[r2], domain);
                let mw = unit_sign_match(&st.w[r1], &st.w[r2], domain);

                if let (Some(su), Some(sv)) = (mu, mv) {
                    if let Some(nw) = combine_axis(&st.w[r1], &st.w[r2], su * sv, domain, true) {
                        st.w[r1] = nw;
                        st.u[r2].fill(0);
                        st.v[r2].fill(0);
                        st.w[r2].fill(0);
                        st.canonicalize(domain);
                        merged = true;
                        changed = true;
                        break 'outer;
                    }
                }
                if let (Some(su), Some(sw)) = (mu, mw) {
                    if let Some(nv) = combine_axis(&st.v[r1], &st.v[r2], su * sw, domain, false) {
                        st.v[r1] = nv;
                        st.u[r2].fill(0);
                        st.v[r2].fill(0);
                        st.w[r2].fill(0);
                        st.canonicalize(domain);
                        merged = true;
                        changed = true;
                        break 'outer;
                    }
                }
                if let (Some(sv), Some(sw)) = (mv, mw) {
                    if let Some(nu) = combine_axis(&st.u[r1], &st.u[r2], sv * sw, domain, false) {
                        st.u[r1] = nu;
                        st.u[r2].fill(0);
                        st.v[r2].fill(0);
                        st.w[r2].fill(0);
                        st.canonicalize(domain);
                        merged = true;
                        changed = true;
                        break 'outer;
                    }
                }
            }
        }
        if !merged {
            break;
        }
    }
    changed
}

fn propose_discrete_flip(
    st: &DiscreteTensorState,
    domain: TowerDomain,
    rng: &mut SplitMix64,
) -> Option<DiscreteTensorState> {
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
            if let Some(su) = unit_sign_match(&st.u[r1], &st.u[r2], domain) {
                cands.push((r1, r2, 0, su));
            }
            if let Some(sv) = unit_sign_match(&st.v[r1], &st.v[r2], domain) {
                cands.push((r1, r2, 1, sv));
            }
            if let Some(sw) = unit_sign_match(&st.w[r1], &st.w[r2], domain) {
                cands.push((r1, r2, 2, sw));
            }
        }
    }
    if cands.is_empty() {
        return None;
    }

    for _ in 0..6 {
        let &(mut r1, mut r2, axis, sm) = &cands[rng.gen_usize(cands.len())];
        if rng.gen_bool(0.5) {
            std::mem::swap(&mut r1, &mut r2);
        }
        let s: i8 = if domain == TowerDomain::Gf2 || rng.gen_bool(0.5) { 1 } else { -1 };
        let swap_roles = rng.gen_bool(0.5);
        let mut next = st.clone();

        let ok = match axis {
            0 => {
                if !swap_roles {
                    if let (Some(nv1), Some(nw2)) = (
                        combine_axis(&st.v[r1], &st.v[r2], s, domain, false),
                        combine_axis(&st.w[r2], &st.w[r1], -s * sm, domain, true),
                    ) {
                        next.v[r1] = nv1;
                        next.w[r2] = nw2;
                        true
                    } else {
                        false
                    }
                } else if let (Some(nw1), Some(nv2)) = (
                    combine_axis(&st.w[r1], &st.w[r2], s, domain, true),
                    combine_axis(&st.v[r2], &st.v[r1], -s * sm, domain, false),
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
                        combine_axis(&st.u[r1], &st.u[r2], s, domain, false),
                        combine_axis(&st.w[r2], &st.w[r1], -s * sm, domain, true),
                    ) {
                        next.u[r1] = nu1;
                        next.w[r2] = nw2;
                        true
                    } else {
                        false
                    }
                } else if let (Some(nw1), Some(nu2)) = (
                    combine_axis(&st.w[r1], &st.w[r2], s, domain, true),
                    combine_axis(&st.u[r2], &st.u[r1], -s * sm, domain, false),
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
                        combine_axis(&st.u[r1], &st.u[r2], s, domain, false),
                        combine_axis(&st.v[r2], &st.v[r1], -s * sm, domain, false),
                    ) {
                        next.u[r1] = nu1;
                        next.v[r2] = nv2;
                        true
                    } else {
                        false
                    }
                } else if let (Some(nv1), Some(nu2)) = (
                    combine_axis(&st.v[r1], &st.v[r2], s, domain, false),
                    combine_axis(&st.u[r2], &st.u[r1], -s * sm, domain, false),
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
            try_discrete_merges(&mut next, domain);
            if &next != st {
                return Some(next);
            }
        }
    }
    None
}

fn propose_discrete_split(
    st: &DiscreteTensorState,
    domain: TowerDomain,
    rng: &mut SplitMix64,
) -> Option<DiscreteTensorState> {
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
    let vref = match axis {
        0 => &st.u[r],
        1 => &st.v[r],
        _ => &st.w[r],
    };
    let nz: Vec<usize> = vref
        .iter()
        .enumerate()
        .filter_map(|(i, &x)| if x != 0 { Some(i) } else { None })
        .collect();
    let pick = nz[rng.gen_usize(nz.len())];

    let mut p1 = vec![0i8; vref.len()];
    p1[pick] = vref[pick];
    let mut p2 = vref.clone();
    p2[pick] = 0;

    let mut next = st.clone();
    next.u[free_slot] = st.u[r].clone();
    next.v[free_slot] = st.v[r].clone();
    next.w[free_slot] = st.w[r].clone();
    match axis {
        0 => {
            next.u[r] = p1;
            next.u[free_slot] = p2;
        }
        1 => {
            next.v[r] = p1;
            next.v[free_slot] = p2;
        }
        _ => {
            next.w[r] = p1;
            next.w[free_slot] = p2;
        }
    }
    next.canonicalize(domain);
    if let Some(fl) = propose_discrete_flip(&next, domain, rng) {
        Some(fl)
    } else {
        Some(next)
    }
}

pub fn optimize_discrete_bilinear_pt(
    spec: &BilinearSpec,
    num_replicas: usize,
    seed: u64,
) -> (DiscreteTensorState, DiscreteTensorState) {
    let mut init_cnt = 0;
    for i in 0..spec.m {
        for j in 0..spec.n {
            if (0..spec.p).any(|k| spec.target[spec.idx(i, j, k)] != 0) {
                init_cnt += 1;
            }
        }
    }
    let init_state = spec.trivial_state(init_cnt + 1);
    let init_e = init_state.mdl_energy(spec);

    let mut best_exact = init_state.clone();
    let mut best_e = init_e;

    let t_min = 0.15_f64;
    let t_max = 45.0_f64;
    let mut states = vec![init_state.clone(); num_replicas];
    let mut energies = vec![init_e; num_replicas];
    let mut betas = Vec::with_capacity(num_replicas);
    for r in 0..num_replicas {
        let frac = (r as f64) / ((num_replicas - 1).max(1) as f64);
        betas.push(1.0 / (t_min * (t_max / t_min).powf(frac)));
    }

    let mut rng = SplitMix64::new(seed);
    let restarts = if spec.steps_per_replica >= 16_000 { 2 } else { 1 };
    let steps_per_run = spec.steps_per_replica / restarts;

    for run in 0..restarts {
        if run > 0 {
            for r in 0..num_replicas {
                states[r] = init_state.clone();
                energies[r] = init_e;
            }
        }
        for step in 0..steps_per_run {
            for r in 0..num_replicas {
                let cand_opt = if rng.gen_usize(100) < 84 {
                    propose_discrete_flip(&states[r], spec.domain, &mut rng)
                } else {
                    propose_discrete_split(&states[r], spec.domain, &mut rng)
                };
                if let Some(cand) = cand_opt {
                    let ce = cand.mdl_energy(spec);
                    let de = ce - energies[r];
                    if de <= 0.0 || rng.gen_f64() < (-betas[r] * de).exp() {
                        states[r] = cand;
                        energies[r] = ce;
                        if ce < best_e - 1e-12 && states[r].residual_l1(spec) == 0 {
                            best_exact = states[r].clone();
                            best_e = ce;
                        }
                    }
                }
            }
            if step % 4 == 0 && num_replicas >= 2 {
                let mut i = (step / 4) % 2;
                while i + 1 < num_replicas {
                    let la = (betas[i] - betas[i + 1]) * (energies[i] - energies[i + 1]);
                    if la >= 0.0 || rng.gen_f64() < la.exp() {
                        states.swap(i, i + 1);
                        energies.swap(i, i + 1);
                    }
                    i += 2;
                }
            }
        }
    }

    let mut improved = true;
    while improved {
        improved = false;
        let mut qrng = SplitMix64::new(0x7777_8888);
        for _ in 0..1000 {
            if let Some(cand) = propose_discrete_flip(&best_exact, spec.domain, &mut qrng) {
                let ce = cand.mdl_energy(spec);
                if ce < best_e - 1e-12 && cand.residual_l1(spec) == 0 {
                    best_exact = cand;
                    best_e = ce;
                    improved = true;
                    break;
                }
            }
        }
    }

    (init_state, best_exact)
}

// ============================================================================
// Recursive-SNARK R1CS Witness-Column Bilinear Compressor over KoalaBear F_p
// ============================================================================
// Given ANY raw bilinear tensor `T[i, j, k]` over `F_p`, linear combinations in
// `(A_r . w) * (B_r . w) = C_r . w` are witness-free!
// `Sim` searches via Coupled Parallel Tempering + K-candidate subspace block Gibbs over
// sparse signed-shift forms `(u_r, v_r)` (`u_{ri}, v_{rj} in {-8, -4, -2, -1, 0, 1, 2, 4, 8}`),
// descending from initial rank `R_0` down to minimal exact rank `R*` verified by exact
// Gauss-Jordan elimination over `F_p`!

pub struct R1csBilinearSpec {
    pub name: &'static str,
    pub description: &'static str,
    pub prime: u64,
    pub prime_name: &'static str,
    pub m: usize,
    pub n: usize,
    pub p: usize,
    pub a_names: Vec<String>,
    pub b_names: Vec<String>,
    pub f_names: Vec<String>,
    pub target: Vec<i64>,
    pub naive_mults: usize,
    pub reference_karatsuba_mults: usize,
}

#[derive(Clone, Debug)]
pub struct R1csBilinearSolution {
    pub rank: usize,
    pub u: Vec<Vec<i64>>,
    pub v: Vec<Vec<i64>>,
    /// Exact F_p reconstruction weights `w[r][k]` mod p such that `F_k = sum_r w[r][k] * m_r (mod p)`.
    pub w_fp: Vec<Vec<u64>>,
    pub r1cs: R1csSystem,
}

const SHIFT_ALPH: [i64; 9] = [-8, -4, -2, -1, 0, 1, 2, 4, 8];

fn canon_shift_vec(v: &mut [i64]) -> bool {
    let mut g = 0i64;
    for &x in v.iter() {
        if x != 0 {
            g = gcd_i64(g, x.abs());
        }
    }
    if g == 0 {
        return false;
    }
    let first = v.iter().copied().find(|&x| x != 0).unwrap();
    let div = if first < 0 { -g } else { g };
    for x in v.iter_mut() {
        *x /= div;
        if !SHIFT_ALPH.contains(x) {
            return false;
        }
    }
    true
}

#[inline]
fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a.max(1)
}

/// Fast orthogonal subspace residual `||T - Proj_{span(u_r (x) v_r)}(T)||_F^2`.
fn subspace_proj_error(m: usize, n: usize, t_slices: &[Vec<f64>], u: &[Vec<i64>], v: &[Vec<i64>]) -> f64 {
    let d = m * n;
    let r_len = u.len();
    let mut basis: Vec<[f64; 16]> = Vec::with_capacity(r_len);
    debug_assert!(d <= 16);

    for r in 0..r_len {
        let mut vec = [0.0f64; 16];
        for i in 0..m {
            for j in 0..n {
                vec[i * n + j] = (u[r][i] * v[r][j]) as f64;
            }
        }
        for b in &basis {
            let mut dot = 0.0;
            for idx in 0..d {
                dot += vec[idx] * b[idx];
            }
            for idx in 0..d {
                vec[idx] -= dot * b[idx];
            }
        }
        let mut nrm2 = 0.0;
        for idx in 0..d {
            nrm2 += vec[idx] * vec[idx];
        }
        if nrm2 > 1e-12 {
            let inv = 1.0 / nrm2.sqrt();
            for idx in 0..d {
                vec[idx] *= inv;
            }
            basis.push(vec);
        }
    }

    let mut err = 0.0;
    for tk in t_slices {
        let mut rem = [0.0f64; 16];
        rem[..d].copy_from_slice(&tk[..d]);
        for b in &basis {
            let mut dot = 0.0;
            for idx in 0..d {
                dot += rem[idx] * b[idx];
            }
            for idx in 0..d {
                rem[idx] -= dot * b[idx];
            }
        }
        for idx in 0..d {
            err += rem[idx] * rem[idx];
        }
    }
    err
}

/// Exact Gauss-Jordan solver over `F_p`: solves `sum_{r=0}^{R-1} (u[r][i]*v[r][j]) * w[r][k] == T[i,j,k] (mod p)`.
/// Returns `Some(w_fp)` iff EVERY target entry `(i, j, k)` has ZERO exact residual mod `p`!
fn solve_exact_w_fp(
    p: u64,
    m: usize,
    n: usize,
    num_out: usize,
    target: &[i64],
    u: &[Vec<i64>],
    v: &[Vec<i64>],
) -> Option<Vec<Vec<u64>>> {
    let rows = m * n;
    let r_cols = u.len();
    let total_cols = r_cols + num_out;
    let mut aug = vec![vec![0u64; total_cols]; rows];

    for i in 0..m {
        for j in 0..n {
            let row = i * n + j;
            for r in 0..r_cols {
                aug[row][r] = fp_from_i64(u[r][i] * v[r][j], p);
            }
            for k in 0..num_out {
                aug[row][r_cols + k] = fp_from_i64(target[(i * n + j) * num_out + k], p);
            }
        }
    }

    let mut pivot_col_for_row: Vec<Option<usize>> = vec![None; rows];
    let mut cur_row = 0usize;
    for col in 0..r_cols {
        if cur_row >= rows {
            break;
        }
        let piv = (cur_row..rows).find(|&rr| aug[rr][col] != 0);
        let Some(piv_r) = piv else {
            continue;
        };
        aug.swap(cur_row, piv_r);
        let inv_p = fp_inv(aug[cur_row][col], p);
        for c in col..total_cols {
            aug[cur_row][c] = fp_mul(aug[cur_row][c], inv_p, p);
        }
        for rr in 0..rows {
            if rr != cur_row && aug[rr][col] != 0 {
                let factor = aug[rr][col];
                for c in col..total_cols {
                    let sub = fp_mul(factor, aug[cur_row][c], p);
                    aug[rr][c] = fp_sub(aug[rr][c], sub, p);
                }
            }
        }
        pivot_col_for_row[cur_row] = Some(col);
        cur_row += 1;
    }

    // Check consistency on non-pivot rows (`0 == aug[rr][r_cols + k]`)
    for rr in cur_row..rows {
        for k in 0..num_out {
            if aug[rr][r_cols + k] != 0 {
                return None;
            }
        }
    }

    let mut w_fp = vec![vec![0u64; num_out]; r_cols];
    for rr in 0..cur_row {
        if let Some(col) = pivot_col_for_row[rr] {
            for k in 0..num_out {
                w_fp[col][k] = aug[rr][r_cols + k];
            }
        }
    }

    // Double-check exact tensor reconstruction mod p across all m*n*num_out entries!
    for i in 0..m {
        for j in 0..n {
            for k in 0..num_out {
                let mut acc = 0u64;
                for r in 0..r_cols {
                    let ur = fp_from_i64(u[r][i], p);
                    let vr = fp_from_i64(v[r][j], p);
                    let term = fp_mul(fp_mul(ur, vr, p), w_fp[r][k], p);
                    acc = fp_add(acc, term, p);
                }
                let want = fp_from_i64(target[(i * n + j) * num_out + k], p);
                if acc != want {
                    return None;
                }
            }
        }
    }
    Some(w_fp)
}

/// Compile an exact `(u, v, w_fp)` bilinear decomposition into an explicit `R`-(or `R'`)-constraint `R1csSystem`
/// where outputs `f_0..f_{p-1}` pivot directly onto `p` distinct multiplication gates (ZERO extra linear rows!).
pub fn compile_bilinear_to_r1cs_system(
    spec: &R1csBilinearSpec,
    u: &[Vec<i64>],
    v: &[Vec<i64>],
    w_fp: &[Vec<u64>],
) -> R1csSystem {
    let p = spec.prime;
    let r_len = u.len();
    let num_in = spec.m + spec.n;
    let num_out = spec.p;

    let mut input_names = Vec::with_capacity(num_in);
    input_names.extend(spec.a_names.iter().cloned());
    input_names.extend(spec.b_names.iter().cloned());

    // Find `num_out` distinct pivot gates for outputs via Gauss-Jordan echelon on `W^T` (`num_out x r_len`)!
    // Since outputs are linearly independent in all our extension/Cauchy gadgets, `num_out <= r_len` distinct
    // pivot gates ALWAYS exist! Let us solve `m_{piv[q]}` in terms of `(f_0..f_{num_out-1})` and non-pivot `m`'s!
    let mut mat = vec![vec![0u64; r_len + num_out]; num_out];
    for q in 0..num_out {
        for r in 0..r_len {
            mat[q][r] = w_fp[r][q];
        }
        mat[q][r_len + q] = 1;
    }

    // Prefer pivoting on columns from the end (`r_len - 1` down to `0`) so non-pivot aux witnesses come first!
    let mut piv_gate_for_row: Vec<usize> = Vec::with_capacity(num_out);
    let mut used_col = vec![false; r_len];
    let mut full_rank_pivots = true;

    for row in 0..num_out {
        // Find a column `col` (preferring highest index) with `mat[rr][col] != 0` for some `rr >= row`
        let mut found: Option<(usize, usize)> = None;
        for col in (0..r_len).rev() {
            if used_col[col] {
                continue;
            }
            if let Some(rr) = (row..num_out).find(|&rr| mat[rr][col] != 0) {
                found = Some((rr, col));
                break;
            }
        }
        let Some((piv_rr, col)) = found else {
            full_rank_pivots = false;
            break;
        };
        mat.swap(row, piv_rr);
        let inv_v = fp_inv(mat[row][col], p);
        for c in 0..(r_len + num_out) {
            mat[row][c] = fp_mul(mat[row][c], inv_v, p);
        }
        for rr in 0..num_out {
            if rr != row && mat[rr][col] != 0 {
                let fac = mat[rr][col];
                for c in 0..(r_len + num_out) {
                    let sub = fp_mul(fac, mat[row][c], p);
                    mat[rr][c] = fp_sub(mat[rr][c], sub, p);
                }
            }
        }
        used_col[col] = true;
        piv_gate_for_row.push(col);
    }

    // Witness layout: `[1, a_0..a_{m-1}, b_0..b_{n-1}, aux_gates..., f_0..f_{num_out-1}]`
    assert!(full_rank_pivots, "outputs must be linearly independent");

    let mut non_piv_gates: Vec<usize> = (0..r_len).filter(|&r| !used_col[r]).collect();
    non_piv_gates.sort_unstable();

    let mut witness_names = vec!["1".to_string()];
    witness_names.extend(input_names);
    let mut aux_col_of_gate: HashMap<usize, usize> = HashMap::new();
    for (idx, &g) in non_piv_gates.iter().enumerate() {
        aux_col_of_gate.insert(g, witness_names.len());
        witness_names.push(format!("w{}", idx));
    }
    let mut output_cols = Vec::with_capacity(num_out);
    for fname in &spec.f_names {
        output_cols.push(witness_names.len());
        witness_names.push(fname.clone());
    }
    let num_witness = witness_names.len();

    let mut a_rows = Vec::new();
    let mut b_rows = Vec::new();
    let mut c_rows = Vec::new();
    let mut solve_col = Vec::new();
    let mut formulas_human = Vec::new();

    let build_ab = |r: usize| -> (Vec<(usize, u64)>, Vec<(usize, u64)>) {
        let mut ar = Vec::new();
        for i in 0..spec.m {
            if u[r][i] != 0 {
                ar.push((1 + i, fp_from_i64(u[r][i], p)));
            }
        }
        let mut br = Vec::new();
        for j in 0..spec.n {
            if v[r][j] != 0 {
                br.push((1 + spec.m + j, fp_from_i64(v[r][j], p)));
            }
        }
        (ar, br)
    };

    for &r in &non_piv_gates {
        let (ar, br) = build_ab(r);
        let scol = aux_col_of_gate[&r];
        let cr = vec![(scol, 1u64)];
        formulas_human.push(format!(
            "({}) * ({}) = {}",
            format_sparse_row(&ar, &witness_names, p),
            format_sparse_row(&br, &witness_names, p),
            format_sparse_row(&cr, &witness_names, p),
        ));
        a_rows.push(ar);
        b_rows.push(br);
        c_rows.push(cr);
        solve_col.push(scol);
    }

    for (row_idx, &piv_g) in piv_gate_for_row.iter().enumerate() {
        let (ar, br) = build_ab(piv_g);
        let mut cr_map: Vec<(usize, u64)> = Vec::new();
        for &np_g in &non_piv_gates {
            let coeff = mat[row_idx][np_g];
            if coeff != 0 {
                cr_map.push((aux_col_of_gate[&np_g], fp_sub(0, coeff, p)));
            }
        }
        for q in 0..num_out {
            let coeff = mat[row_idx][r_len + q];
            if coeff != 0 {
                cr_map.push((output_cols[q], coeff));
            }
        }
        cr_map.sort_by_key(|&(c, _)| c);
        formulas_human.push(format!(
            "({}) * ({}) = {}",
            format_sparse_row(&ar, &witness_names, p),
            format_sparse_row(&br, &witness_names, p),
            format_sparse_row(&cr_map, &witness_names, p),
        ));
        a_rows.push(ar);
        b_rows.push(br);
        c_rows.push(cr_map);
        solve_col.push(output_cols[row_idx]);
    }

    let mut sys = R1csSystem {
        prime: p,
        num_inputs: num_in,
        num_outputs: num_out,
        num_witness,
        output_cols,
        witness_names,
        solve_col,
        a_rows,
        b_rows,
        c_rows,
        mdl_cost: 0.0,
        formulas_human,
    };
    sys.mdl_cost =
        COST_PER_CONSTRAINT * (sys.num_constraints() as f64) + COST_PER_R1CS_NNZ * (sys.nnz() as f64);
    sys
}

/// Compute the exact right nullspace over `F_p` of an `r_rows x c_cols` matrix `mat` (`mat * x == 0 mod p`).
fn nullspace_fp(mat_in: &[Vec<u64>], c_cols: usize, p: u64) -> Vec<Vec<u64>> {
    let r_rows = mat_in.len();
    let mut mat = mat_in.to_vec();
    let mut piv_col_of_row: Vec<Option<usize>> = vec![None; r_rows];
    let mut is_piv_col = vec![false; c_cols];
    let mut cur_r = 0usize;

    for col in 0..c_cols {
        if cur_r >= r_rows {
            break;
        }
        let Some(piv_r) = (cur_r..r_rows).find(|&rr| mat[rr][col] != 0) else {
            continue;
        };
        mat.swap(cur_r, piv_r);
        let inv_v = fp_inv(mat[cur_r][col], p);
        for c in col..c_cols {
            mat[cur_r][c] = fp_mul(mat[cur_r][c], inv_v, p);
        }
        for rr in 0..r_rows {
            if rr != cur_r && mat[rr][col] != 0 {
                let fac = mat[rr][col];
                for c in col..c_cols {
                    let sub = fp_mul(fac, mat[cur_r][c], p);
                    mat[rr][c] = fp_sub(mat[rr][c], sub, p);
                }
            }
        }
        piv_col_of_row[cur_r] = Some(col);
        is_piv_col[col] = true;
        cur_r += 1;
    }

    let mut basis = Vec::new();
    for free_c in 0..c_cols {
        if is_piv_col[free_c] {
            continue;
        }
        let mut vec = vec![0u64; c_cols];
        vec[free_c] = 1;
        for rr in 0..cur_r {
            if let Some(pc) = piv_col_of_row[rr] {
                if mat[rr][free_c] != 0 {
                    vec[pc] = fp_sub(0, mat[rr][free_c], p);
                }
            }
        }
        basis.push(vec);
    }
    basis
}

/// Exact rank over `F_p` of a small matrix `rows`.
fn rank_fp(rows: &[Vec<u64>], n_cols: usize, p: u64) -> usize {
    let mut m = rows.to_vec();
    let mut cur_r = 0usize;
    for col in 0..n_cols {
        if cur_r >= m.len() {
            break;
        }
        let Some(pr) = (cur_r..m.len()).find(|&rr| m[rr][col] != 0) else {
            continue;
        };
        m.swap(cur_r, pr);
        let inv_v = fp_inv(m[cur_r][col], p);
        for c in col..n_cols {
            m[cur_r][c] = fp_mul(m[cur_r][c], inv_v, p);
        }
        for rr in (cur_r + 1)..m.len() {
            if m[rr][col] != 0 {
                let fac = m[rr][col];
                for c in col..n_cols {
                    let sub = fp_mul(fac, m[cur_r][c], p);
                    m[rr][c] = fp_sub(m[rr][c], sub, p);
                }
            }
        }
        cur_r += 1;
    }
    cur_r
}

/// Try Dual-Annihilator Ternary Annealing at `target_r` for symmetric tensors (`m == n` and `T[i,j,k] == T[j,i,k]`):
/// Any `target_r`-dimensional span of symmetric rank-1 forms containing `T` has a `(D_sym - target_r)`-dimensional
/// annihilator inside `nullspace(T_sym)` (`D_sym = m*(m+1)/2`). Annealing a small ternary matrix `Q` in `{ -2..=2 }`
/// over `nullspace(T_sym)` via Coupled Parallel Tempering discovers exact `target_r` decompositions in milliseconds!
fn try_dual_annihilator_pt(
    spec: &R1csBilinearSpec,
    pool_u: &[Vec<i64>],
    target_r: usize,
    rng: &mut SplitMix64,
) -> Option<(Vec<Vec<i64>>, Vec<Vec<i64>>, Vec<Vec<u64>>, R1csSystem)> {
    if spec.m != spec.n {
        return None;
    }
    let m = spec.m;
    for i in 0..m {
        for j in (i + 1)..m {
            for k in 0..spec.p {
                if spec.target[(i * m + j) * spec.p + k] != spec.target[(j * m + i) * spec.p + k] {
                    return None;
                }
            }
        }
    }

    let p = spec.prime;
    let mut sym_coords = Vec::new();
    for i in 0..m {
        for j in i..m {
            sym_coords.push((i, j));
        }
    }
    let d_sym = sym_coords.len();
    if target_r > d_sym {
        return None;
    }
    let codim = d_sym - target_r;

    let mut t_sym = vec![vec![0u64; d_sym]; spec.p];
    for k in 0..spec.p {
        for (c_idx, &(i, j)) in sym_coords.iter().enumerate() {
            t_sym[k][c_idx] = fp_from_i64(spec.target[(i * m + j) * spec.p + k], p);
        }
    }

    let null_basis = nullspace_fp(&t_sym, d_sym, p);
    let q_dim = null_basis.len();
    if codim > q_dim {
        return None;
    }

    // Project every canonical shift vector `u` onto `null_basis` (`q_dim` field elements per `u`)
    // and sort `pool_u` by Rissanen description length `sum (1 + log2|u_i|)` so sparsest solutions win!
    let mut sorted_pool: Vec<Vec<i64>> = pool_u.to_vec();
    sorted_pool.sort_by_key(|u| {
        u.iter()
            .map(|&x| if x == 0 { 0 } else { 10 + (x.abs() as usize) })
            .sum::<usize>()
    });

    let proj_null: Vec<Vec<u64>> = sorted_pool
        .iter()
        .map(|u| {
            let mut o_sym = vec![0u64; d_sym];
            for (c_idx, &(i, j)) in sym_coords.iter().enumerate() {
                o_sym[c_idx] = fp_from_i64(u[i] * u[j], p);
            }
            null_basis
                .iter()
                .map(|nb| {
                    let mut s = 0u64;
                    for c_idx in 0..d_sym {
                        s = fp_add(s, fp_mul(nb[c_idx], o_sym[c_idx], p), p);
                    }
                    s
                })
                .collect()
        })
        .collect();

    // Special case `codim == q_dim` (e.g. `u256_4limb` at `target_r = 7`, `d_sym = 10, p = 7 => q_dim = 3 = codim`!):
    // `Q` is the entire nullspace `I_{q_dim}`!
    let eval_q = |q_mat: &[Vec<u64>]| -> (usize, Vec<usize>) {
        let mut hits = Vec::new();
        for (ci, pn) in proj_null.iter().enumerate() {
            let mut all_zero = true;
            for row in q_mat {
                let mut dot = 0u64;
                for d_i in 0..q_dim {
                    if row[d_i] != 0 && pn[d_i] != 0 {
                        dot = fp_add(dot, fp_mul(row[d_i], pn[d_i], p), p);
                    }
                }
                if dot != 0 {
                    all_zero = false;
                    break;
                }
            }
            if all_zero {
                hits.push(ci);
            }
        }
        (hits.len(), hits)
    };

    let try_extract_solution =
        |hits: &[usize]| -> Option<(Vec<Vec<i64>>, Vec<Vec<i64>>, Vec<Vec<u64>>, R1csSystem)> {
            if hits.len() < target_r {
                return None;
            }
            // Greedily pick `target_r` linearly independent vectors from `hits` (already sorted by MDL sparsity!)
            let mut chosen_u: Vec<Vec<i64>> = Vec::with_capacity(target_r);
            let mut chosen_rows_fp: Vec<Vec<u64>> = Vec::with_capacity(target_r);
            for &h in hits {
                let u = &sorted_pool[h];
                let mut row16 = vec![0u64; m * m];
                for i in 0..m {
                    for j in 0..m {
                        row16[i * m + j] = fp_from_i64(u[i] * u[j], p);
                    }
                }
                let mut test_mat = chosen_rows_fp.clone();
                test_mat.push(row16.clone());
                if rank_fp(&test_mat, m * m, p) > chosen_rows_fp.len() {
                    chosen_rows_fp.push(row16);
                    chosen_u.push(u.clone());
                    if chosen_u.len() == target_r {
                        break;
                    }
                }
            }
            if chosen_u.len() < target_r {
                return None;
            }
            let chosen_v = chosen_u.clone();
            let w_ex = solve_exact_w_fp(p, m, m, spec.p, &spec.target, &chosen_u, &chosen_v)?;
            let sys = compile_bilinear_to_r1cs_system(spec, &chosen_u, &chosen_v, &w_ex);
            Some((chosen_u, chosen_v, w_ex, sys))
        };

    if codim == 0 {
        let all_hits: Vec<usize> = (0..sorted_pool.len()).collect();
        return try_extract_solution(&all_hits);
    }

    if codim == q_dim {
        let mut id_q = vec![vec![0u64; q_dim]; codim];
        for i in 0..codim {
            id_q[i][i] = 1;
        }
        let (_, hits) = eval_q(&id_q);
        return try_extract_solution(&hits);
    }

    // Coupled Parallel Tempering over ternary/small-integer `codim x q_dim` annihilator matrices `Q`!
    const Q_ALPH: [i64; 5] = [-2, -1, 0, 1, 2];
    let n_rep = 8usize;
    let mut rep_q: Vec<Vec<Vec<u64>>> = Vec::with_capacity(n_rep);
    let mut rep_score: Vec<usize> = Vec::with_capacity(n_rep);
    let mut temps = Vec::with_capacity(n_rep);

    for r in 0..n_rep {
        temps.push(0.25 * (3.0_f64 / 0.25).powf((r as f64) / ((n_rep - 1) as f64)));
        let mut q0 = vec![vec![0u64; q_dim]; codim];
        for i in 0..codim {
            q0[i][(i + r) % q_dim] = 1;
        }
        let (sc, hits) = eval_q(&q0);
        if sc >= target_r {
            if let Some(sol) = try_extract_solution(&hits) {
                return Some(sol);
            }
        }
        rep_q.push(q0);
        rep_score.push(sc);
    }

    for step in 0..600 {
        for r in 0..n_rep {
            let mut cand = rep_q[r].clone();
            let ri = rng.gen_usize(codim);
            let ci = rng.gen_usize(q_dim);
            cand[ri][ci] = fp_from_i64(Q_ALPH[rng.gen_usize(Q_ALPH.len())], p);
            if rank_fp(&cand, q_dim, p) < codim {
                continue;
            }
            let (ns, hits) = eval_q(&cand);
            let ds = (ns as f64) - (rep_score[r] as f64);
            if ds >= 0.0 || rng.gen_f64() < (ds / temps[r]).exp() {
                rep_q[r] = cand;
                rep_score[r] = ns;
                if ns >= target_r {
                    if let Some(sol) = try_extract_solution(&hits) {
                        return Some(sol);
                    }
                }
            }
        }
        if step % 4 == 0 {
            let mut i = (step / 4) % 2;
            while i + 1 < n_rep {
                let b1 = 1.0 / temps[i];
                let b2 = 1.0 / temps[i + 1];
                let e1 = -(rep_score[i] as f64);
                let e2 = -(rep_score[i + 1] as f64);
                let la = (b1 - b2) * (e1 - e2);
                if la >= 0.0 || rng.gen_f64() < la.exp() {
                    rep_q.swap(i, i + 1);
                    rep_score.swap(i, i + 1);
                }
                i += 2;
            }
        }
    }
    None
}
fn basis_and_rem_excluding(
    d: usize,
    t_orth: &[[f64; 16]],
    slot_vecs: &[[f64; 16]],
    skip_slot: usize,
) -> (Vec<[f64; 16]>, Vec<[f64; 16]>, f64) {
    let mut basis: Vec<[f64; 16]> = Vec::with_capacity(slot_vecs.len());
    for (idx_s, sv) in slot_vecs.iter().enumerate() {
        if idx_s == skip_slot {
            continue;
        }
        let mut w = *sv;
        for b in &basis {
            let mut dot = 0.0;
            for i in 0..d {
                dot += w[i] * b[i];
            }
            for i in 0..d {
                w[i] -= dot * b[i];
            }
        }
        let mut n2 = 0.0;
        for i in 0..d {
            n2 += w[i] * w[i];
        }
        if n2 > 1e-11 {
            let inv = 1.0 / n2.sqrt();
            for i in 0..d {
                w[i] *= inv;
            }
            basis.push(w);
        }
    }
    let mut rems = Vec::with_capacity(t_orth.len());
    let mut err = 0.0;
    for tk in t_orth {
        let mut r = *tk;
        for b in &basis {
            let mut dot = 0.0;
            for i in 0..d {
                dot += r[i] * b[i];
            }
            for i in 0..d {
                r[i] -= dot * b[i];
            }
        }
        for i in 0..d {
            err += r[i] * r[i];
        }
        rems.push(r);
    }
    (basis, rems, err)
}

#[inline]
fn eval_candidate_pythagoras(
    d: usize,
    cand_vec: &[f64; 16],
    basis: &[[f64; 16]],
    rems: &[[f64; 16]],
    base_err: f64,
) -> f64 {
    let mut w = *cand_vec;
    for b in basis {
        let mut dot = 0.0;
        for i in 0..d {
            dot += w[i] * b[i];
        }
        for i in 0..d {
            w[i] -= dot * b[i];
        }
    }
    let mut n2 = 0.0;
    for i in 0..d {
        n2 += w[i] * w[i];
    }
    if n2 <= 1e-11 {
        return base_err;
    }
    let mut gain_num = 0.0;
    for r in rems {
        let mut dot = 0.0;
        for i in 0..d {
            dot += r[i] * w[i];
        }
        gain_num += dot * dot;
    }
    (base_err - gain_num / n2).max(0.0)
}

/// Autonomous Coupled Parallel Tempering + Block-Gibbs + Valley-Quench search descending from `naive_mults`
/// down to minimal exact `R*` over `F_p`!
pub fn optimize_r1cs_bilinear_subspace_pt(
    spec: &R1csBilinearSpec,
    seed: u64,
) -> R1csBilinearSolution {
    let d = spec.m * spec.n;
    let mut t_raw = vec![[0.0f64; 16]; spec.p];
    for i in 0..spec.m {
        for j in 0..spec.n {
            for k in 0..spec.p {
                t_raw[k][i * spec.n + j] = spec.target[(i * spec.n + j) * spec.p + k] as f64;
            }
        }
    }
    // Orthonormalize target slices so every output dimension carries equal subspace weight!
    let mut t_orth: Vec<[f64; 16]> = Vec::with_capacity(spec.p);
    for tk in &t_raw {
        let mut w = *tk;
        for b in &t_orth {
            let mut dot = 0.0;
            for i in 0..d {
                dot += w[i] * b[i];
            }
            for i in 0..d {
                w[i] -= dot * b[i];
            }
        }
        let mut n2 = 0.0;
        for i in 0..d {
            n2 += w[i] * w[i];
        }
        if n2 > 1e-11 {
            let inv = 1.0 / n2.sqrt();
            for i in 0..d {
                w[i] *= inv;
            }
            t_orth.push(w);
        }
    }
    let t_slices_vec: Vec<Vec<f64>> = t_orth.iter().map(|arr| arr[..d].to_vec()).collect();

    // Start from the trivial schoolbook basis (`R = spec.naive_mults`, exact mod p)
    let mut best_u: Vec<Vec<i64>> = Vec::new();
    let mut best_v: Vec<Vec<i64>> = Vec::new();
    for i in 0..spec.m {
        for j in 0..spec.n {
            if (0..spec.p).any(|k| spec.target[(i * spec.n + j) * spec.p + k] != 0) {
                let mut ui = vec![0i64; spec.m];
                let mut vj = vec![0i64; spec.n];
                ui[i] = 1;
                vj[j] = 1;
                best_u.push(ui);
                best_v.push(vj);
            }
        }
    }
    let mut best_w = solve_exact_w_fp(spec.prime, spec.m, spec.n, spec.p, &spec.target, &best_u, &best_v)
        .expect("schoolbook basis exact");
    let mut best_sys = compile_bilinear_to_r1cs_system(spec, &best_u, &best_v, &best_w);

    let mut rng = SplitMix64::new(seed);

    let gen_canon_pool = |dim: usize| -> Vec<Vec<i64>> {
        let mut pool = Vec::new();
        let total = 9usize.pow(dim as u32);
        for mut code in 0..total {
            let mut vec = vec![0i64; dim];
            for idx in 0..dim {
                vec[idx] = SHIFT_ALPH[code % 9];
                code /= 9;
            }
            if canon_shift_vec(&mut vec) {
                pool.push(vec);
            }
        }
        pool.sort();
        pool.dedup();
        pool
    };
    let pool_u = gen_canon_pool(spec.m);
    let pool_v = gen_canon_pool(spec.n);

    let make_outer = |u: &[i64], v: &[i64]| -> [f64; 16] {
        let mut arr = [0.0f64; 16];
        for i in 0..spec.m {
            for j in 0..spec.n {
                arr[i * spec.n + j] = (u[i] * v[j]) as f64;
            }
        }
        arr
    };
    let sym_outers: Vec<[f64; 16]> = if spec.m == spec.n {
        pool_u.iter().map(|u| make_outer(u, u)).collect()
    } else {
        Vec::new()
    };

    // Descend rank `target_r` from `spec.reference_karatsuba_mults - 1` down to `max(m, n)`
    // (also deduplicating any identical `(u_r, v_r)` pairs automatically as a true set dictionary D!)
    let start_r = (spec.reference_karatsuba_mults - 1).min(best_u.len() - 1);
    let min_lb = spec.m.max(spec.n);

    for target_r in (min_lb..=start_r).rev() {
        // First run Dual-Annihilator Ternary Parallel Tempering over `nullspace(T)` (finds exact rank-7/rank-5 in < 10 ms!);
        // falls back to primal subspace Block-Gibbs Parallel Tempering for general asymmetric tensors.
        if let Some((du, dv, dw, dsys)) = try_dual_annihilator_pt(spec, &pool_u, target_r, &mut rng) {
            if du.len() < best_u.len() || dsys.mdl_cost < best_sys.mdl_cost - 1e-9 {
                best_u = du;
                best_v = dv;
                best_w = dw;
                best_sys = dsys;
            }
            continue;
        }

        let num_rep = 12usize;
        let max_restarts = if spec.m == 4 { 2 } else { 2 };
        let steps_per_restart = if spec.m == 4 { 400 } else { 300 };

        let t_min = 0.0008_f64;
        let t_max = 0.25_f64;
        let mut betas = Vec::with_capacity(num_rep);
        for rep in 0..num_rep {
            let frac = (rep as f64) / ((num_rep - 1) as f64);
            betas.push(1.0 / (t_min * (t_max / t_min).powf(frac)));
        }

        let mut found_at_rank = false;

        'restart_loop: for _restart in 0..max_restarts {
            let mut rep_u: Vec<Vec<Vec<i64>>> = Vec::with_capacity(num_rep);
            let mut rep_v: Vec<Vec<Vec<i64>>> = Vec::with_capacity(num_rep);
            let mut rep_vecs: Vec<Vec<[f64; 16]>> = Vec::with_capacity(num_rep);
            let mut rep_err: Vec<f64> = Vec::with_capacity(num_rep);

            for _rep in 0..num_rep {
                let mut u0: Vec<Vec<i64>> = Vec::with_capacity(target_r);
                let mut v0: Vec<Vec<i64>> = Vec::with_capacity(target_r);
                let mut vecs0 = Vec::with_capacity(target_r);
                while u0.len() < target_r {
                    let ui = pool_u[rng.gen_usize(pool_u.len())].clone();
                    if u0.contains(&ui) {
                        continue;
                    }
                    let vi = if spec.m == spec.n {
                        ui.clone()
                    } else {
                        pool_v[rng.gen_usize(pool_v.len())].clone()
                    };
                    vecs0.push(make_outer(&ui, &vi));
                    u0.push(ui);
                    v0.push(vi);
                }
                let e0 = subspace_proj_error(spec.m, spec.n, &t_slices_vec, &u0, &v0);
                rep_u.push(u0);
                rep_v.push(v0);
                rep_vecs.push(vecs0);
                rep_err.push(e0);
            }

            for step in 0..steps_per_restart {
                for rep in 0..num_rep {
                    let slot = (step + rep) % target_r;
                    let (b_excl, rems, base_err) =
                        basis_and_rem_excluding(d, &t_orth, &rep_vecs[rep], slot);

                    // Periodic full-pool 1-slot valley quench (every 15 steps on cold replicas `rep < 2` when err < 0.04)
                    let do_quench = rep < 2 && (step % 15 == 14) && rep_err[rep] < 0.04 && spec.m == spec.n;
                    if do_quench {
                        let mut best_ci = None;
                        let mut best_ne = rep_err[rep];
                        for (ci, ovec) in sym_outers.iter().enumerate() {
                            if rep_u[rep].iter().enumerate().any(|(q, uq)| q != slot && uq == &pool_u[ci]) {
                                continue;
                            }
                            let ne = eval_candidate_pythagoras(d, ovec, &b_excl, &rems, base_err);
                            if ne < best_ne - 1e-13 {
                                best_ne = ne;
                                best_ci = Some(ci);
                            }
                        }
                        if let Some(ci) = best_ci {
                            rep_u[rep][slot] = pool_u[ci].clone();
                            rep_v[rep][slot] = pool_u[ci].clone();
                            rep_vecs[rep][slot] = sym_outers[ci];
                            rep_err[rep] = best_ne;
                        }
                    } else {
                        const K_CANDS: usize = 96;
                        let mut cand_u_list: Vec<usize> = Vec::with_capacity(K_CANDS + 1);
                        let mut cand_v_list: Vec<usize> = Vec::with_capacity(K_CANDS + 1);
                        let mut energies = [0.0f64; K_CANDS + 1];

                        energies[0] = rep_err[rep];
                        cand_u_list.push(0);
                        cand_v_list.push(0);

                        let mut min_e = energies[0];
                        let mut actual_len = 1usize;
                        for _ in 0..K_CANDS {
                            let ui_idx = rng.gen_usize(pool_u.len());
                            if rep_u[rep].iter().enumerate().any(|(q, uq)| q != slot && uq == &pool_u[ui_idx]) {
                                continue;
                            }
                            let (vi_idx, ovec) = if spec.m == spec.n && rng.gen_bool(0.92) {
                                (ui_idx, sym_outers[ui_idx])
                            } else {
                                let vi = rng.gen_usize(pool_v.len());
                                (vi, make_outer(&pool_u[ui_idx], &pool_v[vi]))
                            };
                            let ne = eval_candidate_pythagoras(d, &ovec, &b_excl, &rems, base_err);
                            energies[actual_len] = ne;
                            if ne < min_e {
                                min_e = ne;
                            }
                            cand_u_list.push(ui_idx);
                            cand_v_list.push(vi_idx);
                            actual_len += 1;
                        }

                        let beta = betas[rep];
                        let mut weights = [0.0f64; K_CANDS + 1];
                        let mut w_sum = 0.0;
                        for k_i in 0..actual_len {
                            let exponent = (-beta * (energies[k_i] - min_e)).max(-50.0);
                            let w = exponent.exp();
                            weights[k_i] = w;
                            w_sum += w;
                        }
                        let draw = rng.gen_f64() * w_sum;
                        let mut acc = 0.0;
                        let mut chosen = 0usize;
                        for k_i in 0..actual_len {
                            acc += weights[k_i];
                            if draw <= acc {
                                chosen = k_i;
                                break;
                            }
                        }
                        if chosen > 0 {
                            let ui_idx = cand_u_list[chosen];
                            let vi_idx = cand_v_list[chosen];
                            let nu = pool_u[ui_idx].clone();
                            let nv = if spec.m == spec.n && ui_idx == vi_idx {
                                nu.clone()
                            } else {
                                pool_v[vi_idx].clone()
                            };
                            rep_vecs[rep][slot] = make_outer(&nu, &nv);
                            rep_u[rep][slot] = nu;
                            rep_v[rep][slot] = nv;
                            rep_err[rep] = energies[chosen];
                        }
                    }

                    if rep_err[rep] < 1e-10 {
                        // Deduplicate `(u, v)` pairs in dictionary D!
                        let mut dedup_u = Vec::new();
                        let mut dedup_v = Vec::new();
                        for q in 0..target_r {
                            if !dedup_u
                                .iter()
                                .zip(dedup_v.iter())
                                .any(|(du, dv)| du == &rep_u[rep][q] && dv == &rep_v[rep][q])
                            {
                                dedup_u.push(rep_u[rep][q].clone());
                                dedup_v.push(rep_v[rep][q].clone());
                            }
                        }
                        if let Some(w_exact) = solve_exact_w_fp(
                            spec.prime,
                            spec.m,
                            spec.n,
                            spec.p,
                            &spec.target,
                            &dedup_u,
                            &dedup_v,
                        ) {
                            let sys =
                                compile_bilinear_to_r1cs_system(spec, &dedup_u, &dedup_v, &w_exact);
                            if dedup_u.len() < best_u.len() || sys.mdl_cost < best_sys.mdl_cost - 1e-9 {
                                best_u = dedup_u;
                                best_v = dedup_v;
                                best_w = w_exact;
                                best_sys = sys;
                            }
                            found_at_rank = true;
                            break 'restart_loop;
                        }
                    }
                }

                if step % 3 == 0 && num_rep >= 2 {
                    let mut i = (step / 3) % 2;
                    while i + 1 < num_rep {
                        let la = (betas[i] - betas[i + 1]) * (rep_err[i] - rep_err[i + 1]);
                        if la >= 0.0 || rng.gen_f64() < la.exp() {
                            rep_u.swap(i, i + 1);
                            rep_v.swap(i, i + 1);
                            rep_vecs.swap(i, i + 1);
                            rep_err.swap(i, i + 1);
                        }
                        i += 2;
                    }
                }
            }
        }

        if found_at_rank && best_u.len() == target_r {
            let mut improved = true;
            while improved {
                improved = false;
                for slot in 0..target_r {
                    let cur_nnz = best_u[slot].iter().filter(|&&x| x != 0).count()
                        + best_v[slot].iter().filter(|&&x| x != 0).count();
                    if cur_nnz <= 2 {
                        continue;
                    }
                    let slot_vecs_cur: Vec<[f64; 16]> = (0..target_r)
                        .map(|q| make_outer(&best_u[q], &best_v[q]))
                        .collect();
                    let (b_excl, rems, base_err) =
                        basis_and_rem_excluding(d, &t_orth, &slot_vecs_cur, slot);
                    for (ci, cand) in pool_u.iter().enumerate() {
                        if best_u.iter().enumerate().any(|(q, uq)| q != slot && uq == cand) {
                            continue;
                        }
                        let cnnz = 2 * cand.iter().filter(|&&x| x != 0).count();
                        if cnnz > cur_nnz {
                            continue;
                        }
                        if spec.m == spec.n
                            && eval_candidate_pythagoras(d, &sym_outers[ci], &b_excl, &rems, base_err)
                                < 1e-10
                        {
                            let mut try_u = best_u.clone();
                            let mut try_v = best_v.clone();
                            try_u[slot] = cand.clone();
                            try_v[slot] = cand.clone();
                            if let Some(w_ex) = solve_exact_w_fp(
                                spec.prime,
                                spec.m,
                                spec.n,
                                spec.p,
                                &spec.target,
                                &try_u,
                                &try_v,
                            ) {
                                let sys = compile_bilinear_to_r1cs_system(spec, &try_u, &try_v, &w_ex);
                                if sys.mdl_cost < best_sys.mdl_cost - 1e-9 {
                                    best_u = try_u;
                                    best_v = try_v;
                                    best_w = w_ex;
                                    best_sys = sys;
                                    improved = true;
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        } else if !found_at_rank && best_u.len() < spec.reference_karatsuba_mults {
            // Already beat reference Karatsuba and confirmed `target_r` unreachable -> stop cleanly!
            break;
        }
    }

    R1csBilinearSolution {
        rank: best_u.len(),
        u: best_u,
        v: best_v,
        w_fp: best_w,
        r1cs: best_sys,
    }
}

// ============================================================================
// Benchmark Builders for Suites 2, 3, and 4
// ============================================================================

pub fn build_eth_zkvm_discrete_bilinear_specs() -> Vec<BilinearSpec> {
    let mut specs = Vec::new();

    // 1. Plonky3 / leanVM WHIR Quartic Extension F_{p^4} = F_p[X]/(X^4 - 3) (Unit-Ternary Tower MDL: 16 -> 9)
    {
        let mut target = vec![0i8; 4 * 4 * 4];
        for i in 0..4 {
            for j in 0..4 {
                let c = if i + j >= 4 { 3 } else { 1 };
                target[(i * 4 + j) * 4 + ((i + j) % 4)] = c;
            }
        }
        specs.push(BilinearSpec {
            name: "fp4_koalabear_tower_mdl",
            description: "Plonky3 / leanVM WHIR quartic extension F_p[X]/(X^4 - 3) (unit-ternary MDL: 16 -> 9 nested Karatsuba)",
            m: 4,
            n: 4,
            p: 4,
            a_names: vec!["a0".into(), "a1".into(), "a2".into(), "a3".into()],
            b_names: vec!["b0".into(), "b1".into(), "b2".into(), "b3".into()],
            f_names: vec!["c0".into(), "c1".into(), "c2".into(), "c3".into()],
            target,
            domain: TowerDomain::TernaryExtSmallW,
            wire_mode: WireMode::TwoPartLinearCse,
            steps_per_replica: 6_500,
            reference_karatsuba_mults: Some(9),
        });
    }

    // Helper: Wiedemann Binary Tower F_{2^4} = F_2[x0, x1] / (x0^2 + x0 + 1, x1^2 + x1*x0 + 1)
    // Basis: e0 = 1, e1 = x0, e2 = x1, e3 = x0*x1
    let binius_gf16_target = || -> Vec<i8> {
        let mut t = vec![0i8; 4 * 4 * 4];
        let mut set = |i: usize, j: usize, outs: &[usize]| {
            for &k in outs {
                t[(i * 4 + j) * 4 + k] ^= 1;
            }
        };
        // e0 * ej = ej; ei * e0 = ei
        for j in 0..4 {
            set(0, j, &[j]);
        }
        for i in 1..4 {
            set(i, 0, &[i]);
        }
        // e1 * e1 = x0^2 = 1 + x0 = e0 + e1
        set(1, 1, &[0, 1]);
        // e1 * e2 = e2 * e1 = x0*x1 = e3
        set(1, 2, &[3]);
        set(2, 1, &[3]);
        // e1 * e3 = e3 * e1 = x0^2*x1 = (1 + x0)*x1 = e2 + e3
        set(1, 3, &[2, 3]);
        set(3, 1, &[2, 3]);
        // e2 * e2 = x1^2 = 1 + x0*x1 = e0 + e3
        set(2, 2, &[0, 3]);
        // e2 * e3 = e3 * e2 = x0*x1^2 = x0 + x1 + x0*x1 = e1 + e2 + e3
        set(2, 3, &[1, 2, 3]);
        set(3, 2, &[1, 2, 3]);
        // e3 * e3 = x0^2*x1^2 = 1 + x0 + x1 = e0 + e1 + e2
        set(3, 3, &[0, 1, 2]);
        t
    };

    // 2. Binary leanVM / Binius Wiedemann Tower F_{2^4} (1-Part Raw Wire MDL: 16 -> 9 ANDs)
    specs.push(BilinearSpec {
        name: "binius_gf2_4_1part_mdl",
        description: "Binary leanVM / Binius Wiedemann tower F_{2^4} over F_2 (1-Part raw wire MDL: 16 -> 9 ANDs)",
        m: 4,
        n: 4,
        p: 4,
        a_names: vec!["a0".into(), "a1".into(), "a2".into(), "a3".into()],
        b_names: vec!["b0".into(), "b1".into(), "b2".into(), "b3".into()],
        f_names: vec!["c0".into(), "c1".into(), "c2".into(), "c3".into()],
        target: binius_gf16_target(),
        domain: TowerDomain::Gf2,
        wire_mode: WireMode::OnePartRawNnz,
        steps_per_replica: 12_000,
        reference_karatsuba_mults: Some(9),
    });

    // 3. Binary leanVM / Binius Wiedemann Tower F_{2^4} (2-Part Paar XOR-CSE MDL: 16 -> 9 ANDs + minimal shared XORs)
    specs.push(BilinearSpec {
        name: "binius_gf2_4_2part_xor_mdl",
        description: "Binary leanVM / Binius Wiedemann tower F_{2^4} over F_2 (2-Part Paar XOR-CSE MDL: 16 -> 9 ANDs + shared XORs)",
        m: 4,
        n: 4,
        p: 4,
        a_names: vec!["a0".into(), "a1".into(), "a2".into(), "a3".into()],
        b_names: vec!["b0".into(), "b1".into(), "b2".into(), "b3".into()],
        f_names: vec!["c0".into(), "c1".into(), "c2".into(), "c3".into()],
        target: binius_gf16_target(),
        domain: TowerDomain::Gf2,
        wire_mode: WireMode::TwoPartLinearCse,
        steps_per_replica: 16_000,
        reference_karatsuba_mults: Some(9),
    });

    // 4. Legacy EVM 256-Bit Compatibility: 4-Limb BigInt Cauchy Product (Unit-Ternary MDL: 16 -> 9 Karatsuba)
    {
        let mut target = vec![0i8; 4 * 4 * 7];
        for i in 0..4 {
            for j in 0..4 {
                target[(i * 4 + j) * 7 + (i + j)] = 1;
            }
        }
        specs.push(BilinearSpec {
            name: "evm_u256_4limb_karatsuba_mdl",
            description: "Legacy EVM U256/U128 4-limb big-integer Cauchy convolution (unit-ternary MDL: 16 -> 9 mults)",
            m: 4,
            n: 4,
            p: 7,
            a_names: vec!["a0".into(), "a1".into(), "a2".into(), "a3".into()],
            b_names: vec!["b0".into(), "b1".into(), "b2".into(), "b3".into()],
            f_names: (0..7).map(|k| format!("c{}", k)).collect(),
            target,
            domain: TowerDomain::TernaryInt,
            wire_mode: WireMode::TwoPartLinearCse,
            steps_per_replica: 6_500,
            reference_karatsuba_mults: Some(9),
        });
    }

    // 5. EIP-197 BN254 Pairing Precompile F_{p^2} = F_p[u]/(u^2 + 1): 4 -> 3 mults + 5 adds
    {
        let mut target = vec![0i8; 2 * 2 * 2];
        target[(0 * 2 + 0) * 2 + 0] = 1;
        target[(1 * 2 + 1) * 2 + 0] = -1;
        target[(0 * 2 + 1) * 2 + 1] = 1;
        target[(1 * 2 + 0) * 2 + 1] = 1;
        specs.push(BilinearSpec {
            name: "eip197_bn254_fp2",
            description: "EIP-197 BN254 quadratic tower F_{p^2} = F_p[u]/(u^2 + 1): 4 -> 3 mults, 5 adds",
            m: 2,
            n: 2,
            p: 2,
            a_names: vec!["a0".into(), "a1".into()],
            b_names: vec!["b0".into(), "b1".into()],
            f_names: vec!["c0".into(), "c1".into()],
            target,
            domain: TowerDomain::TernaryInt,
            wire_mode: WireMode::TwoPartLinearCse,
            steps_per_replica: 2_500,
            reference_karatsuba_mults: Some(3),
        });
    }

    // 6. EIP-197 BN254 Cubic Tower F_{p^3} = F_p[v]/(v^3 - 2) (Unit-Ternary MDL: 9 -> 6 mults)
    {
        let mut target = vec![0i8; 3 * 3 * 3];
        for i in 0..3 {
            for j in 0..3 {
                let c = if i + j >= 3 { 2 } else { 1 };
                target[(i * 3 + j) * 3 + ((i + j) % 3)] = c;
            }
        }
        specs.push(BilinearSpec {
            name: "eip197_bn254_fp3_karatsuba",
            description: "EIP-197 cubic extension F_p[v]/(v^3 - 2) (unit-ternary MDL: 9 -> 6 Karatsuba mults)",
            m: 3,
            n: 3,
            p: 3,
            a_names: vec!["a0".into(), "a1".into(), "a2".into()],
            b_names: vec!["b0".into(), "b1".into(), "b2".into()],
            f_names: vec!["c0".into(), "c1".into(), "c2".into()],
            target,
            domain: TowerDomain::TernaryExtSmallW,
            wire_mode: WireMode::TwoPartLinearCse,
            steps_per_replica: 6_000,
            reference_karatsuba_mults: Some(6),
        });
    }

    specs
}

pub fn build_eth_zkvm_r1cs_bilinear_specs() -> Vec<R1csBilinearSpec> {
    let mut specs = Vec::new();

    // 1. Plonky3 / leanVM WHIR Quartic Extension F_{p^4} = F_p[X]/(X^4 - 3) over KoalaBear (R1CS Witness MDL: 16 -> 7!)
    {
        let mut target = vec![0i64; 4 * 4 * 4];
        for i in 0..4 {
            for j in 0..4 {
                let c = if i + j >= 4 { 3 } else { 1 };
                target[(i * 4 + j) * 4 + ((i + j) % 4)] = c;
            }
        }
        specs.push(R1csBilinearSpec {
            name: "fp4_koalabear_r1cs_7mult",
            description: "Plonky3 / leanVM WHIR quartic extension F_p[X]/(X^4 - 3) over KoalaBear (R1CS witness MDL: 16 -> 7 mults, -22.2% vs Plonky3 9-mult!)",
            prime: KOALABEAR_P,
            prime_name: "KoalaBear",
            m: 4,
            n: 4,
            p: 4,
            a_names: vec!["a0".into(), "a1".into(), "a2".into(), "a3".into()],
            b_names: vec!["b0".into(), "b1".into(), "b2".into(), "b3".into()],
            f_names: vec!["c0".into(), "c1".into(), "c2".into(), "c3".into()],
            target,
            naive_mults: 16,
            reference_karatsuba_mults: 9,
        });
    }

    // 2. Legacy EVM U256/U128 4-Limb Cauchy Convolution over KoalaBear (R1CS Witness MDL: 16 -> 7 Toom-4!)
    {
        let mut target = vec![0i64; 4 * 4 * 7];
        for i in 0..4 {
            for j in 0..4 {
                target[(i * 4 + j) * 7 + (i + j)] = 1;
            }
        }
        specs.push(R1csBilinearSpec {
            name: "evm_u256_4limb_toom4_r1cs",
            description: "Legacy EVM U256 4-limb big-integer Cauchy convolution over KoalaBear (R1CS witness MDL: 16 -> 7 mults, -22.2% vs 9-mult Karatsuba!)",
            prime: KOALABEAR_P,
            prime_name: "KoalaBear",
            m: 4,
            n: 4,
            p: 7,
            a_names: vec!["a0".into(), "a1".into(), "a2".into(), "a3".into()],
            b_names: vec!["b0".into(), "b1".into(), "b2".into(), "b3".into()],
            f_names: (0..7).map(|k| format!("c{}", k)).collect(),
            target,
            naive_mults: 16,
            reference_karatsuba_mults: 9,
        });
    }

    // 3. EIP-197 Cubic Tower F_p[v]/(v^3 - 2) over KoalaBear (R1CS Witness MDL: 9 -> 5 mults!)
    {
        let mut target = vec![0i64; 3 * 3 * 3];
        for i in 0..3 {
            for j in 0..3 {
                let c = if i + j >= 3 { 2 } else { 1 };
                target[(i * 3 + j) * 3 + ((i + j) % 3)] = c;
            }
        }
        specs.push(R1csBilinearSpec {
            name: "eip197_bn254_fp3_toom3_r1cs",
            description: "EIP-197 cubic extension F_p[v]/(v^3 - 2) over KoalaBear (R1CS witness MDL: 9 -> 5 mults, -16.7% vs 6-mult Karatsuba!)",
            prime: KOALABEAR_P,
            prime_name: "KoalaBear",
            m: 3,
            n: 3,
            p: 3,
            a_names: vec!["a0".into(), "a1".into(), "a2".into()],
            b_names: vec!["b0".into(), "b1".into(), "b2".into()],
            f_names: vec!["c0".into(), "c1".into(), "c2".into()],
            target,
            naive_mults: 9,
            reference_karatsuba_mults: 6,
        });
    }

    specs
}

pub fn format_i64_linform(coeffs: &[i64], names: &[String]) -> String {
    let mut parts = Vec::new();
    for (i, &c) in coeffs.iter().enumerate() {
        if c == 0 {
            continue;
        }
        if parts.is_empty() {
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

pub fn format_i8_linform(coeffs: &[i8], names: &[String], is_gf2: bool) -> String {
    if is_gf2 {
        let mut parts = Vec::new();
        for (i, &c) in coeffs.iter().enumerate() {
            if c != 0 {
                if parts.is_empty() {
                    parts.push(names[i].clone());
                } else {
                    parts.push(format!("^ {}", names[i]));
                }
            }
        }
        if parts.is_empty() { "0".into() } else { parts.join(" ") }
    } else {
        let v64: Vec<i64> = coeffs.iter().map(|&x| x as i64).collect();
        format_i64_linform(&v64, names)
    }
}
