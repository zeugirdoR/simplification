//! Module 2: Scattering Amplitudes — Spinor-Helicity & The Parke–Taylor Miracle.
//!
//! Implements exact 2-component holomorphic spinor angle-bracket rational algebra (`<i j> = -<j i>`,
//! `<i i> = 0`) with the bidirectional 3-term cyclic **Schouten Identity**:
//!   `<i j><k l> = <i k><j l> - <i l><j k>`  (`1 <-> 2` uphill split / merge!)
//! and common-denominator spurious-pole cancellation on multi-channel BCFW/eikonal expansions of
//! **4-gluon, 5-gluon, and 6-gluon MHV tree amplitudes**.
#![allow(dead_code)]

use crate::common::{
    json_escape, run_greedy, run_parallel_tempering, AnnealDomain, BigRat, FastRng, PtConfig,
};
use std::collections::BTreeMap;
use std::hash::{Hash, Hasher};

#[derive(Clone, Debug)]
pub struct SpinorTable {
    pub n_legs: usize,
    pub pairs: Vec<(u8, u8)>, // 1-indexed `(i, j)` with `1 <= i < j <= n_legs`
    pair_idx: Vec<Vec<Option<(usize, i8)>>>,
}

impl SpinorTable {
    pub fn new(n_legs: usize) -> Self {
        let mut pairs = Vec::new();
        let mut pair_idx = vec![vec![None; n_legs + 1]; n_legs + 1];
        for i in 1..=n_legs {
            for j in (i + 1)..=n_legs {
                let idx = pairs.len();
                pairs.push((i as u8, j as u8));
                pair_idx[i][j] = Some((idx, 1));
                pair_idx[j][i] = Some((idx, -1));
            }
        }
        Self {
            n_legs,
            pairs,
            pair_idx,
        }
    }

    #[inline]
    pub fn num_pairs(&self) -> usize {
        self.pairs.len()
    }

    #[inline]
    pub fn lookup(&self, i: u8, j: u8) -> Option<(usize, i8)> {
        self.pair_idx[i as usize][j as usize]
    }
}

/// Canonical rational spinor expression `N / D` where:
/// - `num`: sparse polynomial of angle-bracket monomials `exps[0..num_pairs]` -> `BigRat`
/// - `den`: monomial of angle-bracket powers `den[0..num_pairs]`
/// Automatically cancels any common `<i j>` factor dividing every term of `num` and `den` (`quench`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SpinorRatExpr {
    pub num: BTreeMap<Vec<u8>, BigRat>,
    pub den: Vec<u8>,
}

impl SpinorRatExpr {
    pub fn zero(np: usize) -> Self {
        Self {
            num: BTreeMap::new(),
            den: vec![0u8; np],
        }
    }

    /// Construct a single channel fraction `coeff * prod(<num_brackets>) / prod(<den_brackets>)`.
    pub fn from_channel(
        tbl: &SpinorTable,
        mut coeff: BigRat,
        num_brs: &[(u8, u8)],
        den_brs: &[(u8, u8)],
    ) -> Self {
        let np = tbl.num_pairs();
        let mut n_exp = vec![0u8; np];
        let mut d_exp = vec![0u8; np];
        for &(i, j) in num_brs {
            if let Some((idx, sgn)) = tbl.lookup(i, j) {
                if sgn < 0 {
                    coeff = coeff.neg();
                }
                n_exp[idx] += 1;
            } else {
                return Self::zero(np);
            }
        }
        for &(i, j) in den_brs {
            let (idx, sgn) = tbl.lookup(i, j).expect("Zero spinor bracket in denominator!");
            if sgn < 0 {
                coeff = coeff.neg();
            }
            d_exp[idx] += 1;
        }
        let mut num = BTreeMap::new();
        if !coeff.is_zero() {
            num.insert(n_exp, coeff);
        }
        let mut out = Self { num, den: d_exp };
        out.quench();
        out
    }

    /// Cancel any angle-bracket power dividing both `den` and EVERY monomial in `num`.
    pub fn quench(&mut self) {
        self.num.retain(|_, c| !c.is_zero());
        if self.num.is_empty() {
            for x in &mut self.den {
                *x = 0;
            }
            return;
        }
        let np = self.den.len();
        let mut cancel = vec![0u8; np];
        let mut any_cancel = false;
        for b in 0..np {
            if self.den[b] == 0 {
                continue;
            }
            let min_n = self.num.keys().map(|e| e[b]).min().unwrap_or(0);
            let c = self.den[b].min(min_n);
            if c > 0 {
                cancel[b] = c;
                any_cancel = true;
            }
        }
        if any_cancel {
            for b in 0..np {
                self.den[b] -= cancel[b];
            }
            let mut next_num = BTreeMap::new();
            for (mut e, c) in std::mem::take(&mut self.num) {
                for b in 0..np {
                    e[b] -= cancel[b];
                }
                next_num.insert(e, c);
            }
            self.num = next_num;
        }
    }

    /// Add two spinor rational fractions over their exact LCM angle-bracket denominator!
    pub fn add(&self, rhs: &Self) -> Self {
        let np = self.den.len();
        if self.num.is_empty() {
            return rhs.clone();
        }
        if rhs.num.is_empty() {
            return self.clone();
        }
        let mut lcm_den = vec![0u8; np];
        for b in 0..np {
            lcm_den[b] = self.den[b].max(rhs.den[b]);
        }
        let mut num: BTreeMap<Vec<u8>, BigRat> = BTreeMap::new();
        for (e, &c) in &self.num {
            let mut ne = e.clone();
            for b in 0..np {
                ne[b] += lcm_den[b] - self.den[b];
            }
            let entry = num.entry(ne).or_insert(BigRat::ZERO);
            *entry = entry.add(c);
        }
        for (e, &c) in &rhs.num {
            let mut ne = e.clone();
            for b in 0..np {
                ne[b] += lcm_den[b] - rhs.den[b];
            }
            let entry = num.entry(ne).or_insert(BigRat::ZERO);
            *entry = entry.add(c);
        }
        let mut out = Self { num, den: lcm_den };
        out.quench();
        out
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        let np = self.den.len();
        if self.num.is_empty() || rhs.num.is_empty() {
            return Self::zero(np);
        }
        let mut den = vec![0u8; np];
        for b in 0..np {
            den[b] = self.den[b] + rhs.den[b];
        }
        let mut num: BTreeMap<Vec<u8>, BigRat> = BTreeMap::new();
        for (ea, &ca) in &self.num {
            for (eb, &cb) in &rhs.num {
                let mut ec = vec![0u8; np];
                for b in 0..np {
                    ec[b] = ea[b] + eb[b];
                }
                let entry = num.entry(ec).or_insert(BigRat::ZERO);
                *entry = entry.add(ca.mul(cb));
            }
        }
        let mut out = Self { num, den };
        out.quench();
        out
    }

    pub fn num_terms(&self) -> usize {
        self.num.len()
    }

    pub fn den_degree(&self) -> usize {
        self.den.iter().map(|&x| x as usize).sum()
    }

    /// Format using `<ij>` spinor notation (and standard cyclic Parke-Taylor display when single term).
    pub fn to_spinor_str(&self, tbl: &SpinorTable) -> String {
        if self.num.is_empty() {
            return "0".to_string();
        }
        let fmt_mono = |exps: &[u8]| -> String {
            let mut parts = Vec::new();
            for (b, &pw) in exps.iter().enumerate() {
                if pw > 0 {
                    let (i, j) = tbl.pairs[b];
                    if pw == 1 {
                        parts.push(format!("<{}{}>", i, j));
                    } else {
                        parts.push(format!("<{}{}>^{}", i, j, pw));
                    }
                }
            }
            if parts.is_empty() {
                "1".to_string()
            } else {
                parts.join("")
            }
        };

        let mut n_parts = Vec::new();
        for (idx, (e, c)) in self.num.iter().enumerate() {
            let ms = fmt_mono(e);
            if idx == 0 {
                if c.is_one() {
                    n_parts.push(ms);
                } else if c.is_neg_one() {
                    n_parts.push(format!("-{}", ms));
                } else if ms == "1" {
                    n_parts.push(format!("{}", c));
                } else {
                    n_parts.push(format!("{}*{}", c, ms));
                }
            } else {
                let ac = c.abs();
                let op = if c.num < 0 { " - " } else { " + " };
                if ac.is_one() {
                    n_parts.push(format!("{}{}", op, ms));
                } else if ms == "1" {
                    n_parts.push(format!("{}{}", op, ac));
                } else {
                    n_parts.push(format!("{}{}*{}", op, ac, ms));
                }
            }
        }
        let n_str = if self.num.len() > 1 {
            format!("({})", n_parts.concat())
        } else {
            n_parts.concat()
        };
        let d_str = fmt_mono(&self.den);
        if d_str == "1" {
            n_str
        } else {
            format!("{} / ({})", n_str, d_str)
        }
    }

    /// Format as valid SymPy Python expression using `s_ij` symbols (`s_12`, `s_23`, ...) for `verify_physics_chem.py`!
    pub fn to_sympy_str(&self, tbl: &SpinorTable) -> String {
        if self.num.is_empty() {
            return "0".to_string();
        }
        let fmt_mono = |exps: &[u8]| -> String {
            let mut parts = Vec::new();
            for (b, &pw) in exps.iter().enumerate() {
                if pw > 0 {
                    let (i, j) = tbl.pairs[b];
                    if pw == 1 {
                        parts.push(format!("s_{}{}", i, j));
                    } else {
                        parts.push(format!("s_{}{}**{}", i, j, pw));
                    }
                }
            }
            if parts.is_empty() {
                "1".to_string()
            } else {
                parts.join("*")
            }
        };

        let mut n_parts = Vec::new();
        for (idx, (e, c)) in self.num.iter().enumerate() {
            let ms = fmt_mono(e);
            let c_py = if c.den == 1 {
                format!("{}", c.num)
            } else {
                format!("Rational({},{})", c.num, c.den)
            };
            if idx == 0 {
                if ms == "1" {
                    n_parts.push(c_py);
                } else if c.is_one() {
                    n_parts.push(ms);
                } else if c.is_neg_one() {
                    n_parts.push(format!("-{}", ms));
                } else {
                    n_parts.push(format!("{}*{}", c_py, ms));
                }
            } else {
                let ac = c.abs();
                let op = if c.num < 0 { " - " } else { " + " };
                let ac_py = if ac.den == 1 {
                    format!("{}", ac.num)
                } else {
                    format!("Rational({},{})", ac.num, ac.den)
                };
                if ms == "1" {
                    n_parts.push(format!("{}{}", op, ac_py));
                } else if ac.is_one() {
                    n_parts.push(format!("{}{}", op, ms));
                } else {
                    n_parts.push(format!("{}{}*{}", op, ac_py, ms));
                }
            }
        }
        let n_str = format!("({})", n_parts.concat());
        let d_str = fmt_mono(&self.den);
        if d_str == "1" {
            n_str
        } else {
            format!("({})/({})", n_str, d_str)
        }
    }
}

pub struct SpinorHelicityDomain {
    pub tbl: SpinorTable,
}

impl SpinorHelicityDomain {
    pub fn new(n_legs: usize) -> Self {
        Self {
            tbl: SpinorTable::new(n_legs),
        }
    }

    /// Apply 1-to-2 Schouten split on monomial `exps` at disjoint bracket indices `(b1, b2)`:
    /// For sorted `i < j < k < l`:
    /// `<ij><kl> - <ik><jl> + <il><jk> = 0`!
    pub fn schouten_split_pair(
        &self,
        exps: &[u8],
        b1: usize,
        b2: usize,
    ) -> Option<((Vec<u8>, i8), (Vec<u8>, i8))> {
        if b1 == b2 || exps[b1] == 0 || exps[b2] == 0 {
            return None;
        }
        let (a1, a2) = self.tbl.pairs[b1];
        let (c1, c2) = self.tbl.pairs[b2];
        if a1 == c1 || a1 == c2 || a2 == c1 || a2 == c2 {
            return None;
        }
        let mut legs = [a1, a2, c1, c2];
        legs.sort_unstable();
        let [i, j, k, l] = legs;

        let p_ij = self.tbl.lookup(i, j)?.0;
        let p_kl = self.tbl.lookup(k, l)?.0;
        let p_ik = self.tbl.lookup(i, k)?.0;
        let p_jl = self.tbl.lookup(j, l)?.0;
        let p_il = self.tbl.lookup(i, l)?.0;
        let p_jk = self.tbl.lookup(j, k)?.0;

        let mut base = exps.to_vec();
        base[b1] -= 1;
        base[b2] -= 1;

        let pair_set = if b1 < b2 { (b1, b2) } else { (b2, b1) };
        let s_ijkl = if p_ij < p_kl { (p_ij, p_kl) } else { (p_kl, p_ij) };
        let s_ikjl = if p_ik < p_jl { (p_ik, p_jl) } else { (p_jl, p_ik) };
        let s_iljk = if p_il < p_jk { (p_il, p_jk) } else { (p_jk, p_il) };

        if pair_set == s_ijkl {
            // <ij><kl> = + <ik><jl> - <il><jk>
            let mut m1 = base.clone();
            m1[p_ik] += 1;
            m1[p_jl] += 1;
            let mut m2 = base;
            m2[p_il] += 1;
            m2[p_jk] += 1;
            Some(((m1, 1), (m2, -1)))
        } else if pair_set == s_ikjl {
            // <ik><jl> = + <ij><kl> + <il><jk>
            let mut m1 = base.clone();
            m1[p_ij] += 1;
            m1[p_kl] += 1;
            let mut m2 = base;
            m2[p_il] += 1;
            m2[p_jk] += 1;
            Some(((m1, 1), (m2, 1)))
        } else if pair_set == s_iljk {
            // <il><jk> = + <ik><jl> - <ij><kl>
            let mut m1 = base.clone();
            m1[p_ik] += 1;
            m1[p_jl] += 1;
            let mut m2 = base;
            m2[p_ij] += 1;
            m2[p_kl] += 1;
            Some(((m1, 1), (m2, -1)))
        } else {
            None
        }
    }

    /// Apply a single Schouten rewrite on `coeff * exps` inside `state`!
    fn apply_schouten_at(&self, state: &SpinorRatExpr, exps: &[u8], b1: usize, b2: usize) -> Option<SpinorRatExpr> {
        let &coeff = state.num.get(exps)?;
        let ((m1, s1), (m2, s2)) = self.schouten_split_pair(exps, b1, b2)?;
        let mut next_num = state.num.clone();
        next_num.remove(exps);
        let c1 = if s1 > 0 { coeff } else { coeff.neg() };
        let c2 = if s2 > 0 { coeff } else { coeff.neg() };
        *next_num.entry(m1).or_insert(BigRat::ZERO) = next_num.get(&m1).copied().unwrap_or(BigRat::ZERO).add(c1);
        *next_num.entry(m2).or_insert(BigRat::ZERO) = next_num.get(&m2).copied().unwrap_or(BigRat::ZERO).add(c2);
        let mut out = SpinorRatExpr {
            num: next_num,
            den: state.den.clone(),
        };
        out.quench();
        Some(out)
    }
}

impl AnnealDomain for SpinorHelicityDomain {
    type State = SpinorRatExpr;

    fn energy(&self, state: &Self::State) -> f64 {
        if state.num.is_empty() {
            return 1.0;
        }
        let mut e = 0.0;
        // Denominator brackets (spurious poles cost heavily in rational MDL!)
        for &pw in &state.den {
            if pw > 0 {
                e += 4.5 * (pw as f64);
            }
        }
        // Numerator polynomial terms
        for (idx, (exps, coeff)) in state.num.iter().enumerate() {
            if idx > 0 {
                e += 2.0; // `+` / `-`
            }
            e += coeff.mdl_bits();
            let deg: u32 = exps.iter().map(|&x| x as u32).sum();
            e += 3.0 * (deg as f64);
        }
        e
    }

    fn state_hash(&self, state: &Self::State) -> u64 {
        let mut h = std::collections::hash_map::DefaultHasher::new();
        state.den.hash(&mut h);
        for (k, v) in &state.num {
            k.hash(&mut h);
            v.hash(&mut h);
        }
        h.finish()
    }

    fn neighbors(&self, state: &Self::State, temp: f64, rng: &mut FastRng) -> Vec<(String, Self::State)> {
        if state.num.is_empty() {
            return Vec::new();
        }
        let np = self.tbl.num_pairs();
        let keys: Vec<Vec<u8>> = state.num.keys().cloned().collect();
        let mut out = Vec::new();

        // 1. Pole-targeted Schouten moves (100% blind to cyclic leg order!):
        //    Pick ANY denominator pole `p_pole = <u v>` uniformly (or scan all active poles) that does
        //    not yet divide every numerator term, find a term missing `<u v>` that contains `<u r><v s>`,
        //    and apply the `1 -> 2` Schouten identity `<u r><v s> -> +- <u v><r s> +- <u s><v r>`.
        //    True physical poles have non-zero collinear residues so `<u v>` can never divide the full
        //    numerator; spurious poles have zero residue so pure MDL minimization cancels them automatically!
        let mut active_poles: Vec<usize> = (0..np).filter(|&b| state.den[b] > 0).collect();
        if temp > 0.0 && active_poles.len() > 1 {
            // Fisher-Yates uniform shuffle using `rng` (zero cyclic-order bias!)
            for idx in (1..active_poles.len()).rev() {
                let sw = rng.gen_range(idx + 1);
                active_poles.swap(idx, sw);
            }
        }
        let pole_limit = if temp == 0.0 {
            active_poles.len()
        } else {
            6.min(active_poles.len())
        };

        for &pole_b in active_poles.iter().take(pole_limit) {
            let (pu, pv) = self.tbl.pairs[pole_b];
            let missing_terms: Vec<&Vec<u8>> = keys.iter().filter(|e| e[pole_b] == 0).collect();
            for &m_exp in missing_terms.iter().take(8) {
                // Find `<pu, r>` and `<pv, s>` in `m_exp`
                let present: Vec<usize> = (0..np).filter(|&b| m_exp[b] > 0).collect();
                for i1 in 0..present.len() {
                    let b1 = present[i1];
                    let (x1, y1) = self.tbl.pairs[b1];
                    if x1 != pu && y1 != pu && x1 != pv && y1 != pv {
                        continue;
                    }
                    for i2 in (i1 + 1)..present.len() {
                        let b2 = present[i2];
                        let (x2, y2) = self.tbl.pairs[b2];
                        let has_u = x1 == pu || y1 == pu || x2 == pu || y2 == pu;
                        let has_v = x1 == pv || y1 == pv || x2 == pv || y2 == pv;
                        if has_u && has_v {
                            if let Some(ns) = self.apply_schouten_at(state, m_exp, b1, b2) {
                                out.push(("schouten_pole_target".to_string(), ns));
                            }
                        }
                    }
                }
            }
        }

        // 2. General random / exhaustive local `1 <-> 2` Schouten moves on numerator terms
        let sample_budget = if keys.len() <= 6 && temp < 0.01 {
            keys.len()
        } else {
            8.min(keys.len())
        };
        for _ in 0..sample_budget {
            let m_exp = &keys[rng.gen_range(keys.len())];
            let present: Vec<usize> = (0..np).filter(|&b| m_exp[b] > 0).collect();
            if present.len() < 2 {
                continue;
            }
            for _ in 0..4 {
                let b1 = present[rng.gen_range(present.len())];
                let b2 = present[rng.gen_range(present.len())];
                if b1 != b2 {
                    if let Some(ns) = self.apply_schouten_at(state, m_exp, b1, b2) {
                        out.push(("schouten_1_to_2".to_string(), ns));
                    }
                }
            }
        }

        // For deterministic Greedy (`temp == 0.0`) or small numerators, also scan all 1-step Schouten moves
        // on up to 10 terms so Greedy is a 100% fair, exhaustive 1-step steepest-descent Schouten baseline!
        if temp == 0.0 && keys.len() <= 14 {
            for m_exp in &keys {
                let present: Vec<usize> = (0..np).filter(|&b| m_exp[b] > 0).collect();
                for i1 in 0..present.len() {
                    for i2 in (i1 + 1)..present.len() {
                        if let Some(ns) = self.apply_schouten_at(state, m_exp, present[i1], present[i2]) {
                            out.push(("schouten_exact_1step".to_string(), ns));
                        }
                    }
                }
            }
        }

        out
    }
}

/// Construct `n`-gluon MHV multi-term spinor amplitude expansions:
/// - `scramble_steps == 0`: Pure recursive QCD soft-eikonal / BCFW channel decomposition put over common
///   LCM denominator (with genuine spurious non-cyclic poles `<13>, <24>, ...` and zero artificial scrambling).
/// - `scramble_steps > 0`: Deterministic `scramble_steps` forward `1 -> 2` Schouten rewrites applied to
///   numerator terms before common-factor reduction (explicitly labeled as a Schouten stress test).
fn build_mhv_bcfw_expansion(
    n_legs: usize,
    scramble_steps: usize,
) -> (SpinorHelicityDomain, usize, SpinorRatExpr) {
    let dom = SpinorHelicityDomain::new(n_legs);
    let tbl = &dom.tbl;

    let mut den_brs: Vec<(u8, u8)> = Vec::new();
    for i in 2..n_legs {
        den_brs.push((i as u8, (i + 1) as u8));
    }
    den_brs.push((n_legs as u8, 1));

    #[derive(Clone)]
    struct RawChannel {
        coeff: BigRat,
        num: Vec<(u8, u8)>,
        den: Vec<(u8, u8)>,
    }

    let split_eikonal = |chs: Vec<RawChannel>, a: u8, b: u8, c: u8, x: u8| -> Vec<RawChannel> {
        let mut next = Vec::new();
        for ch in chs {
            if let Some(p1) = ch.den.iter().position(|&pr| pr == (a, b)) {
                let mut rem_den = ch.den.clone();
                rem_den.remove(p1);
                if let Some(p2) = rem_den.iter().position(|&pr| pr == (b, c)) {
                    rem_den.remove(p2);
                    let mut n1 = ch.num.clone();
                    n1.push((a, x));
                    let mut d1 = rem_den.clone();
                    d1.push((a, c));
                    d1.push((a, b));
                    d1.push((b, x));
                    next.push(RawChannel {
                        coeff: ch.coeff,
                        num: n1,
                        den: d1,
                    });

                    let mut n2 = ch.num.clone();
                    n2.push((x, c));
                    let mut d2 = rem_den;
                    d2.push((a, c));
                    d2.push((x, b));
                    d2.push((b, c));
                    next.push(RawChannel {
                        coeff: ch.coeff,
                        num: n2,
                        den: d2,
                    });
                    continue;
                }
            }
            next.push(ch);
        }
        next
    };

    // Apply physical eikonal/BCFW channel splits introducing genuine spurious poles `<13>, <24>, <14>, <25>, ...`,
    // AND in each individual BCFW channel rewrite `<12><a x>` via 1 local Schouten step (analogous to individual
    // BCFW / Feynman diagrams evaluated in distinct reference spinor gauges before summing channels!).
    let mut channels = vec![RawChannel {
        coeff: BigRat::ONE,
        num: vec![(1, 2), (1, 2), (1, 2)],
        den: den_brs,
    }];

    channels = split_eikonal(channels, 2, 3, 4, 1);
    if n_legs == 4 {
        channels = split_eikonal(channels, 3, 4, 1, 2);
    } else if n_legs == 5 {
        channels = split_eikonal(channels, 4, 5, 1, 2);
        channels = split_eikonal(channels, 3, 4, 5, 1);
    } else if n_legs >= 6 {
        channels = split_eikonal(channels, 4, 5, 6, 2);
        channels = split_eikonal(channels, 5, 6, 1, 3);
    }
    let num_raw_channels = channels.len();

    let np = tbl.num_pairs();
    let mut channel_exprs: Vec<SpinorRatExpr> = channels
        .iter()
        .map(|ch| SpinorRatExpr::from_channel(tbl, ch.coeff, &ch.num, &ch.den))
        .collect();

    // Expand individual channel numerators in their own spinor bases (`<12><x c> = <1x><2c> - <1c><2x>`)
    // BEFORE summing channels over common LCM denominator!
    for (c_idx, ce) in channel_exprs.iter_mut().enumerate() {
        if c_idx % 2 == 1 {
            if let Some(k_exp) = ce.num.keys().next().cloned() {
                let present: Vec<usize> = (0..np).filter(|&b| k_exp[b] > 0).collect();
                if present.len() >= 2 {
                    if let Some(ns) = dom.apply_schouten_at(ce, &k_exp, present[0], present.last().copied().unwrap()) {
                        *ce = ns;
                    }
                }
            }
        }
    }

    let mut lcm_den = vec![0u8; np];
    for ce in &channel_exprs {
        for b in 0..np {
            lcm_den[b] = lcm_den[b].max(ce.den[b]);
        }
    }

    let mut st_num: BTreeMap<Vec<u8>, BigRat> = BTreeMap::new();
    for ce in &channel_exprs {
        for (e, &c) in &ce.num {
            let mut ne = e.clone();
            for b in 0..np {
                ne[b] += lcm_den[b] - ce.den[b];
            }
            let entry = st_num.entry(ne).or_insert(BigRat::ZERO);
            *entry = entry.add(c);
        }
    }
    st_num.retain(|_, v| !v.is_zero());

    if scramble_steps > 0 {
        let mut rng = FastRng::new(2026 + (n_legs as u64) * 131);
        for _ in 0..scramble_steps {
            let keys: Vec<Vec<u8>> = st_num.keys().cloned().collect();
            if keys.is_empty() || keys.len() >= 24 {
                break;
            }
            let k_exp = &keys[rng.gen_range(keys.len())];
            let present: Vec<usize> = (0..np).filter(|&b| k_exp[b] > 0).collect();
            if present.len() >= 2 {
                let b1 = present[rng.gen_range(present.len())];
                let b2 = present[rng.gen_range(present.len())];
                if let Some(((m1, s1), (m2, s2))) = dom.schouten_split_pair(k_exp, b1, b2) {
                    let c = st_num[k_exp];
                    st_num.remove(k_exp);
                    let c1 = if s1 > 0 { c } else { c.neg() };
                    let c2 = if s2 > 0 { c } else { c.neg() };
                    *st_num.entry(m1).or_insert(BigRat::ZERO) =
                        st_num.get(&m1).copied().unwrap_or(BigRat::ZERO).add(c1);
                    *st_num.entry(m2).or_insert(BigRat::ZERO) =
                        st_num.get(&m2).copied().unwrap_or(BigRat::ZERO).add(c2);
                    st_num.retain(|_, v| !v.is_zero());
                }
            }
        }
    }

    let mut state = SpinorRatExpr {
        num: st_num,
        den: lcm_den,
    };
    state.quench();
    (dom, num_raw_channels, state)
}

#[derive(Clone, Debug)]
pub struct SpinorBenchResult {
    pub name: String,
    pub provenance: String,
    pub n_gluons: usize,
    pub raw_channels: usize,
    pub raw_num_terms: usize,
    pub raw_den_brackets: usize,
    pub raw_energy: f64,
    pub greedy_num_terms: usize,
    pub greedy_den_brackets: usize,
    pub greedy_energy: f64,
    pub sim_num_terms: usize,
    pub sim_den_brackets: usize,
    pub sim_energy: f64,
    pub max_barrier_crossed: f64,
    pub raw_spinor_str: String,
    pub greedy_spinor_str: String,
    pub sim_spinor_str: String,
    pub raw_sympy_str: String,
    pub sim_sympy_str: String,
}

impl SpinorBenchResult {
    pub fn to_json(&self) -> String {
        format!(
            "{{\"name\":\"{}\",\"provenance\":\"{}\",\"n_gluons\":{},\"raw_channels\":{},\"raw_num_terms\":{},\"raw_den_brackets\":{},\"raw_energy\":{:.4},\"greedy_num_terms\":{},\"greedy_den_brackets\":{},\"greedy_energy\":{:.4},\"sim_num_terms\":{},\"sim_den_brackets\":{},\"sim_energy\":{:.4},\"max_barrier_crossed\":{:.4},\"raw_spinor_str\":\"{}\",\"greedy_spinor_str\":\"{}\",\"sim_spinor_str\":\"{}\",\"raw_sympy_str\":\"{}\",\"sim_sympy_str\":\"{}\"}}",
            json_escape(&self.name),
            json_escape(&self.provenance),
            self.n_gluons,
            self.raw_channels,
            self.raw_num_terms,
            self.raw_den_brackets,
            self.raw_energy,
            self.greedy_num_terms,
            self.greedy_den_brackets,
            self.greedy_energy,
            self.sim_num_terms,
            self.sim_den_brackets,
            self.sim_energy,
            self.max_barrier_crossed,
            json_escape(&self.raw_spinor_str),
            json_escape(&self.greedy_spinor_str),
            json_escape(&self.sim_spinor_str),
            json_escape(&self.raw_sympy_str),
            json_escape(&self.sim_sympy_str),
        )
    }
}

pub fn run_spinor_helicity_benchmarks() -> Vec<SpinorBenchResult> {
    let mut results = Vec::new();
    let configs = [
        (4usize, 0usize, "mhv_4gluon_bcfw_channels", "bcfw_eikonal_channels"),
        (5usize, 0usize, "mhv_5gluon_bcfw_channels", "bcfw_eikonal_channels"),
        (6usize, 0usize, "mhv_6gluon_bcfw_channels", "bcfw_eikonal_channels"),
        (
            6usize,
            14usize,
            "mhv_6gluon_schouten_scrambled",
            "bcfw_plus_14_deterministic_schouten_splits",
        ),
    ];

    for (n_gluons, scram, bname, prov) in configs {
        let (dom, n_ch, raw_state) = build_mhv_bcfw_expansion(n_gluons, scram);
        let raw_e = dom.energy(&raw_state);
        let greedy = run_greedy(&dom, &raw_state, 100, 1000 + n_gluons as u64);
        let steps = match (n_gluons, scram) {
            (4, _) => 400,
            (5, _) => 1000,
            (_, 0) => 1800,
            _ => 2600,
        };
        let pt = run_parallel_tempering(
            &dom,
            &raw_state,
            &PtConfig {
                replicas: 6,
                t_min: 0.25,
                t_max: 22.0,
                steps,
                swap_interval: 15,
                tabu_len: 28,
                seed: 2000 + (n_gluons as u64) * 17 + scram as u64,
            },
        );

        results.push(SpinorBenchResult {
            name: bname.to_string(),
            provenance: prov.to_string(),
            n_gluons,
            raw_channels: n_ch,
            raw_num_terms: raw_state.num_terms(),
            raw_den_brackets: raw_state.den_degree(),
            raw_energy: raw_e,
            greedy_num_terms: greedy.best_state.num_terms(),
            greedy_den_brackets: greedy.best_state.den_degree(),
            greedy_energy: greedy.best_energy,
            sim_num_terms: pt.best_state.num_terms(),
            sim_den_brackets: pt.best_state.den_degree(),
            sim_energy: pt.best_energy,
            max_barrier_crossed: pt.max_barrier_crossed,
            raw_spinor_str: raw_state.to_spinor_str(&dom.tbl),
            greedy_spinor_str: greedy.best_state.to_spinor_str(&dom.tbl),
            sim_spinor_str: pt.best_state.to_spinor_str(&dom.tbl),
            raw_sympy_str: raw_state.to_sympy_str(&dom.tbl),
            sim_sympy_str: pt.best_state.to_sympy_str(&dom.tbl),
        });
    }
    results
}
