//! Pure-Rust Sparse Multivariate Polynomial & Rational Function Algebra (`poly.rs`):
//! - Zero external crates: hybrid arbitrary-precision integer `ZInt` (`Small(i128)` fast-path
//!   up to `~1.7e38` with automatic promotion to base-`2^32` `Big` limbs so expanded high-degree
//!   Riemann numerators never overflow).
//! - Fixed-stride `Copy` monomials (`Monom`, up to 32 variables in graded lexicographic `grlex` order).
//! - Exact rational function DAG evaluation (`RatFunc = P / Q`) with memoization over `Arena`'s
//!   hash-consed `NodeId`s, Henrici's reduced rational addition, and cross-canceled multiplication.
//! - Multivariate GCD combining integer/monomial content extraction, Gauss's Lemma variable
//!   projection, deterministic `F_p[x]` modular coprimality certification, heuristic evaluation GCD,
//!   and Collins's Subresultant Polynomial Remainder Sequence (PRS).
//! - Yun's Characteristic-0 Multivariate Square-Free Factorization (`Q = c * M * \prod_k Q_k^k`).
//! - Block-order Laurent / ideal quotient-remainder splitting (`P = q * B + r` over denominator factors).

use crate::arena::{Arena, Node, NodeId, OpKind, Rat};
use crate::rng::FxHashMap;
use std::cmp::Ordering;

pub const MAX_VARS: usize = 32;
const MAX_POLY_TERMS: usize = 30_000;
const MAX_SMALL: i128 = i128::MAX; // Exclude i128::MIN so negation never overflows i128
const MOD_PRIME_1: u64 = 2_147_483_647; // 2^31 - 1 (Mersenne prime M_31)
const MOD_PRIME_2: u64 = 2_147_483_629; // Prime < 2^31

// ============================================================================
// 1. Exact Arbitrary-Precision Signed Integer `ZInt`
// ============================================================================

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum ZInt {
    Small(i128),
    /// Canonical invariant: `sign` in `{-1, 1}`, `limbs` little-endian base `2^32`,
    /// no trailing zero limbs, and magnitude strictly `> i128::MAX`.
    Big {
        sign: i8,
        limbs: Vec<u32>,
    },
}

impl PartialOrd for ZInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ZInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (ZInt::Small(a), ZInt::Small(b)) => a.cmp(b),
            (ZInt::Small(_), ZInt::Big { sign, .. }) => {
                if *sign > 0 {
                    Ordering::Less
                } else {
                    Ordering::Greater
                }
            }
            (ZInt::Big { sign, .. }, ZInt::Small(_)) => {
                if *sign > 0 {
                    Ordering::Greater
                } else {
                    Ordering::Less
                }
            }
            (
                ZInt::Big {
                    sign: s1,
                    limbs: l1,
                },
                ZInt::Big {
                    sign: s2,
                    limbs: l2,
                },
            ) => match s1.cmp(s2) {
                Ordering::Equal => {
                    let mag = limbs_cmp(l1, l2);
                    if *s1 > 0 { mag } else { mag.reverse() }
                }
                ord => ord,
            },
        }
    }
}

impl ZInt {
    pub const ZERO: ZInt = ZInt::Small(0);
    pub const ONE: ZInt = ZInt::Small(1);
    pub const NEG_ONE: ZInt = ZInt::Small(-1);

    #[inline]
    pub fn from_i64(n: i64) -> Self {
        ZInt::Small(n as i128)
    }

    #[inline]
    pub fn from_i128(n: i128) -> Self {
        if n == i128::MIN {
            let mag = n.unsigned_abs();
            Self::from_sign_u128(-1, mag)
        } else {
            ZInt::Small(n)
        }
    }

    fn from_sign_u128(sign: i8, mag: u128) -> Self {
        if sign == 0 || mag == 0 {
            return ZInt::ZERO;
        }
        if mag <= (MAX_SMALL as u128) {
            let v = mag as i128;
            return ZInt::Small(if sign < 0 { -v } else { v });
        }
        let mut limbs = vec![
            (mag & 0xFFFF_FFFF) as u32,
            ((mag >> 32) & 0xFFFF_FFFF) as u32,
            ((mag >> 64) & 0xFFFF_FFFF) as u32,
            ((mag >> 96) & 0xFFFF_FFFF) as u32,
        ];
        limbs_trim(&mut limbs);
        ZInt::Big {
            sign: if sign < 0 { -1 } else { 1 },
            limbs,
        }
    }

    fn from_sign_limbs(sign: i8, mut limbs: Vec<u32>) -> Self {
        limbs_trim(&mut limbs);
        if sign == 0 || limbs.is_empty() {
            return ZInt::ZERO;
        }
        if limbs.len() <= 4 {
            let mut mag: u128 = 0;
            for (i, &w) in limbs.iter().enumerate() {
                mag |= (w as u128) << (32 * i);
            }
            if mag <= (MAX_SMALL as u128) {
                let v = mag as i128;
                return ZInt::Small(if sign < 0 { -v } else { v });
            }
        }
        ZInt::Big {
            sign: if sign < 0 { -1 } else { 1 },
            limbs,
        }
    }

    fn to_sign_limbs(&self) -> (i8, Vec<u32>) {
        match self {
            ZInt::Small(0) => (0, Vec::new()),
            ZInt::Small(v) => {
                let sign = if *v < 0 { -1 } else { 1 };
                let mag = v.unsigned_abs();
                let mut limbs = vec![
                    (mag & 0xFFFF_FFFF) as u32,
                    ((mag >> 32) & 0xFFFF_FFFF) as u32,
                    ((mag >> 64) & 0xFFFF_FFFF) as u32,
                    ((mag >> 96) & 0xFFFF_FFFF) as u32,
                ];
                limbs_trim(&mut limbs);
                (sign, limbs)
            }
            ZInt::Big { sign, limbs } => (*sign, limbs.clone()),
        }
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        matches!(self, ZInt::Small(0))
    }

    #[inline]
    pub fn is_one(&self) -> bool {
        matches!(self, ZInt::Small(1))
    }

    #[inline]
    pub fn is_neg_one(&self) -> bool {
        matches!(self, ZInt::Small(-1))
    }

    #[inline]
    pub fn signum(&self) -> i8 {
        match self {
            ZInt::Small(v) => {
                if *v == 0 {
                    0
                } else if *v > 0 {
                    1
                } else {
                    -1
                }
            }
            ZInt::Big { sign, .. } => *sign,
        }
    }

    #[inline]
    pub fn to_i64(&self) -> Option<i64> {
        if let ZInt::Small(v) = self {
            i64::try_from(*v).ok()
        } else {
            None
        }
    }

    #[inline]
    pub fn to_i128(&self) -> Option<i128> {
        if let ZInt::Small(v) = self {
            Some(*v)
        } else {
            None
        }
    }

    #[inline]
    pub fn abs(&self) -> Self {
        match self {
            ZInt::Small(v) => ZInt::Small(v.abs()),
            ZInt::Big { limbs, .. } => ZInt::Big {
                sign: 1,
                limbs: limbs.clone(),
            },
        }
    }

    #[inline]
    pub fn neg(&self) -> Self {
        match self {
            ZInt::Small(v) => ZInt::Small(-*v),
            ZInt::Big { sign, limbs } => ZInt::Big {
                sign: -*sign,
                limbs: limbs.clone(),
            },
        }
    }

    pub fn add(&self, rhs: &Self) -> Self {
        if let (ZInt::Small(a), ZInt::Small(b)) = (self, rhs) {
            if let Some(s) = a.checked_add(*b) {
                if s != i128::MIN {
                    return ZInt::Small(s);
                }
            }
        }
        let (s1, l1) = self.to_sign_limbs();
        let (s2, l2) = rhs.to_sign_limbs();
        if s1 == 0 {
            return rhs.clone();
        }
        if s2 == 0 {
            return self.clone();
        }
        if s1 == s2 {
            Self::from_sign_limbs(s1, limbs_add(&l1, &l2))
        } else {
            match limbs_cmp(&l1, &l2) {
                Ordering::Equal => ZInt::ZERO,
                Ordering::Greater => Self::from_sign_limbs(s1, limbs_sub(&l1, &l2)),
                Ordering::Less => Self::from_sign_limbs(s2, limbs_sub(&l2, &l1)),
            }
        }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        if let (ZInt::Small(a), ZInt::Small(b)) = (self, rhs) {
            if let Some(d) = a.checked_sub(*b) {
                if d != i128::MIN {
                    return ZInt::Small(d);
                }
            }
        }
        self.add(&rhs.neg())
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        if let (ZInt::Small(a), ZInt::Small(b)) = (self, rhs) {
            if let Some(p) = a.checked_mul(*b) {
                if p != i128::MIN {
                    return ZInt::Small(p);
                }
            }
        }
        let (s1, l1) = self.to_sign_limbs();
        let (s2, l2) = rhs.to_sign_limbs();
        if s1 == 0 || s2 == 0 {
            return ZInt::ZERO;
        }
        Self::from_sign_limbs(s1 * s2, limbs_mul(&l1, &l2))
    }

    pub fn pow_u32(&self, mut exp: u32) -> Self {
        if exp == 0 {
            return ZInt::ONE;
        }
        if self.is_zero() {
            return ZInt::ZERO;
        }
        if self.is_one() {
            return ZInt::ONE;
        }
        if self.is_neg_one() {
            return if exp % 2 == 0 {
                ZInt::ONE
            } else {
                ZInt::NEG_ONE
            };
        }
        let mut base = self.clone();
        let mut acc = ZInt::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul(&base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base);
            }
        }
        acc
    }

    pub fn div_rem(&self, rhs: &Self) -> (Self, Self) {
        assert!(!rhs.is_zero(), "ZInt division by zero");
        if self.is_zero() {
            return (ZInt::ZERO, ZInt::ZERO);
        }
        if let (ZInt::Small(a), ZInt::Small(b)) = (self, rhs) {
            let q = a / b;
            let r = a % b;
            return (ZInt::from_i128(q), ZInt::from_i128(r));
        }
        let (s1, l1) = self.to_sign_limbs();
        let (s2, l2) = rhs.to_sign_limbs();
        let (ql, rl) = limbs_div_rem(&l1, &l2);
        let q = Self::from_sign_limbs(s1 * s2, ql);
        let r = Self::from_sign_limbs(s1, rl);
        (q, r)
    }

    #[inline]
    pub fn div_exact_opt(&self, rhs: &Self) -> Option<Self> {
        if rhs.is_zero() {
            return None;
        }
        if self.is_zero() {
            return Some(ZInt::ZERO);
        }
        if rhs.is_one() {
            return Some(self.clone());
        }
        if rhs.is_neg_one() {
            return Some(self.neg());
        }
        if let (ZInt::Small(a), ZInt::Small(b)) = (self, rhs) {
            return if a % b == 0 {
                Some(ZInt::from_i128(a / b))
            } else {
                None
            };
        }
        let (q, r) = self.div_rem(rhs);
        if r.is_zero() { Some(q) } else { None }
    }

    pub fn gcd(&self, rhs: &Self) -> Self {
        if self.is_zero() {
            return rhs.abs();
        }
        if rhs.is_zero() {
            return self.abs();
        }
        if let (ZInt::Small(a), ZInt::Small(b)) = (self, rhs) {
            let g = gcd_u128(a.unsigned_abs(), b.unsigned_abs());
            return ZInt::from_sign_u128(1, g);
        }
        let mut x = self.abs();
        let mut y = rhs.abs();
        while !y.is_zero() {
            if let (ZInt::Small(a), ZInt::Small(b)) = (&x, &y) {
                let g = gcd_u128(a.unsigned_abs(), b.unsigned_abs());
                return ZInt::from_sign_u128(1, g);
            }
            let (_, r) = x.div_rem(&y);
            x = y;
            y = r;
        }
        x
    }

    pub fn rem_mod_u64(&self, p: u64) -> u64 {
        match self {
            ZInt::Small(v) => {
                let m = v.rem_euclid(p as i128);
                m as u64
            }
            ZInt::Big { sign, limbs } => {
                let mut acc: u64 = 0;
                for &w in limbs.iter().rev() {
                    acc = ((acc << 32) | (w as u64)) % p;
                }
                if *sign < 0 && acc != 0 {
                    p - acc
                } else {
                    acc
                }
            }
        }
    }
}

#[inline]
fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn limbs_trim(v: &mut Vec<u32>) {
    while v.last() == Some(&0) {
        v.pop();
    }
}

fn limbs_cmp(a: &[u32], b: &[u32]) -> Ordering {
    match a.len().cmp(&b.len()) {
        Ordering::Equal => {
            for i in (0..a.len()).rev() {
                match a[i].cmp(&b[i]) {
                    Ordering::Equal => {}
                    ord => return ord,
                }
            }
            Ordering::Equal
        }
        ord => ord,
    }
}

fn limbs_add(a: &[u32], b: &[u32]) -> Vec<u32> {
    let n = a.len().max(b.len());
    let mut out = Vec::with_capacity(n + 1);
    let mut carry: u64 = 0;
    for i in 0..n {
        let av = a.get(i).copied().unwrap_or(0) as u64;
        let bv = b.get(i).copied().unwrap_or(0) as u64;
        let s = av + bv + carry;
        out.push((s & 0xFFFF_FFFF) as u32);
        carry = s >> 32;
    }
    if carry > 0 {
        out.push(carry as u32);
    }
    out
}

fn limbs_sub(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len());
    let mut borrow: i64 = 0;
    for i in 0..a.len() {
        let av = a[i] as i64;
        let bv = b.get(i).copied().unwrap_or(0) as i64;
        let mut d = av - bv - borrow;
        if d < 0 {
            d += 1i64 << 32;
            borrow = 1;
        } else {
            borrow = 0;
        }
        out.push(d as u32);
    }
    limbs_trim(&mut out);
    out
}

fn limbs_mul(a: &[u32], b: &[u32]) -> Vec<u32> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![0u32; a.len() + b.len()];
    for (i, &av) in a.iter().enumerate() {
        let mut carry: u64 = 0;
        for (j, &bv) in b.iter().enumerate() {
            let prod = (av as u64) * (bv as u64) + (out[i + j] as u64) + carry;
            out[i + j] = (prod & 0xFFFF_FFFF) as u32;
            carry = prod >> 32;
        }
        out[i + b.len()] = carry as u32;
    }
    limbs_trim(&mut out);
    out
}

fn limbs_div_rem(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
    assert!(!b.is_empty());
    match limbs_cmp(a, b) {
        Ordering::Less => return (Vec::new(), a.to_vec()),
        Ordering::Equal => return (vec![1], Vec::new()),
        Ordering::Greater => {}
    }
    if b.len() == 1 {
        let d = b[0] as u64;
        let mut q = vec![0u32; a.len()];
        let mut rem: u64 = 0;
        for i in (0..a.len()).rev() {
            let cur = (rem << 32) | (a[i] as u64);
            q[i] = (cur / d) as u32;
            rem = cur % d;
        }
        limbs_trim(&mut q);
        let r = if rem == 0 { Vec::new() } else { vec![rem as u32] };
        return (q, r);
    }
    // Bitwise binary shift-subtract division (exact, simple, fast for multi-limb polynomials)
    let total_bits = a.len() * 32;
    let mut q = vec![0u32; a.len()];
    let mut rem: Vec<u32> = Vec::with_capacity(b.len() + 1);

    for bit_idx in (0..total_bits).rev() {
        let word = bit_idx / 32;
        let bit = (a[word] >> (bit_idx % 32)) & 1;
        // rem = (rem << 1) | bit
        let mut carry = bit;
        for rw in rem.iter_mut() {
            let next_carry = *rw >> 31;
            *rw = (*rw << 1) | carry;
            carry = next_carry;
        }
        if carry != 0 {
            rem.push(carry);
        }
        if limbs_cmp(&rem, b) != Ordering::Less {
            rem = limbs_sub(&rem, b);
            q[word] |= 1u32 << (bit_idx % 32);
        }
    }
    limbs_trim(&mut q);
    limbs_trim(&mut rem);
    (q, rem)
}

// ============================================================================
// 2. Sparse Multivariate Polynomial `MultiPoly` over `ZInt`
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Monom {
    pub deg: u32,
    pub exps: [u16; MAX_VARS],
}

impl PartialOrd for Monom {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Monom {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.deg
            .cmp(&other.deg)
            .then_with(|| self.exps.cmp(&other.exps))
    }
}

impl Monom {
    pub const ZERO: Monom = Monom {
        deg: 0,
        exps: [0; MAX_VARS],
    };

    #[inline]
    pub fn is_constant(&self) -> bool {
        self.deg == 0
    }

    pub fn var(v: usize, exp: u16) -> Self {
        let mut m = Self::ZERO;
        m.exps[v] = exp;
        m.deg = exp as u32;
        m
    }

    #[inline]
    pub fn checked_mul(&self, rhs: &Self, nvars: usize) -> Option<Self> {
        let deg = self.deg.checked_add(rhs.deg)?;
        if deg > 10_000 {
            return None;
        }
        let mut exps = [0u16; MAX_VARS];
        for i in 0..nvars {
            exps[i] = self.exps[i].checked_add(rhs.exps[i])?;
        }
        Some(Self { deg, exps })
    }

    #[inline]
    pub fn div_opt(&self, rhs: &Self, nvars: usize) -> Option<Self> {
        if self.deg < rhs.deg {
            return None;
        }
        let mut exps = [0u16; MAX_VARS];
        for i in 0..nvars {
            if self.exps[i] < rhs.exps[i] {
                return None;
            }
            exps[i] = self.exps[i] - rhs.exps[i];
        }
        Some(Self {
            deg: self.deg - rhs.deg,
            exps,
        })
    }

    #[inline]
    pub fn gcd(&self, rhs: &Self, nvars: usize) -> Self {
        let mut exps = [0u16; MAX_VARS];
        let mut deg = 0u32;
        for i in 0..nvars {
            let e = self.exps[i].min(rhs.exps[i]);
            exps[i] = e;
            deg += e as u32;
        }
        Self { deg, exps }
    }

    pub fn pow_u32(&self, k: u32, nvars: usize) -> Option<Self> {
        if k == 0 {
            return Some(Self::ZERO);
        }
        let deg = self.deg.checked_mul(k)?;
        if deg > 10_000 {
            return None;
        }
        let mut exps = [0u16; MAX_VARS];
        for i in 0..nvars {
            let e = (self.exps[i] as u32).checked_mul(k)?;
            exps[i] = u16::try_from(e).ok()?;
        }
        Some(Self { deg, exps })
    }
}

/// Canonical sparse multivariate polynomial over `ZInt` sorted in descending `grlex` order.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct MultiPoly {
    pub nvars: usize,
    pub terms: Vec<(Monom, ZInt)>,
}

impl MultiPoly {
    pub fn zero(nvars: usize) -> Self {
        Self {
            nvars,
            terms: Vec::new(),
        }
    }

    pub fn one(nvars: usize) -> Self {
        Self {
            nvars,
            terms: vec![(Monom::ZERO, ZInt::ONE)],
        }
    }

    pub fn from_zint(nvars: usize, c: ZInt) -> Self {
        if c.is_zero() {
            Self::zero(nvars)
        } else {
            Self {
                nvars,
                terms: vec![(Monom::ZERO, c)],
            }
        }
    }

    pub fn from_i64(nvars: usize, c: i64) -> Self {
        Self::from_zint(nvars, ZInt::from_i64(c))
    }

    pub fn var(nvars: usize, v: usize) -> Self {
        Self {
            nvars,
            terms: vec![(Monom::var(v, 1), ZInt::ONE)],
        }
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    #[inline]
    pub fn is_one(&self) -> bool {
        self.terms.len() == 1 && self.terms[0].0.is_constant() && self.terms[0].1.is_one()
    }

    #[inline]
    pub fn is_constant(&self) -> bool {
        self.terms.is_empty() || (self.terms.len() == 1 && self.terms[0].0.is_constant())
    }

    #[inline]
    pub fn total_deg(&self) -> u32 {
        self.terms.first().map_or(0, |(m, _)| m.deg)
    }

    pub fn deg_in(&self, v: usize) -> u16 {
        self.terms
            .iter()
            .map(|(m, _)| m.exps[v])
            .max()
            .unwrap_or(0)
    }

    pub fn max_degs(&self) -> [u16; MAX_VARS] {
        let mut ds = [0u16; MAX_VARS];
        for (m, _) in &self.terms {
            for i in 0..self.nvars {
                if m.exps[i] > ds[i] {
                    ds[i] = m.exps[i];
                }
            }
        }
        ds
    }

    pub fn neg(&self) -> Self {
        Self {
            nvars: self.nvars,
            terms: self.terms.iter().map(|(m, c)| (*m, c.neg())).collect(),
        }
    }

    pub fn abs_lead(&self) -> Self {
        if let Some((_, lc)) = self.terms.first() {
            if lc.signum() < 0 {
                return self.neg();
            }
        }
        self.clone()
    }

    pub fn scale(&self, c: &ZInt) -> Self {
        if c.is_zero() || self.is_zero() {
            return Self::zero(self.nvars);
        }
        if c.is_one() {
            return self.clone();
        }
        if c.is_neg_one() {
            return self.neg();
        }
        Self {
            nvars: self.nvars,
            terms: self.terms.iter().map(|(m, tc)| (*m, tc.mul(c))).collect(),
        }
    }

    pub fn scale_monom(&self, c: &ZInt, mm: &Monom) -> Option<Self> {
        if c.is_zero() || self.is_zero() {
            return Some(Self::zero(self.nvars));
        }
        if mm.is_constant() {
            return Some(self.scale(c));
        }
        let mut out = Vec::with_capacity(self.terms.len());
        for (m, tc) in &self.terms {
            let nm = m.checked_mul(mm, self.nvars)?;
            out.push((nm, tc.mul(c)));
        }
        Some(Self {
            nvars: self.nvars,
            terms: out,
        })
    }

    pub fn add(&self, rhs: &Self) -> Option<Self> {
        if self.is_zero() {
            return Some(rhs.clone());
        }
        if rhs.is_zero() {
            return Some(self.clone());
        }
        let mut out = Vec::with_capacity(self.terms.len() + rhs.terms.len());
        let mut i = 0;
        let mut j = 0;
        while i < self.terms.len() && j < rhs.terms.len() {
            match self.terms[i].0.cmp(&rhs.terms[j].0) {
                Ordering::Greater => {
                    out.push(self.terms[i].clone());
                    i += 1;
                }
                Ordering::Less => {
                    out.push(rhs.terms[j].clone());
                    j += 1;
                }
                Ordering::Equal => {
                    let s = self.terms[i].1.add(&rhs.terms[j].1);
                    if !s.is_zero() {
                        out.push((self.terms[i].0, s));
                    }
                    i += 1;
                    j += 1;
                }
            }
            if out.len() > MAX_POLY_TERMS {
                return None;
            }
        }
        while i < self.terms.len() {
            out.push(self.terms[i].clone());
            i += 1;
        }
        while j < rhs.terms.len() {
            out.push(rhs.terms[j].clone());
            j += 1;
        }
        if out.len() > MAX_POLY_TERMS {
            return None;
        }
        Some(Self {
            nvars: self.nvars,
            terms: out,
        })
    }

    pub fn sub(&self, rhs: &Self) -> Option<Self> {
        if rhs.is_zero() {
            return Some(self.clone());
        }
        if self.is_zero() {
            return Some(rhs.neg());
        }
        let mut out = Vec::with_capacity(self.terms.len() + rhs.terms.len());
        let mut i = 0;
        let mut j = 0;
        while i < self.terms.len() && j < rhs.terms.len() {
            match self.terms[i].0.cmp(&rhs.terms[j].0) {
                Ordering::Greater => {
                    out.push(self.terms[i].clone());
                    i += 1;
                }
                Ordering::Less => {
                    out.push((rhs.terms[j].0, rhs.terms[j].1.neg()));
                    j += 1;
                }
                Ordering::Equal => {
                    let d = self.terms[i].1.sub(&rhs.terms[j].1);
                    if !d.is_zero() {
                        out.push((self.terms[i].0, d));
                    }
                    i += 1;
                    j += 1;
                }
            }
            if out.len() > MAX_POLY_TERMS {
                return None;
            }
        }
        while i < self.terms.len() {
            out.push(self.terms[i].clone());
            i += 1;
        }
        while j < rhs.terms.len() {
            out.push((rhs.terms[j].0, rhs.terms[j].1.neg()));
            j += 1;
        }
        if out.len() > MAX_POLY_TERMS {
            return None;
        }
        Some(Self {
            nvars: self.nvars,
            terms: out,
        })
    }

    pub fn mul(&self, rhs: &Self) -> Option<Self> {
        if self.is_zero() || rhs.is_zero() {
            return Some(Self::zero(self.nvars));
        }
        if self.terms.len() == 1 {
            return rhs.scale_monom(&self.terms[0].1, &self.terms[0].0);
        }
        if rhs.terms.len() == 1 {
            return self.scale_monom(&rhs.terms[0].1, &rhs.terms[0].0);
        }
        let est = self.terms.len().saturating_mul(rhs.terms.len());
        let mut acc: FxHashMap<Monom, ZInt> = FxHashMap::default();
        acc.reserve(est.min(MAX_POLY_TERMS));

        for (m1, c1) in &self.terms {
            for (m2, c2) in &rhs.terms {
                let nm = m1.checked_mul(m2, self.nvars)?;
                let nc = c1.mul(c2);
                if let Some(prev) = acc.get_mut(&nm) {
                    *prev = prev.add(&nc);
                } else {
                    if acc.len() >= MAX_POLY_TERMS {
                        return None;
                    }
                    acc.insert(nm, nc);
                }
            }
        }
        let mut terms: Vec<(Monom, ZInt)> =
            acc.into_iter().filter(|(_, c)| !c.is_zero()).collect();
        terms.sort_unstable_by(|a, b| b.0.cmp(&a.0));
        Some(Self {
            nvars: self.nvars,
            terms,
        })
    }

    pub fn pow_u32(&self, mut exp: u32) -> Option<Self> {
        if exp == 0 {
            return Some(Self::one(self.nvars));
        }
        if self.is_zero() {
            return Some(Self::zero(self.nvars));
        }
        if exp == 1 {
            return Some(self.clone());
        }
        if self.terms.len() == 1 {
            let nm = self.terms[0].0.pow_u32(exp, self.nvars)?;
            let nc = self.terms[0].1.pow_u32(exp);
            return Some(Self {
                nvars: self.nvars,
                terms: vec![(nm, nc)],
            });
        }
        if exp > 32 {
            return None;
        }
        let mut base = self.clone();
        let mut acc = Self::one(self.nvars);
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul(&base)?;
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base)?;
            }
        }
        Some(acc)
    }

    pub fn deriv(&self, v: usize) -> Self {
        let mut out = Vec::with_capacity(self.terms.len());
        for (m, c) in &self.terms {
            let e = m.exps[v];
            if e > 0 {
                let mut nm = *m;
                nm.exps[v] = e - 1;
                nm.deg -= 1;
                let nc = c.mul(&ZInt::from_i64(e as i64));
                if !nc.is_zero() {
                    out.push((nm, nc));
                }
            }
        }
        out.sort_unstable_by(|a, b| b.0.cmp(&a.0));
        Self {
            nvars: self.nvars,
            terms: out,
        }
    }

    /// Decompose `self = signed_int_content * monom_content * prim_poly`,
    /// where `prim_poly` has positive leading coefficient, integer content 1, and monomial content 1.
    pub fn extract_int_and_monom_content(&self) -> (ZInt, Monom, Self) {
        if self.is_zero() {
            return (ZInt::ZERO, Monom::ZERO, Self::zero(self.nvars));
        }
        let mut g = ZInt::ZERO;
        let mut m_gcd = self.terms[0].0;
        for (m, c) in &self.terms {
            g = g.gcd(c);
            m_gcd = m_gcd.gcd(m, self.nvars);
        }
        let signed_g = if self.terms[0].1.signum() < 0 {
            g.neg()
        } else {
            g
        };
        let mut prim_terms = Vec::with_capacity(self.terms.len());
        for (m, c) in &self.terms {
            let nm = m.div_opt(&m_gcd, self.nvars).unwrap();
            let nc = c.div_exact_opt(&signed_g).unwrap();
            prim_terms.push((nm, nc));
        }
        (
            signed_g,
            m_gcd,
            Self {
                nvars: self.nvars,
                terms: prim_terms,
            },
        )
    }

    /// Exact sparse multivariate polynomial division `self / divisor` in `grlex` order.
    /// Returns `None` immediately whenever leading monomials or coefficients fail to divide cleanly.
    pub fn try_div_exact(&self, divisor: &Self) -> Option<Self> {
        if divisor.is_zero() {
            return None;
        }
        if self.is_zero() {
            return Some(Self::zero(self.nvars));
        }
        if divisor.is_one() {
            return Some(self.clone());
        }
        if divisor.terms.len() == 1 {
            let (dm, ref dc) = divisor.terms[0];
            let mut out = Vec::with_capacity(self.terms.len());
            for (m, c) in &self.terms {
                let qm = m.div_opt(&dm, self.nvars)?;
                let qc = c.div_exact_opt(dc)?;
                out.push((qm, qc));
            }
            return Some(Self {
                nvars: self.nvars,
                terms: out,
            });
        }
        if self.total_deg() < divisor.total_deg() {
            return None;
        }
        // Necessary per-variable degree check (`deg_v(self) >= deg_v(divisor)` for all v)
        let ds_self = self.max_degs();
        let ds_div = divisor.max_degs();
        for i in 0..self.nvars {
            if ds_self[i] < ds_div[i] {
                return None;
            }
        }

        let (d_lm, ref d_lc) = divisor.terms[0];
        let mut rem = self.clone();
        let mut quot_terms: Vec<(Monom, ZInt)> = Vec::new();
        let mut steps = 0usize;

        while !rem.is_zero() {
            steps += 1;
            if steps > 50_000 || quot_terms.len() > MAX_POLY_TERMS {
                return None;
            }
            if rem.total_deg() < d_lm.deg {
                return None;
            }
            let qm = rem.terms[0].0.div_opt(&d_lm, self.nvars)?;
            let qc = rem.terms[0].1.div_exact_opt(d_lc)?;
            let prod = divisor.scale_monom(&qc, &qm)?;
            rem = rem.sub(&prod)?;
            quot_terms.push((qm, qc));
        }

        Some(Self {
            nvars: self.nvars,
            terms: quot_terms,
        })
    }
}

// ============================================================================
// 3. Multivariate Polynomial GCD (Gauss Projection + Modular F_p Filter +
//    Heuristic Evaluation GCD + Collins Subresultant PRS)
// ============================================================================

pub fn gcd_poly(a: &MultiPoly, b: &MultiPoly) -> Option<MultiPoly> {
    let nvars = a.nvars;
    if a.is_zero() {
        return Some(b.abs_lead());
    }
    if b.is_zero() {
        return Some(a.abs_lead());
    }
    let (ca, ma, pa) = a.extract_int_and_monom_content();
    let (cb, mb, pb) = b.extract_int_and_monom_content();
    let cg = ca.abs().gcd(&cb.abs());
    let mg = ma.gcd(&mb, nvars);
    let pg = gcd_primitive(&pa, &pb)?;
    pg.scale_monom(&cg, &mg)
}

fn gcd_primitive(pa: &MultiPoly, pb: &MultiPoly) -> Option<MultiPoly> {
    let nvars = pa.nvars;
    if pa.is_constant() || pb.is_constant() {
        return Some(MultiPoly::one(nvars));
    }
    if pa == pb {
        return Some(pa.clone());
    }
    if pa.total_deg() >= pb.total_deg() && pa.try_div_exact(pb).is_some() {
        return Some(pb.clone());
    }
    if pb.total_deg() >= pa.total_deg() && pb.try_div_exact(pa).is_some() {
        return Some(pa.clone());
    }

    let deg_a = pa.max_degs();
    let deg_b = pb.max_degs();

    // 1. Gauss's Lemma Variable Projection:
    // Any variable present in `pa` with degree 0 in `pb` cannot appear in `gcd(pa, pb)`.
    let mut only_in_a = [false; MAX_VARS];
    let mut has_only_a = false;
    let mut only_in_b = [false; MAX_VARS];
    let mut has_only_b = false;
    for v in 0..nvars {
        if deg_a[v] > 0 && deg_b[v] == 0 {
            only_in_a[v] = true;
            has_only_a = true;
        } else if deg_b[v] > 0 && deg_a[v] == 0 {
            only_in_b[v] = true;
            has_only_b = true;
        }
    }
    if has_only_a {
        return gcd_by_projection(pa, pb, &only_in_a);
    }
    if has_only_b {
        return gcd_by_projection(pb, pa, &only_in_b);
    }

    // Collect shared active variables
    let active_vars: Vec<usize> = (0..nvars).filter(|&v| deg_a[v] > 0).collect();
    if active_vars.is_empty() {
        return Some(MultiPoly::one(nvars));
    }
    if active_vars.len() == 1 {
        return gcd_univariate_prim(pa, pb, active_vars[0]);
    }

    // 2. Pick main variable minimizing `min(deg_a[v], deg_b[v])` (then `max(deg_a[v], deg_b[v])`)
    let main_v = *active_vars
        .iter()
        .min_by_key(|&&v| (deg_a[v].min(deg_b[v]), deg_a[v].max(deg_b[v]), v))
        .unwrap();

    // 3. Decompose `pa, pb` in `R[main_v]` where `R = Z[active_vars \ {main_v}]`
    let mut a_uni = to_univariate_in(pa, main_v);
    let mut b_uni = to_univariate_in(pb, main_v);

    let cont_a = gcd_poly_slice(&a_uni, nvars)?;
    let cont_b = gcd_poly_slice(&b_uni, nvars)?;
    let cont_g = gcd_poly(&cont_a, &cont_b)?;

    if !cont_a.is_one() {
        for c in &mut a_uni {
            if !c.is_zero() {
                *c = c.try_div_exact(&cont_a)?;
            }
        }
    }
    if !cont_b.is_one() {
        for c in &mut b_uni {
            if !c.is_zero() {
                *c = c.try_div_exact(&cont_b)?;
            }
        }
    }

    let a_prim = from_univariate_in(&a_uni, main_v, nvars)?;
    let b_prim = from_univariate_in(&b_uni, main_v, nvars)?;

    if a_prim == b_prim {
        return a_prim.mul(&cont_g);
    }
    if a_prim.total_deg() >= b_prim.total_deg() && a_prim.try_div_exact(&b_prim).is_some() {
        return b_prim.mul(&cont_g);
    }
    if b_prim.total_deg() >= a_prim.total_deg() && b_prim.try_div_exact(&a_prim).is_some() {
        return a_prim.mul(&cont_g);
    }

    // 4. Deterministic Modular `F_p[main_v]` Coprimality Filter!
    // If `deg(gcd_{F_p}(A_prim(x, alpha), B_prim(x, alpha))) == 0` with non-vanishing leading coeffs,
    // then `gcd(A_prim, B_prim) == 1` with 100% mathematical certainty!
    if let Some(mod_deg) = modular_univariate_gcd_deg_bound(&a_uni, &b_uni, &active_vars, main_v) {
        if mod_deg == 0 {
            return Some(cont_g);
        }
    }

    // 5. Try fast certified Heuristic Evaluation GCD (`gcdheu`) when degrees >= 2 and coefficients fit in `Small`
    if (a_uni.len() > 3 || b_uni.len() > 3) && active_vars.len() >= 2 {
        if let Some(g_heu) = try_certified_heuristic_gcd(&a_prim, &b_prim, &active_vars, main_v) {
            return g_heu.mul(&cont_g);
        }
    }

    // 6. Exact Collins Subresultant PRS over `R[main_v]`
    let g_prim = subresultant_prs(&a_uni, &b_uni, main_v, nvars)?;
    g_prim.mul(&cont_g)
}

/// Partition `has_extra` by monomials in `extra_mask` and fold GCD against `base` (which lacks `extra_mask`).
fn gcd_by_projection(
    has_extra: &MultiPoly,
    base: &MultiPoly,
    extra_mask: &[bool; MAX_VARS],
) -> Option<MultiPoly> {
    let nvars = has_extra.nvars;
    let mut buckets: FxHashMap<Monom, Vec<(Monom, ZInt)>> = FxHashMap::default();
    for (m, c) in &has_extra.terms {
        let mut key_m = Monom::ZERO;
        let mut rem_m = Monom::ZERO;
        for v in 0..nvars {
            if extra_mask[v] {
                key_m.exps[v] = m.exps[v];
                key_m.deg += m.exps[v] as u32;
            } else {
                rem_m.exps[v] = m.exps[v];
                rem_m.deg += m.exps[v] as u32;
            }
        }
        buckets.entry(key_m).or_default().push((rem_m, c.clone()));
    }

    let mut coeff_polys: Vec<MultiPoly> = buckets
        .into_values()
        .map(|mut ts| {
            ts.sort_unstable_by(|a, b| b.0.cmp(&a.0));
            MultiPoly { nvars, terms: ts }
        })
        .collect();
    // Start with smallest coefficient polynomials first for instant pruning
    coeff_polys.sort_unstable_by_key(|p| (p.terms.len(), p.total_deg()));

    let mut g = base.clone();
    for cp in &coeff_polys {
        if cp.try_div_exact(&g).is_some() {
            continue;
        }
        g = gcd_poly(&g, cp)?;
        let (_, _, gp) = g.extract_int_and_monom_content();
        g = gp;
        if g.is_constant() {
            return Some(MultiPoly::one(nvars));
        }
        // Early-exit certificate: if `g` already divides the entire `has_extra`, we are done!
        if has_extra.try_div_exact(&g).is_some() {
            return Some(g);
        }
    }
    Some(g)
}

/// Primitive PRS for univariate polynomials in variable `v` (`pa, pb` primitive and monomial-free).
fn gcd_univariate_prim(pa: &MultiPoly, pb: &MultiPoly, v: usize) -> Option<MultiPoly> {
    let nvars = pa.nvars;
    let mut a = if pa.deg_in(v) >= pb.deg_in(v) {
        pa.clone()
    } else {
        pb.clone()
    };
    let mut b = if pa.deg_in(v) >= pb.deg_in(v) {
        pb.clone()
    } else {
        pa.clone()
    };

    // Quick modular coprimality check in F_p[v]
    let d1 = mod_uni_gcd_deg_single(&a, &b, v, MOD_PRIME_1);
    if d1 == Some(0) {
        return Some(MultiPoly::one(nvars));
    }

    while !b.is_zero() {
        let deg_b = b.deg_in(v);
        if deg_b == 0 {
            return Some(MultiPoly::one(nvars));
        }
        let mut r = a;
        let lc_b = b.terms[0].1.clone();
        while !r.is_zero() {
            let deg_r = r.deg_in(v);
            if deg_r < deg_b || r.terms[0].0.exps[v] < deg_b {
                break;
            }
            let diff_d = deg_r - deg_b;
            let lc_r = r.terms[0].1.clone();
            let g = lc_b.gcd(&lc_r);
            let mult_r = lc_b.div_exact_opt(&g).unwrap();
            let mult_b = lc_r.div_exact_opt(&g).unwrap();
            let shift_m = Monom::var(v, diff_d);
            let r_scaled = r.scale(&mult_r);
            let b_shifted = b.scale_monom(&mult_b, &shift_m)?;
            r = r_scaled.sub(&b_shifted)?;
        }
        if r.is_zero() {
            let (_, _, bp) = b.extract_int_and_monom_content();
            return Some(bp);
        }
        let (_, _, rp) = r.extract_int_and_monom_content();
        a = b;
        b = rp;
    }
    let (_, _, ap) = a.extract_int_and_monom_content();
    Some(ap)
}

fn mod_uni_gcd_deg_single(a: &MultiPoly, b: &MultiPoly, v: usize, p: u64) -> Option<usize> {
    let da = a.deg_in(v) as usize;
    let db = b.deg_in(v) as usize;
    let mut fa = vec![0u64; da + 1];
    let mut fb = vec![0u64; db + 1];
    for (m, c) in &a.terms {
        fa[m.exps[v] as usize] = c.rem_mod_u64(p);
    }
    for (m, c) in &b.terms {
        fb[m.exps[v] as usize] = c.rem_mod_u64(p);
    }
    if *fa.last()? == 0 || *fb.last()? == 0 {
        return None;
    }
    Some(fp_poly_gcd_deg(fa, fb, p))
}

fn to_univariate_in(p: &MultiPoly, main_v: usize) -> Vec<MultiPoly> {
    let d = p.deg_in(main_v) as usize;
    let mut buckets: Vec<Vec<(Monom, ZInt)>> = vec![Vec::new(); d + 1];
    for (m, c) in &p.terms {
        let e = m.exps[main_v] as usize;
        let mut rm = *m;
        rm.exps[main_v] = 0;
        rm.deg -= e as u32;
        buckets[e].push((rm, c.clone()));
    }
    buckets
        .into_iter()
        .map(|mut ts| {
            ts.sort_unstable_by(|a, b| b.0.cmp(&a.0));
            MultiPoly {
                nvars: p.nvars,
                terms: ts,
            }
        })
        .collect()
}

fn from_univariate_in(coeffs: &[MultiPoly], main_v: usize, nvars: usize) -> Option<MultiPoly> {
    let mut terms = Vec::new();
    for (e, cp) in coeffs.iter().enumerate() {
        if cp.is_zero() {
            continue;
        }
        let vm = Monom::var(main_v, e as u16);
        for (m, c) in &cp.terms {
            let nm = m.checked_mul(&vm, nvars)?;
            terms.push((nm, c.clone()));
            if terms.len() > MAX_POLY_TERMS {
                return None;
            }
        }
    }
    terms.sort_unstable_by(|a, b| b.0.cmp(&a.0));
    Some(MultiPoly { nvars, terms })
}

fn gcd_poly_slice(polys: &[MultiPoly], nvars: usize) -> Option<MultiPoly> {
    let mut non_zero: Vec<&MultiPoly> = polys.iter().filter(|p| !p.is_zero()).collect();
    if non_zero.is_empty() {
        return Some(MultiPoly::zero(nvars));
    }
    non_zero.sort_unstable_by_key(|p| (p.terms.len(), p.total_deg()));
    let mut g = non_zero[0].abs_lead();
    for &p in &non_zero[1..] {
        if g.is_one() {
            return Some(g);
        }
        if p.try_div_exact(&g).is_some() {
            continue;
        }
        g = gcd_poly(&g, p)?;
    }
    Some(g)
}

/// Evaluate `a_uni, b_uni` at deterministic points in `F_p` (where `lc != 0`) and return an exact
/// upper bound on `deg_{main_v}(gcd(A_prim, B_prim))`.
fn modular_univariate_gcd_deg_bound(
    a_uni: &[MultiPoly],
    b_uni: &[MultiPoly],
    active_vars: &[usize],
    main_v: usize,
) -> Option<usize> {
    let lc_a = a_uni.last()?;
    let lc_b = b_uni.last()?;
    let mut min_bound: Option<usize> = None;

    for (attempt, p) in [(0u64, MOD_PRIME_1), (1u64, MOD_PRIME_2), (2u64, MOD_PRIME_1)] {
        let mut pt = [0u64; MAX_VARS];
        for &v in active_vars {
            if v != main_v {
                let h = ((v as u64 + 3)
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(attempt * 1442695040888963407 + 17))
                    % (p - 2)
                    + 2;
                pt[v] = h;
            }
        }
        if eval_poly_mod(lc_a, &pt, p) == 0 || eval_poly_mod(lc_b, &pt, p) == 0 {
            continue;
        }
        let fa: Vec<u64> = a_uni.iter().map(|c| eval_poly_mod(c, &pt, p)).collect();
        let fb: Vec<u64> = b_uni.iter().map(|c| eval_poly_mod(c, &pt, p)).collect();
        let d = fp_poly_gcd_deg(fa, fb, p);
        min_bound = Some(min_bound.map_or(d, |m| m.min(d)));
        if d == 0 {
            return Some(0);
        }
    }
    min_bound
}

fn eval_poly_mod(poly: &MultiPoly, pt: &[u64; MAX_VARS], p: u64) -> u64 {
    let mut sum: u64 = 0;
    for (m, c) in &poly.terms {
        let mut term = c.rem_mod_u64(p);
        if term == 0 {
            continue;
        }
        for v in 0..poly.nvars {
            let e = m.exps[v];
            if e > 0 {
                term = (term * pow_mod_u64(pt[v], e as u32, p)) % p;
            }
        }
        sum += term;
        if sum >= p {
            sum -= p;
        }
    }
    sum
}

fn pow_mod_u64(mut base: u64, mut exp: u32, p: u64) -> u64 {
    let mut acc = 1u64;
    base %= p;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = (acc * base) % p;
        }
        exp >>= 1;
        base = (base * base) % p;
    }
    acc
}

fn fp_poly_gcd_deg(mut a: Vec<u64>, mut b: Vec<u64>, p: u64) -> usize {
    let trim = |v: &mut Vec<u64>| {
        while v.last() == Some(&0) {
            v.pop();
        }
    };
    trim(&mut a);
    trim(&mut b);
    while !b.is_empty() {
        let db = b.len() - 1;
        if db == 0 {
            return 0;
        }
        let inv_lcb = pow_mod_u64(b[db], (p - 2) as u32, p);
        while a.len() >= b.len() {
            let da = a.len() - 1;
            let shift = da - db;
            let factor = (a[da] * inv_lcb) % p;
            for i in 0..=db {
                let sub = (factor * b[i]) % p;
                a[i + shift] = if a[i + shift] >= sub {
                    a[i + shift] - sub
                } else {
                    a[i + shift] + p - sub
                };
            }
            trim(&mut a);
        }
        std::mem::swap(&mut a, &mut b);
    }
    a.len().saturating_sub(1)
}

/// Certified Char-Geddes-Gonnet Heuristic GCD (`gcdheu`):
/// Evaluates one variable `eval_v != main_v` at a large integer `xi`, computes `(k-1)`-variable GCD,
/// reconstructs `G` via symmetric `xi`-adic digits, and verifies exact divisibility + cofactor coprimality!
fn try_certified_heuristic_gcd(
    a_prim: &MultiPoly,
    b_prim: &MultiPoly,
    active_vars: &[usize],
    main_v: usize,
) -> Option<MultiPoly> {
    let eval_v = *active_vars.iter().find(|&&v| v != main_v)?;
    let d_eval = a_prim.deg_in(eval_v).max(b_prim.deg_in(eval_v));
    if d_eval > 14 {
        return None;
    }
    let max_a = a_prim
        .terms
        .iter()
        .map(|(_, c)| c.to_i128().map(|x| x.unsigned_abs()))
        .collect::<Option<Vec<u128>>>()?
        .into_iter()
        .max()?;
    let max_b = b_prim
        .terms
        .iter()
        .map(|(_, c)| c.to_i128().map(|x| x.unsigned_abs()))
        .collect::<Option<Vec<u128>>>()?
        .into_iter()
        .max()?;
    let bound = max_a.min(max_b);
    if bound > 100_000_000 {
        return None;
    }
    let mut xi = (2 * bound + 29) as i128;

    for _ in 0..2 {
        let xi_z = ZInt::from_i128(xi);
        let a_ev = eval_var_zint(a_prim, eval_v, &xi_z)?;
        let b_ev = eval_var_zint(b_prim, eval_v, &xi_z)?;
        if !a_ev.is_zero() && !b_ev.is_zero() {
            let g_ev = gcd_poly(&a_ev, &b_ev)?;
            let g_cand_raw = lift_xi_adic(&g_ev, eval_v, &xi_z)?;
            let (_, _, g_cand) = g_cand_raw.extract_int_and_monom_content();
            if !g_cand.is_constant() {
                if let (Some(qa), Some(qb)) = (
                    a_prim.try_div_exact(&g_cand),
                    b_prim.try_div_exact(&g_cand),
                ) {
                    // Certify cofactors `qa, qb` have no remaining common factor in `main_v`!
                    let qa_u = to_univariate_in(&qa, main_v);
                    let qb_u = to_univariate_in(&qb, main_v);
                    if modular_univariate_gcd_deg_bound(&qa_u, &qb_u, active_vars, main_v)
                        == Some(0)
                    {
                        return Some(g_cand);
                    }
                }
            }
        }
        xi = xi.saturating_mul(2).saturating_add(7);
    }
    None
}

fn eval_var_zint(poly: &MultiPoly, v: usize, xi: &ZInt) -> Option<MultiPoly> {
    let mut acc: FxHashMap<Monom, ZInt> = FxHashMap::default();
    for (m, c) in &poly.terms {
        let e = m.exps[v];
        let mut rm = *m;
        rm.exps[v] = 0;
        rm.deg -= e as u32;
        let val = if e == 0 {
            c.clone()
        } else {
            c.mul(&xi.pow_u32(e as u32))
        };
        if let Some(prev) = acc.get_mut(&rm) {
            *prev = prev.add(&val);
        } else {
            acc.insert(rm, val);
        }
    }
    let mut terms: Vec<(Monom, ZInt)> = acc.into_iter().filter(|(_, c)| !c.is_zero()).collect();
    terms.sort_unstable_by(|a, b| b.0.cmp(&a.0));
    Some(MultiPoly {
        nvars: poly.nvars,
        terms,
    })
}

fn lift_xi_adic(poly_ev: &MultiPoly, v: usize, xi: &ZInt) -> Option<MultiPoly> {
    let half_xi = xi.div_rem(&ZInt::from_i64(2)).0;
    let neg_half_xi = half_xi.neg();
    let mut terms = Vec::new();
    for (m, c) in &poly_ev.terms {
        let mut cur = c.clone();
        let mut exp: u16 = 0;
        while !cur.is_zero() {
            if exp > 64 {
                return None;
            }
            let (mut q, mut r) = cur.div_rem(xi);
            if r > half_xi {
                r = r.sub(xi);
                q = q.add(&ZInt::ONE);
            } else if r <= neg_half_xi {
                r = r.add(xi);
                q = q.sub(&ZInt::ONE);
            }
            if !r.is_zero() {
                let mut nm = *m;
                nm.exps[v] = exp;
                nm.deg += exp as u32;
                terms.push((nm, r));
            }
            cur = q;
            exp += 1;
        }
    }
    terms.sort_unstable_by(|a, b| b.0.cmp(&a.0));
    Some(MultiPoly {
        nvars: poly_ev.nvars,
        terms,
    })
}

/// Exact Collins Subresultant Polynomial Remainder Sequence over `R[main_v]`.
fn subresultant_prs(
    a_in: &[MultiPoly],
    b_in: &[MultiPoly],
    main_v: usize,
    nvars: usize,
) -> Option<MultiPoly> {
    let (mut f1, mut f2) = if a_in.len() >= b_in.len() {
        (a_in.to_vec(), b_in.to_vec())
    } else {
        (b_in.to_vec(), a_in.to_vec())
    };
    trim_uni(&mut f1);
    trim_uni(&mut f2);

    let mut g = MultiPoly::one(nvars);
    let mut h = MultiPoly::one(nvars);

    while !f2.is_empty() {
        let deg1 = f1.len() - 1;
        let deg2 = f2.len() - 1;
        if deg2 == 0 {
            return Some(MultiPoly::one(nvars));
        }
        let delta = deg1 - deg2;
        let mut r = f1.clone();
        let lc_f2 = f2[deg2].clone();
        let mut e_rem = delta + 1;

        while !r.is_empty() && r.len() - 1 >= deg2 {
            let deg_r = r.len() - 1;
            let shift = deg_r - deg2;
            let lc_r = r[deg_r].clone();

            let mut next_r = vec![MultiPoly::zero(nvars); deg_r];
            for i in 0..deg_r {
                if !r[i].is_zero() {
                    next_r[i] = r[i].mul(&lc_f2)?;
                }
            }
            for j in 0..deg2 {
                if !f2[j].is_zero() {
                    let sub_term = f2[j].mul(&lc_r)?;
                    next_r[j + shift] = next_r[j + shift].sub(&sub_term)?;
                }
            }
            trim_uni(&mut next_r);
            r = next_r;
            e_rem -= 1;
        }

        if r.is_empty() {
            let cont = gcd_poly_slice(&f2, nvars)?;
            for c in &mut f2 {
                if !c.is_zero() {
                    *c = c.try_div_exact(&cont)?;
                }
            }
            let res = from_univariate_in(&f2, main_v, nvars)?;
            return Some(res.abs_lead());
        }

        if e_rem > 0 {
            let scale_pow = lc_f2.pow_u32(e_rem as u32)?;
            for c in &mut r {
                if !c.is_zero() {
                    *c = c.mul(&scale_pow)?;
                }
            }
        }

        if r.len() == 1 {
            return Some(MultiPoly::one(nvars));
        }

        // Exact subresultant divisor `(-1)^(delta + 1) * g * h^delta`
        let h_pow = h.pow_u32(delta as u32)?;
        let mut denom = g.mul(&h_pow)?;
        if (delta + 1) % 2 == 1 {
            denom = denom.neg();
        }

        let mut next_f2 = Vec::with_capacity(r.len());
        let mut exact_ok = true;
        for c in &r {
            if c.is_zero() {
                next_f2.push(MultiPoly::zero(nvars));
            } else if let Some(q) = c.try_div_exact(&denom) {
                next_f2.push(q);
            } else {
                exact_ok = false;
                break;
            }
        }
        if !exact_ok {
            // Fallback to primitive PRS reduction if `MAX_POLY_TERMS` truncated anything
            let cont_r = gcd_poly_slice(&r, nvars)?;
            next_f2.clear();
            for c in &r {
                next_f2.push(if c.is_zero() {
                    MultiPoly::zero(nvars)
                } else {
                    c.try_div_exact(&cont_r)?
                });
            }
            g = MultiPoly::one(nvars);
            h = MultiPoly::one(nvars);
            f1 = f2;
            f2 = next_f2;
            continue;
        }

        let next_g = lc_f2;
        let next_h = if delta == 0 {
            h
        } else if delta == 1 {
            next_g.clone()
        } else {
            let g_pow = next_g.pow_u32(delta as u32)?;
            let h_div = h.pow_u32((delta - 1) as u32)?;
            g_pow.try_div_exact(&h_div)?
        };

        f1 = f2;
        f2 = next_f2;
        g = next_g;
        h = next_h;
    }

    let cont = gcd_poly_slice(&f1, nvars)?;
    for c in &mut f1 {
        if !c.is_zero() {
            *c = c.try_div_exact(&cont)?;
        }
    }
    let res = from_univariate_in(&f1, main_v, nvars)?;
    Some(res.abs_lead())
}

fn trim_uni(v: &mut Vec<MultiPoly>) {
    while v.last().map_or(false, |p| p.is_zero()) {
        v.pop();
    }
}

// ============================================================================
// 4. Yun's Characteristic-0 Multivariate Square-Free Factorization (`sqf_decompose`)
// ============================================================================

/// Decompose `poly = signed_int * monom * \prod_i (factor_i ^ mult_i)`
/// where each `factor_i` is non-constant, square-free, integer-primitive, monomial-free, and `lc > 0`.
pub fn sqf_decompose(poly: &MultiPoly) -> Option<(ZInt, Monom, Vec<(MultiPoly, u32)>)> {
    if poly.is_zero() {
        return Some((ZInt::ZERO, Monom::ZERO, Vec::new()));
    }
    let (signed_c, monom, prim) = poly.extract_int_and_monom_content();
    if prim.is_constant() {
        return Some((signed_c, monom, Vec::new()));
    }
    let mut factors = Vec::new();
    sqf_primitive_rec(&prim, &mut factors)?;
    Some((signed_c, monom, factors))
}

fn sqf_primitive_rec(prim: &MultiPoly, out: &mut Vec<(MultiPoly, u32)>) -> Option<()> {
    if prim.is_constant() {
        return Some(());
    }
    let degs = prim.max_degs();
    // Pick active variable of minimum positive degree
    let Some(main_v) = (0..prim.nvars)
        .filter(|&v| degs[v] > 0)
        .min_by_key(|&v| (degs[v], v))
    else {
        return Some(());
    };

    // Extract content in `R = Z[vars \ {main_v}]` so `f` has no factors independent of `main_v`!
    let uni = to_univariate_in(prim, main_v);
    let cont = gcd_poly_slice(&uni, prim.nvars)?;
    let f = if !cont.is_constant() {
        sqf_primitive_rec(&cont, out)?;
        prim.try_div_exact(&cont)?
    } else {
        prim.clone()
    };

    if f.is_constant() {
        return Some(());
    }

    // Yun's algorithm wrt `main_v`
    let df = f.deriv(main_v);
    if df.is_zero() {
        out.push((f.abs_lead(), 1));
        return Some(());
    }
    let g = gcd_poly(&f, &df)?;
    if g.is_constant() {
        out.push((f.abs_lead(), 1));
        return Some(());
    }

    let mut w = f.try_div_exact(&g)?;
    let mut y = df.try_div_exact(&g)?;
    let dw = w.deriv(main_v);
    let mut z = y.sub(&dw)?;
    let mut mult = 1u32;

    while !z.is_zero() {
        let fm = gcd_poly(&w, &z)?;
        if !fm.is_constant() {
            out.push((fm.abs_lead(), mult));
            w = w.try_div_exact(&fm)?;
            y = z.try_div_exact(&fm)?;
        } else {
            y = z;
        }
        let next_dw = w.deriv(main_v);
        z = y.sub(&next_dw)?;
        mult += 1;
        if mult > 256 {
            break;
        }
    }
    if !w.is_constant() {
        out.push((w.abs_lead(), mult));
    }
    Some(())
}

// ============================================================================
// 5. Exact Rational Function `RatFunc = num / den` & Block Laurent Splitting
// ============================================================================

#[derive(Clone, Debug)]
pub struct RatFunc {
    pub num: MultiPoly,
    pub den: MultiPoly,
}

impl RatFunc {
    pub fn zero(nvars: usize) -> Self {
        Self {
            num: MultiPoly::zero(nvars),
            den: MultiPoly::one(nvars),
        }
    }

    pub fn one(nvars: usize) -> Self {
        Self {
            num: MultiPoly::one(nvars),
            den: MultiPoly::one(nvars),
        }
    }

    pub fn from_rat(nvars: usize, r: Rat) -> Self {
        if r.is_zero() {
            Self::zero(nvars)
        } else {
            Self {
                num: MultiPoly::from_i64(nvars, r.num),
                den: MultiPoly::from_i64(nvars, r.den),
            }
        }
    }

    pub fn from_poly(p: MultiPoly) -> Self {
        let nvars = p.nvars;
        Self {
            num: p,
            den: MultiPoly::one(nvars),
        }
    }

    pub fn new_reduced(num: MultiPoly, den: MultiPoly) -> Option<Self> {
        if den.is_zero() {
            return None;
        }
        if num.is_zero() {
            return Some(Self::zero(num.nvars));
        }
        let g = gcd_poly(&num, &den)?;
        let mut rn = num.try_div_exact(&g)?;
        let mut rd = den.try_div_exact(&g)?;
        if rd.terms[0].1.signum() < 0 {
            rn = rn.neg();
            rd = rd.neg();
        }
        Some(Self { num: rn, den: rd })
    }

    pub fn neg(&self) -> Self {
        Self {
            num: self.num.neg(),
            den: self.den.clone(),
        }
    }

    /// Henrici's exact reduced rational addition (`G = gcd(Q1, Q2)`, `H = gcd(num, G)`).
    pub fn add(&self, rhs: &Self) -> Option<Self> {
        if self.num.is_zero() {
            return Some(rhs.clone());
        }
        if rhs.num.is_zero() {
            return Some(self.clone());
        }
        if self.den == rhs.den {
            let s = self.num.add(&rhs.num)?;
            return Self::new_reduced(s, self.den.clone());
        }
        let g = gcd_poly(&self.den, &rhs.den)?;
        let q1 = self.den.try_div_exact(&g)?;
        let q2 = rhs.den.try_div_exact(&g)?;
        let t1 = self.num.mul(&q2)?;
        let t2 = rhs.num.mul(&q1)?;
        let num = t1.add(&t2)?;
        if num.is_zero() {
            return Some(Self::zero(self.num.nvars));
        }
        let h = gcd_poly(&num, &g)?;
        let mut final_num = num.try_div_exact(&h)?;
        let g_red = g.try_div_exact(&h)?;
        let q12 = q1.mul(&q2)?;
        let mut final_den = g_red.mul(&q12)?;
        if final_den.terms[0].1.signum() < 0 {
            final_num = final_num.neg();
            final_den = final_den.neg();
        }
        Some(Self {
            num: final_num,
            den: final_den,
        })
    }

    /// Cross-canceled multiplication (`gcd(P1, Q2)` and `gcd(P2, Q1)` before multiplying).
    pub fn mul(&self, rhs: &Self) -> Option<Self> {
        if self.num.is_zero() || rhs.num.is_zero() {
            return Some(Self::zero(self.num.nvars));
        }
        let g1 = gcd_poly(&self.num, &rhs.den)?;
        let g2 = gcd_poly(&rhs.num, &self.den)?;
        let p1 = self.num.try_div_exact(&g1)?;
        let q2 = rhs.den.try_div_exact(&g1)?;
        let p2 = rhs.num.try_div_exact(&g2)?;
        let q1 = self.den.try_div_exact(&g2)?;
        let mut num = p1.mul(&p2)?;
        let mut den = q1.mul(&q2)?;
        if den.terms[0].1.signum() < 0 {
            num = num.neg();
            den = den.neg();
        }
        Some(Self { num, den })
    }

    pub fn pow_i64(&self, exp: i64) -> Option<Self> {
        let nvars = self.num.nvars;
        if exp == 0 {
            return Some(Self::one(nvars));
        }
        if self.num.is_zero() {
            return if exp > 0 {
                Some(Self::zero(nvars))
            } else {
                None
            };
        }
        let abs_e = u32::try_from(exp.unsigned_abs()).ok()?;
        let pn = self.num.pow_u32(abs_e)?;
        let pd = self.den.pow_u32(abs_e)?;
        if exp > 0 {
            Some(Self { num: pn, den: pd })
        } else {
            let (mut num, mut den) = (pd, pn);
            if den.terms[0].1.signum() < 0 {
                num = num.neg();
                den = den.neg();
            }
            Some(Self { num, den })
        }
    }
}

/// Block-order division with remainder `scale * dividend = quot * divisor + rem`
/// prioritizing variables appearing in `divisor` so ideal reduction modulo `divisor` occurs cleanly!
pub fn div_rem_by_factor(
    dividend: &MultiPoly,
    divisor: &MultiPoly,
) -> Option<(ZInt, MultiPoly, MultiPoly)> {
    if divisor.is_zero() || divisor.is_constant() || dividend.is_zero() {
        return None;
    }
    let nvars = dividend.nvars;
    let div_degs = divisor.max_degs();
    let mut b_mask = [false; MAX_VARS];
    for v in 0..nvars {
        if div_degs[v] > 0 {
            b_mask[v] = true;
        }
    }

    let block_cmp = |m1: &Monom, m2: &Monom| -> Ordering {
        let mut d1 = 0u32;
        let mut d2 = 0u32;
        for v in 0..nvars {
            if b_mask[v] {
                d1 += m1.exps[v] as u32;
                d2 += m2.exps[v] as u32;
            }
        }
        match d1.cmp(&d2) {
            Ordering::Equal => {}
            ord => return ord,
        }
        for v in 0..nvars {
            if b_mask[v] {
                match m1.exps[v].cmp(&m2.exps[v]) {
                    Ordering::Equal => {}
                    ord => return ord,
                }
            }
        }
        m1.cmp(m2)
    };

    // Find leading term of `divisor` in block order
    let (b_lm, b_lc) = divisor
        .terms
        .iter()
        .max_by(|a, b| block_cmp(&a.0, &b.0))?
        .clone();

    let mut scale = ZInt::ONE;
    let mut quot = MultiPoly::zero(nvars);
    let mut rem = dividend.clone();
    let mut steps = 0usize;

    loop {
        steps += 1;
        if steps > 4_000 {
            return None;
        }
        // Find highest block-order term of `rem` divisible by `b_lm`
        let mut best_div: Option<(Monom, ZInt)> = None;
        for (rm, rc) in &rem.terms {
            if rm.div_opt(&b_lm, nvars).is_some() {
                if best_div
                    .as_ref()
                    .map_or(true, |(bm, _)| block_cmp(rm, bm) == Ordering::Greater)
                {
                    best_div = Some((*rm, rc.clone()));
                }
            }
        }
        let Some((rm, rc)) = best_div else {
            break;
        };
        let u_monom = rm.div_opt(&b_lm, nvars)?;
        let g = rc.abs().gcd(&b_lc.abs());
        let s_mult = b_lc.abs().div_exact_opt(&g)?;
        let q_coeff = if b_lc.signum() < 0 {
            rc.div_exact_opt(&g)?.neg()
        } else {
            rc.div_exact_opt(&g)?
        };

        if !s_mult.is_one() {
            scale = scale.mul(&s_mult);
            quot = quot.scale(&s_mult);
            rem = rem.scale(&s_mult);
        }
        let q_term = MultiPoly {
            nvars,
            terms: vec![(u_monom, q_coeff.clone())],
        };
        quot = quot.add(&q_term)?;
        let sub_poly = divisor.scale_monom(&q_coeff, &u_monom)?;
        rem = rem.sub(&sub_poly)?;
    }

    if quot.is_zero() {
        None
    } else {
        Some((scale, quot, rem))
    }
}

// ============================================================================
// 6. AST <-> `RatFunc` Bridge, `poly_simplify_ast`, & `poly_laurent_candidates`
// ============================================================================

struct PolyContext {
    vars: Vec<NodeId>,
    var_map: FxHashMap<NodeId, usize>,
    /// Bases `B` that appear with half-integer powers `m/2` inside the current algebraic scope
    /// are mapped to variable `sqrt(B)` so `B^k = (sqrt(B))^(2k)` and `B^(m/2) = (sqrt(B))^m`!
    half_pow_bases: FxHashMap<NodeId, usize>,
}

impl PolyContext {
    fn new() -> Self {
        Self {
            vars: Vec::new(),
            var_map: FxHashMap::default(),
            half_pow_bases: FxHashMap::default(),
        }
    }

    fn intern_var(&mut self, node: NodeId) -> Option<usize> {
        if let Some(&idx) = self.var_map.get(&node) {
            return Some(idx);
        }
        if self.vars.len() >= MAX_VARS {
            return None;
        }
        let idx = self.vars.len();
        self.vars.push(node);
        self.var_map.insert(node, idx);
        Some(idx)
    }

    fn scan_scope(&mut self, arena: &mut Arena, root: NodeId) -> bool {
        let mut visited: FxHashMap<NodeId, bool> = FxHashMap::default();
        let mut half_bases: Vec<NodeId> = Vec::new();
        self.collect_half_bases(arena, root, &mut visited, &mut half_bases);
        for b in half_bases {
            let sq_node = arena.q_sqrt(b);
            let Some(v_idx) = self.intern_var(sq_node) else {
                return false;
            };
            self.half_pow_bases.insert(b, v_idx);
        }
        let mut visited2: FxHashMap<NodeId, bool> = FxHashMap::default();
        self.intern_scope_vars(arena, root, &mut visited2)
    }

    fn collect_half_bases(
        &self,
        arena: &mut Arena,
        id: NodeId,
        visited: &mut FxHashMap<NodeId, bool>,
        out: &mut Vec<NodeId>,
    ) {
        if visited.contains_key(&id) {
            return;
        }
        visited.insert(id, true);
        match arena.get(id).clone() {
            Node::Rat(_) | Node::Sym(_) => {}
            Node::Add(xs) | Node::Mul(xs) => {
                for &c in xs.iter() {
                    self.collect_half_bases(arena, c, visited, out);
                }
            }
            Node::Op { op: OpKind::Pow, args } => {
                if let Node::Rat(re) = *arena.get(args[1]) {
                    if re.is_integer() {
                        self.collect_half_bases(arena, args[0], visited, out);
                    } else if re.den == 2 {
                        let base = args[0];
                        if let Node::Mul(fs) = arena.get(base).clone() {
                            if fs.iter().all(|&f| arena.is_provably_positive(f)) {
                                for &f in fs.iter() {
                                    if matches!(arena.get(f), Node::Sym(_)) && !out.contains(&f) {
                                        out.push(f);
                                    }
                                }
                                return;
                            }
                        }
                        if matches!(arena.get(base), Node::Sym(_)) && !out.contains(&base) {
                            out.push(base);
                        }
                    }
                }
            }
            Node::Op { .. } => {}
        }
    }

    fn intern_scope_vars(
        &mut self,
        arena: &mut Arena,
        id: NodeId,
        visited: &mut FxHashMap<NodeId, bool>,
    ) -> bool {
        if visited.contains_key(&id) {
            return true;
        }
        visited.insert(id, true);
        if self.half_pow_bases.contains_key(&id) {
            return true;
        }
        match arena.get(id).clone() {
            Node::Rat(_) => true,
            Node::Sym(_) => self.intern_var(id).is_some(),
            Node::Add(xs) | Node::Mul(xs) => {
                for &c in xs.iter() {
                    if !self.intern_scope_vars(arena, c, visited) {
                        return false;
                    }
                }
                true
            }
            Node::Op { op: OpKind::Pow, args } => {
                if let Node::Rat(re) = *arena.get(args[1]) {
                    if re.is_integer() && re.num.unsigned_abs() <= 32 {
                        return self.intern_scope_vars(arena, args[0], visited);
                    } else if re.den == 2 && re.num.unsigned_abs() <= 32 {
                        let base = args[0];
                        if self.half_pow_bases.contains_key(&base) {
                            return true;
                        }
                        if let Node::Mul(fs) = arena.get(base).clone() {
                            if fs.iter().all(|&f| self.half_pow_bases.contains_key(&f)) {
                                return true;
                            }
                        }
                    }
                }
                self.intern_var(id).is_some()
            }
            Node::Op { .. } => self.intern_var(id).is_some(),
        }
    }
}

fn eval_dag_to_ratfunc(
    arena: &Arena,
    id: NodeId,
    ctx: &PolyContext,
    memo: &mut FxHashMap<NodeId, Option<RatFunc>>,
) -> Option<RatFunc> {
    if let Some(cached) = memo.get(&id) {
        return cached.clone();
    }
    let nvars = ctx.vars.len();
    let res: Option<RatFunc> = (|| {
        if let Some(&v_idx) = ctx.half_pow_bases.get(&id) {
            // `B = (sqrt(B))^2`
            let mut m = Monom::ZERO;
            m.exps[v_idx] = 2;
            m.deg = 2;
            return Some(RatFunc::from_poly(MultiPoly {
                nvars,
                terms: vec![(m, ZInt::ONE)],
            }));
        }
        match arena.get(id) {
            Node::Rat(r) => Some(RatFunc::from_rat(nvars, *r)),
            Node::Sym(_) => {
                let &v_idx = ctx.var_map.get(&id)?;
                Some(RatFunc::from_poly(MultiPoly::var(nvars, v_idx)))
            }
            Node::Add(xs) => {
                let mut acc = RatFunc::zero(nvars);
                for &c in xs.iter() {
                    let rc = eval_dag_to_ratfunc(arena, c, ctx, memo)?;
                    acc = acc.add(&rc)?;
                }
                Some(acc)
            }
            Node::Mul(xs) => {
                let mut acc = RatFunc::one(nvars);
                for &c in xs.iter() {
                    let rc = eval_dag_to_ratfunc(arena, c, ctx, memo)?;
                    acc = acc.mul(&rc)?;
                }
                Some(acc)
            }
            Node::Op { op: OpKind::Pow, args } => {
                if let Node::Rat(re) = *arena.get(args[1]) {
                    if re.is_integer() && re.num.unsigned_abs() <= 32 {
                        let base_rf = eval_dag_to_ratfunc(arena, args[0], ctx, memo)?;
                        return base_rf.pow_i64(re.num);
                    } else if re.den == 2 && re.num.unsigned_abs() <= 32 {
                        let base = args[0];
                        if let Some(&v_idx) = ctx.half_pow_bases.get(&base) {
                            let base_rf = RatFunc::from_poly(MultiPoly::var(nvars, v_idx));
                            return base_rf.pow_i64(re.num);
                        }
                        if let Node::Mul(fs) = arena.get(base) {
                            if fs.iter().all(|f| ctx.half_pow_bases.contains_key(f)) {
                                let mut prod = RatFunc::one(nvars);
                                for &f in fs.iter() {
                                    let v_idx = ctx.half_pow_bases[&f];
                                    let rf_f = RatFunc::from_poly(MultiPoly::var(nvars, v_idx));
                                    prod = prod.mul(&rf_f.pow_i64(re.num)?)?;
                                }
                                return Some(prod);
                            }
                        }
                    }
                }
                let &v_idx = ctx.var_map.get(&id)?;
                Some(RatFunc::from_poly(MultiPoly::var(nvars, v_idx)))
            }
            Node::Op { .. } => {
                let &v_idx = ctx.var_map.get(&id)?;
                Some(RatFunc::from_poly(MultiPoly::var(nvars, v_idx)))
            }
        }
    })();
    memo.insert(id, res.clone());
    res
}

fn poly_to_node(arena: &mut Arena, poly: &MultiPoly, vars: &[NodeId]) -> Option<NodeId> {
    if poly.is_zero() {
        return Some(arena.zero);
    }
    let mut sum_terms = Vec::with_capacity(poly.terms.len());
    for (m, c) in &poly.terms {
        let ci = c.to_i64()?;
        let mut factors = Vec::new();
        if ci != 1 || m.is_constant() {
            factors.push(arena.int(ci));
        }
        for v in 0..poly.nvars {
            let e = m.exps[v];
            if e == 1 {
                factors.push(vars[v]);
            } else if e > 1 {
                let en = arena.int(e as i64);
                factors.push(arena.q_pow(vars[v], en));
            }
        }
        sum_terms.push(arena.q_mul(factors));
    }
    Some(arena.q_add(sum_terms))
}

fn ratfunc_to_sqf_node(arena: &mut Arena, rf: &RatFunc, vars: &[NodeId]) -> Option<NodeId> {
    if rf.num.is_zero() {
        return Some(arena.zero);
    }
    let (num_c, num_m, num_sqf) = sqf_decompose(&rf.num)?;
    let (den_c, den_m, den_sqf) = sqf_decompose(&rf.den)?;

    let nc_i64 = num_c.to_i64()?;
    let dc_i64 = den_c.to_i64()?;
    let coeff = Rat::new(nc_i64, dc_i64)?;

    let mut factors = Vec::new();
    if !coeff.is_one() {
        factors.push(arena.rat(coeff));
    }

    for v in 0..rf.num.nvars {
        let ne = num_m.exps[v] as i64;
        let de = den_m.exps[v] as i64;
        let net = ne - de;
        if net == 1 {
            factors.push(vars[v]);
        } else if net != 0 {
            let en = arena.int(net);
            factors.push(arena.q_pow(vars[v], en));
        }
    }

    for (fp, mult) in num_sqf {
        let fn_id = poly_to_node(arena, &fp, vars)?;
        if mult == 1 {
            factors.push(fn_id);
        } else {
            let en = arena.int(mult as i64);
            factors.push(arena.q_pow(fn_id, en));
        }
    }

    for (gp, mult) in den_sqf {
        let gn_id = poly_to_node(arena, &gp, vars)?;
        let en = arena.int(-(mult as i64));
        factors.push(arena.q_pow(gn_id, en));
    }

    if factors.is_empty() {
        Some(arena.one)
    } else {
        Some(arena.q_mul(factors))
    }
}

/// Normalize an arbitrary AST `root` by simplifying non-polynomial operator arguments recursively
/// (`pair(a, b)`, `sqrt(...)`, `sin(...)`, symbolic powers) and reducing every rational-polynomial
/// DAG scope via exact multivariate `gcd(P, Q)` cancellation + Yun's square-free factorization!
pub fn poly_simplify_ast(arena: &mut Arena, root: NodeId) -> NodeId {
    if arena.has_wildcard(root) {
        return root;
    }
    let mut op_memo: FxHashMap<NodeId, NodeId> = FxHashMap::default();
    let pre = simplify_inner_ops(arena, root, &mut op_memo);
    simplify_scope_or_children(arena, pre)
}

fn simplify_inner_ops(
    arena: &mut Arena,
    id: NodeId,
    memo: &mut FxHashMap<NodeId, NodeId>,
) -> NodeId {
    if let Some(&res) = memo.get(&id) {
        return res;
    }
    let res = match arena.get(id).clone() {
        Node::Rat(_) | Node::Sym(_) => id,
        Node::Add(xs) => {
            let mut changed = false;
            let mut nxs = Vec::with_capacity(xs.len());
            for &c in xs.iter() {
                let nc = simplify_inner_ops(arena, c, memo);
                changed |= nc != c;
                nxs.push(nc);
            }
            if changed { arena.q_add(nxs) } else { id }
        }
        Node::Mul(xs) => {
            let mut changed = false;
            let mut nxs = Vec::with_capacity(xs.len());
            for &c in xs.iter() {
                let nc = simplify_inner_ops(arena, c, memo);
                changed |= nc != c;
                nxs.push(nc);
            }
            if changed { arena.q_mul(nxs) } else { id }
        }
        Node::Op { op: OpKind::Pow, args } => {
            if let Node::Rat(re) = *arena.get(args[1]) {
                if re.is_integer() && re.num.unsigned_abs() <= 32 {
                    let nb = simplify_inner_ops(arena, args[0], memo);
                    if nb != args[0] {
                        arena.q_pow(nb, args[1])
                    } else {
                        id
                    }
                } else {
                    // Non-integer rational power (e.g. `sqrt(...)`): fully poly-simplify inside the radical!
                    let nb = poly_simplify_ast(arena, args[0]);
                    if nb != args[0] {
                        arena.q_pow(nb, args[1])
                    } else {
                        id
                    }
                }
            } else {
                // Symbolic power `base ^ exp`: fully poly-simplify `base` and `exp`!
                let nb = poly_simplify_ast(arena, args[0]);
                let ne = poly_simplify_ast(arena, args[1]);
                if nb != args[0] || ne != args[1] {
                    arena.q_pow(nb, ne)
                } else {
                    id
                }
            }
        }
        Node::Op { op, args } => {
            // Opaque/container operator (`pair`, `sin`, `cos`, `log`, `gp`, etc.): simplify each argument!
            let mut changed = false;
            let mut nargs = Vec::with_capacity(args.len());
            for &a in args.iter() {
                let na = poly_simplify_ast(arena, a);
                changed |= na != a;
                nargs.push(na);
            }
            if changed {
                let raw = arena.raw_op(op, nargs);
                arena.quench(raw)
            } else {
                id
            }
        }
    };
    memo.insert(id, res);
    res
}

fn simplify_scope_or_children(arena: &mut Arena, id: NodeId) -> NodeId {
    if matches!(arena.get(id), Node::Rat(_) | Node::Sym(_) | Node::Op { op: OpKind::Custom(_), .. }) {
        return id;
    }
    if let Node::Op { op, .. } = arena.get(id) {
        if *op != OpKind::Pow {
            return id;
        }
    }
    let mut ctx = PolyContext::new();
    if ctx.scan_scope(arena, id) {
        let mut dag_memo = FxHashMap::default();
        if let Some(rf) = eval_dag_to_ratfunc(arena, id, &ctx, &mut dag_memo) {
            if let Some(node) = ratfunc_to_sqf_node(arena, &rf, &ctx.vars) {
                return node;
            }
        }
    }
    // Fallback if variable count > MAX_VARS or degree > budget: simplify children individually
    match arena.get(id).clone() {
        Node::Add(xs) => {
            let nxs: Vec<NodeId> = xs
                .iter()
                .map(|&c| simplify_scope_or_children(arena, c))
                .collect();
            arena.q_add(nxs)
        }
        Node::Mul(xs) => {
            let nxs: Vec<NodeId> = xs
                .iter()
                .map(|&c| simplify_scope_or_children(arena, c))
                .collect();
            arena.q_mul(nxs)
        }
        _ => id,
    }
}

/// Generate Laurent / ideal quotient-remainder split candidates `q / (Q/B) + r / Q`
/// for reduced rational expressions `P / Q` (both over polynomial factors `B` of `Q` and monomial factors!).
pub fn poly_laurent_candidates(arena: &mut Arena, id: NodeId) -> Vec<NodeId> {
    let mut out = Vec::new();
    if arena.has_wildcard(id) {
        return out;
    }
    // Support container ops like `pair(a, b)` argument-wise
    if let Node::Op { op, args } = arena.get(id).clone() {
        if op != OpKind::Pow {
            for i in 0..args.len() {
                let sub_cands = poly_laurent_candidates(arena, args[i]);
                for sc in sub_cands {
                    let mut nargs = args.to_vec();
                    nargs[i] = sc;
                    let raw = arena.raw_op(op, nargs);
                    let q = arena.quench(raw);
                    if q != id && !out.contains(&q) {
                        out.push(q);
                    }
                }
            }
            return out;
        }
    }

    let mut ctx = PolyContext::new();
    if !ctx.scan_scope(arena, id) {
        return out;
    }
    let mut dag_memo = FxHashMap::default();
    let Some(rf) = eval_dag_to_ratfunc(arena, id, &ctx, &mut dag_memo) else {
        return out;
    };
    if rf.num.terms.len() < 2 || rf.den.is_constant() {
        return out;
    }
    let Some((_den_c, den_m, den_sqf)) = sqf_decompose(&rf.den) else {
        return out;
    };

    // 1. Try block-order polynomial division `scale * P = q * B + r` for each square-free factor `B` of `Q`
    for (b_poly, _mult) in &den_sqf {
        if let Some((scale, q_poly, r_poly)) = div_rem_by_factor(&rf.num, b_poly) {
            if !q_poly.is_zero() && !r_poly.is_zero() {
                if let Some(den_div_b) = rf.den.try_div_exact(b_poly) {
                    let d1 = den_div_b.scale(&scale);
                    let d2 = rf.den.scale(&scale);
                    if let (Some(rf1), Some(rf2)) =
                        (RatFunc::new_reduced(q_poly, d1), RatFunc::new_reduced(r_poly, d2))
                    {
                        if let (Some(n1), Some(n2)) = (
                            ratfunc_to_sqf_node(arena, &rf1, &ctx.vars),
                            ratfunc_to_sqf_node(arena, &rf2, &ctx.vars),
                        ) {
                            let cand = arena.q_add2(n1, n2);
                            if cand != id && !out.contains(&cand) {
                                out.push(cand);
                            }
                        }
                    }
                }
            }
        }
    }

    // 2. If `den` has monomial content `M` (e.g. `2 * sqrt(u1) * sqrt(u2)` in A6, or `s1^2 * s2^2`),
    //    try splitting terms of `P` divisible by `M` (or individual variables of `M`) vs remainder!
    if !den_m.is_constant() {
        let m_poly = MultiPoly {
            nvars: rf.num.nvars,
            terms: vec![(den_m, ZInt::ONE)],
        };
        if let Some((scale, q_poly, r_poly)) = div_rem_by_factor(&rf.num, &m_poly) {
            if !q_poly.is_zero() && !r_poly.is_zero() {
                if let Some(den_div_m) = rf.den.try_div_exact(&m_poly) {
                    let d1 = den_div_m.scale(&scale);
                    let d2 = rf.den.scale(&scale);
                    if let (Some(rf1), Some(rf2)) =
                        (RatFunc::new_reduced(q_poly, d1), RatFunc::new_reduced(r_poly, d2))
                    {
                        if let (Some(n1), Some(n2)) = (
                            ratfunc_to_sqf_node(arena, &rf1, &ctx.vars),
                            ratfunc_to_sqf_node(arena, &rf2, &ctx.vars),
                        ) {
                            let cand = arena.q_add2(n1, n2);
                            if cand != id && !out.contains(&cand) {
                                out.push(cand);
                            }
                        }
                    }
                }
            }
        }
    }

    out
}

/// Canonical polynomial key `(MultiPoly_abs_lead, sign)` for detecting algebraically identical
/// polynomial subexpressions (e.g. `p1a*p1b - p1ab*(p1a + p1b)` vs `p1b*(p1a - p1ab) - p1a*p1ab`)
/// during Rissanen Two-Part MDL dictionary discovery!
pub fn canonical_poly_signature(
    arena: &mut Arena,
    id: NodeId,
    global_vars: &mut PolyContextVars,
) -> Option<(MultiPoly, i8)> {
    if arena.has_wildcard(id) {
        return None;
    }
    let rf = eval_poly_only(arena, id, global_vars)?;
    if !rf.den.is_one() || rf.num.is_zero() {
        return None;
    }
    let sign = rf.num.terms[0].1.signum();
    Some((rf.num.abs_lead(), sign))
}

#[derive(Default)]
pub struct PolyContextVars {
    vars: Vec<NodeId>,
    var_map: FxHashMap<NodeId, usize>,
}

impl PolyContextVars {
    pub fn new() -> Self {
        Self::default()
    }

    fn get_or_insert(&mut self, id: NodeId) -> Option<usize> {
        if let Some(&idx) = self.var_map.get(&id) {
            return Some(idx);
        }
        if self.vars.len() >= MAX_VARS {
            return None;
        }
        let idx = self.vars.len();
        self.vars.push(id);
        self.var_map.insert(id, idx);
        Some(idx)
    }
}

fn eval_poly_only(
    arena: &Arena,
    id: NodeId,
    vars: &mut PolyContextVars,
) -> Option<RatFunc> {
    match arena.get(id) {
        Node::Rat(r) => Some(RatFunc::from_rat(MAX_VARS, *r)),
        Node::Sym(_) => {
            let idx = vars.get_or_insert(id)?;
            Some(RatFunc::from_poly(MultiPoly::var(MAX_VARS, idx)))
        }
        Node::Add(xs) => {
            let mut acc = RatFunc::zero(MAX_VARS);
            for &c in xs.iter() {
                let rc = eval_poly_only(arena, c, vars)?;
                acc = acc.add(&rc)?;
            }
            Some(acc)
        }
        Node::Mul(xs) => {
            let mut acc = RatFunc::one(MAX_VARS);
            for &c in xs.iter() {
                let rc = eval_poly_only(arena, c, vars)?;
                acc = acc.mul(&rc)?;
            }
            Some(acc)
        }
        Node::Op { op: OpKind::Pow, args } => {
            if let Node::Rat(re) = *arena.get(args[1]) {
                if re.is_integer() && re.num >= 0 && re.num <= 16 {
                    let b = eval_poly_only(arena, args[0], vars)?;
                    return b.pow_i64(re.num);
                }
            }
            let idx = vars.get_or_insert(id)?;
            Some(RatFunc::from_poly(MultiPoly::var(MAX_VARS, idx)))
        }
        Node::Op { .. } => {
            let idx = vars.get_or_insert(id)?;
            Some(RatFunc::from_poly(MultiPoly::var(MAX_VARS, idx)))
        }
    }
}

// ============================================================================
// 7. Comprehensive Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arena::SymAssumptions;

    #[test]
    fn test_zint_big_arithmetic_and_gcd() {
        // Exceed i128::MAX (~1.7e38) by squaring 10^25 -> 10^50!
        let ten25 = ZInt::from_i128(10_000_000_000_000_000_000_000_000i128);
        let ten50 = ten25.mul(&ten25);
        assert!(matches!(ten50, ZInt::Big { .. }));
        let (q, r) = ten50.div_rem(&ten25);
        assert!(r.is_zero());
        assert_eq!(q, ten25);

        let a = ten50.mul(&ZInt::from_i64(-42));
        let b = ten50.mul(&ZInt::from_i64(63));
        let g = a.gcd(&b);
        assert_eq!(g, ten50.mul(&ZInt::from_i64(21)));

        let sum = a.add(&b);
        assert_eq!(sum, ten50.mul(&ZInt::from_i64(21)));
    }

    #[test]
    fn test_multivariate_gcd_and_sqf() {
        let mut arena = Arena::new();
        // Test Beta-like determinant cancellation + square-free denominator
        let src = "((p1a*p2ab*p2b - p1ab*p2a*p2b + p1b*p2a*p2ab) * (p1a*p1b - p1a*p1ab - p1b*p1ab)^3) / (2 * (p1a*p1b - p1a*p1ab - p1b*p1ab)^5)";
        let raw = arena.parse_raw(src).unwrap();
        let expanded_num_den = {
            // Force fully expanded polynomial quotient!
            let mut ctx = PolyContext::new();
            assert!(ctx.scan_scope(&mut arena, raw));
            let mut memo = FxHashMap::default();
            let rf = eval_dag_to_ratfunc(&arena, raw, &ctx, &mut memo).unwrap();
            ratfunc_to_sqf_node(&mut arena, &rf, &ctx.vars).unwrap()
        };
        let plain = arena.to_plain(expanded_num_den);
        println!("Beta sqf simplified: {}", plain);
        assert!(plain.len() < 100);

        // Test B2-like Laurent split on Ricci form
        let b2_src = "(-drho^2*s1^2*s2^2 + (ds2*s1 - ds1*s2)^2*(rho^2 - 1)) / (s1^2 * s2^2 * (rho^4 - 2*rho^2 + 1))";
        let b2_raw = arena.parse(b2_src).unwrap();
        let b2_sqf = poly_simplify_ast(&mut arena, b2_raw);
        let b2_splits = poly_laurent_candidates(&mut arena, b2_sqf);
        assert!(!b2_splits.is_empty());
        let split_plain = arena.to_plain(b2_splits[0]);
        println!("B2 Laurent split: {}", split_plain);
        assert!(split_plain.len() <= 75);

        // Test radical awareness (Inverse-Gaussian style)
        let pos = SymAssumptions {
            positive: true,
            real: true,
            nonzero: true,
            ..Default::default()
        };
        arena.set_sym_assumptions("u1", pos);
        arena.set_sym_assumptions("u2", pos);
        let ig_src = "(u1 + 2*sqrt(u1*u2) + u2) / (sqrt(u1) + sqrt(u2))";
        let ig_raw = arena.parse(ig_src).unwrap();
        let ig_sim = poly_simplify_ast(&mut arena, ig_raw);
        let ig_plain = arena.to_plain(ig_sim);
        println!("IG radical simplified: {}", ig_plain);
        assert_eq!(ig_plain, "sqrt(u1) + sqrt(u2)");
    }
}
