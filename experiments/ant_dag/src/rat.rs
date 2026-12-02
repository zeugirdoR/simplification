//! Exact arbitrary-precision non-negative & signed rational arithmetic (`BigRat`)
//! with a fast inline `i128` representation (`|num|, den <= 10^18`, overflow-free cross-products in `i128`)
//! and automatic fallback to arbitrary-precision base-2^32 limb arithmetic (`BigUint`) when denominators
//! grow beyond `10^18` in deep DAGs or nested convex combinations.

use std::cmp::Ordering;
use std::fmt;

const INLINE_LIMIT: i128 = 1_000_000_000_000_000_000; // 10^18; (10^18)^2 = 10^36 < i128::MAX (~1.7e38)
const LIMB_BASE: u64 = 1u64 << 32;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct BigUint {
    /// Little-endian base-2^32 limbs, normalized (no trailing zero limbs; zero is empty `vec![]`).
    limbs: Vec<u32>,
}

impl BigUint {
    pub fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    pub fn from_u128(mut v: u128) -> Self {
        let mut limbs = Vec::new();
        while v > 0 {
            limbs.push((v & 0xFFFF_FFFF) as u32);
            v >>= 32;
        }
        Self { limbs }
    }

    pub fn to_u128(&self) -> Option<u128> {
        if self.limbs.len() > 4 {
            return None;
        }
        let mut acc = 0u128;
        for (i, &w) in self.limbs.iter().enumerate() {
            acc |= (w as u128) << (32 * i);
        }
        Some(acc)
    }

    fn normalize(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }

    pub fn bit_len(&self) -> u32 {
        let Some(&top) = self.limbs.last() else {
            return 0;
        };
        ((self.limbs.len() as u32 - 1) * 32) + (32 - top.leading_zeros())
    }

    pub fn to_f64(&self) -> f64 {
        let n = self.limbs.len();
        if n == 0 {
            return 0.0;
        }
        // Take top 3 limbs for full 53-bit IEEE-754 mantissa precision without overflow unless > 2^1024
        let start = n.saturating_sub(3);
        let mut val = 0.0f64;
        for &w in self.limbs[start..].iter().rev() {
            val = val * (LIMB_BASE as f64) + (w as f64);
        }
        if start > 0 {
            val * 2f64.powi((start as i32) * 32)
        } else {
            val
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        let max_len = self.limbs.len().max(other.limbs.len());
        let mut out = Vec::with_capacity(max_len + 1);
        let mut carry = 0u64;
        for i in 0..max_len {
            let a = self.limbs.get(i).copied().unwrap_or(0) as u64;
            let b = other.limbs.get(i).copied().unwrap_or(0) as u64;
            let s = a + b + carry;
            out.push((s & 0xFFFF_FFFF) as u32);
            carry = s >> 32;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        let mut res = Self { limbs: out };
        res.normalize();
        res
    }

    /// Assumes `self >= other`.
    pub fn sub(&self, other: &Self) -> Self {
        debug_assert!(self >= other);
        let mut out = Vec::with_capacity(self.limbs.len());
        let mut borrow = 0i64;
        for i in 0..self.limbs.len() {
            let a = self.limbs[i] as i64;
            let b = other.limbs.get(i).copied().unwrap_or(0) as i64;
            let mut d = a - b - borrow;
            if d < 0 {
                d += LIMB_BASE as i64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(d as u32);
        }
        let mut res = Self { limbs: out };
        res.normalize();
        res
    }

    pub fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let mut out = vec![0u32; self.limbs.len() + other.limbs.len()];
        for (i, &a) in self.limbs.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &b) in other.limbs.iter().enumerate() {
                let cur = out[i + j] as u64 + (a as u64) * (b as u64) + carry;
                out[i + j] = (cur & 0xFFFF_FFFF) as u32;
                carry = cur >> 32;
            }
            out[i + other.limbs.len()] = carry as u32;
        }
        let mut res = Self { limbs: out };
        res.normalize();
        res
    }

    fn shl1(&mut self) {
        let mut carry = 0u32;
        for w in &mut self.limbs {
            let next_carry = *w >> 31;
            *w = (*w << 1) | carry;
            carry = next_carry;
        }
        if carry != 0 {
            self.limbs.push(carry);
        }
    }

    fn shr_bits(&mut self, k: u32) {
        if self.is_zero() || k == 0 {
            return;
        }
        let word_shift = (k / 32) as usize;
        let bit_shift = k % 32;
        if word_shift >= self.limbs.len() {
            self.limbs.clear();
            return;
        }
        if word_shift > 0 {
            self.limbs.drain(0..word_shift);
        }
        if bit_shift > 0 {
            let mut carry = 0u32;
            for w in self.limbs.iter_mut().rev() {
                let next_carry = *w << (32 - bit_shift);
                *w = (*w >> bit_shift) | carry;
                carry = next_carry;
            }
        }
        self.normalize();
    }

    fn shl_bits(&mut self, k: u32) {
        if self.is_zero() || k == 0 {
            return;
        }
        let word_shift = (k / 32) as usize;
        let bit_shift = k % 32;
        if bit_shift > 0 {
            let mut carry = 0u32;
            for w in &mut self.limbs {
                let next_carry = *w >> (32 - bit_shift);
                *w = (*w << bit_shift) | carry;
                carry = next_carry;
            }
            if carry != 0 {
                self.limbs.push(carry);
            }
        }
        if word_shift > 0 {
            let mut nlimbs = vec![0u32; word_shift];
            nlimbs.append(&mut self.limbs);
            self.limbs = nlimbs;
        }
    }

    fn trailing_zeros(&self) -> u32 {
        if self.is_zero() {
            return 0;
        }
        for (i, &w) in self.limbs.iter().enumerate() {
            if w != 0 {
                return (i as u32) * 32 + w.trailing_zeros();
            }
        }
        0
    }

    /// Binary Stein GCD — fast and requires no multi-precision division inside inner loop!
    pub fn gcd(a: &Self, b: &Self) -> Self {
        if a.is_zero() {
            return b.clone();
        }
        if b.is_zero() {
            return a.clone();
        }
        if let (Some(ua), Some(ub)) = (a.to_u128(), b.to_u128()) {
            return Self::from_u128(gcd_u128(ua, ub));
        }
        let mut u = a.clone();
        let mut v = b.clone();
        let shift = u.trailing_zeros().min(v.trailing_zeros());
        u.shr_bits(u.trailing_zeros());
        v.shr_bits(v.trailing_zeros());
        loop {
            if u == v {
                u.shl_bits(shift);
                return u;
            }
            if u > v {
                std::mem::swap(&mut u, &mut v);
            }
            v = v.sub(&u);
            if v.is_zero() {
                u.shl_bits(shift);
                return u;
            }
            v.shr_bits(v.trailing_zeros());
        }
    }

    /// Exact quotient and remainder `(q, r)` of `self / rhs` (`rhs != 0`) via bitwise long division.
    pub fn div_rem(&self, rhs: &Self) -> (Self, Self) {
        assert!(!rhs.is_zero(), "BigUint division by zero");
        if self < rhs {
            return (Self::zero(), self.clone());
        }
        if let (Some(ua), Some(ub)) = (self.to_u128(), rhs.to_u128()) {
            return (Self::from_u128(ua / ub), Self::from_u128(ua % ub));
        }
        let bits = self.bit_len();
        let mut q = Self::zero();
        let mut r = Self::zero();
        for bit_idx in (0..bits).rev() {
            r.shl1();
            let word = (bit_idx / 32) as usize;
            let bit = bit_idx % 32;
            if (self.limbs[word] >> bit) & 1 == 1 {
                if r.limbs.is_empty() {
                    r.limbs.push(1);
                } else {
                    r.limbs[0] |= 1;
                }
            }
            if &r >= rhs {
                r = r.sub(rhs);
                let q_word = (bit_idx / 32) as usize;
                if q.limbs.len() <= q_word {
                    q.limbs.resize(q_word + 1, 0);
                }
                q.limbs[q_word] |= 1u32 << bit;
            }
        }
        q.normalize();
        r.normalize();
        (q, r)
    }

    fn div_rem_u32(&self, d: u32) -> (Self, u32) {
        let mut rem = 0u64;
        let mut out = vec![0u32; self.limbs.len()];
        for i in (0..self.limbs.len()).rev() {
            let cur = (rem << 32) | (self.limbs[i] as u64);
            out[i] = (cur / (d as u64)) as u32;
            rem = cur % (d as u64);
        }
        let mut q = Self { limbs: out };
        q.normalize();
        (q, rem as u32)
    }

    pub fn to_dec_string(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        if let Some(u) = self.to_u128() {
            return u.to_string();
        }
        let mut cur = self.clone();
        let mut chunks: Vec<u32> = Vec::new();
        while !cur.is_zero() {
            let (q, r) = cur.div_rem_u32(1_000_000_000);
            chunks.push(r);
            cur = q;
        }
        let mut s = String::new();
        if let Some(&top) = chunks.last() {
            s.push_str(&top.to_string());
            for &ch in chunks[..chunks.len() - 1].iter().rev() {
                s.push_str(&format!("{:09}", ch));
            }
        }
        s
    }
}

impl Ord for BigUint {
    fn cmp(&self, other: &Self) -> Ordering {
        match self.limbs.len().cmp(&other.limbs.len()) {
            Ordering::Equal => {
                for (a, b) in self.limbs.iter().rev().zip(other.limbs.iter().rev()) {
                    match a.cmp(b) {
                        Ordering::Equal => continue,
                        non_eq => return non_eq,
                    }
                }
                Ordering::Equal
            }
            non_eq => non_eq,
        }
    }
}

impl PartialOrd for BigUint {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[inline]
pub fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    if a == 0 { 1 } else { a }
}

/// Exact canonical rational number (`den > 0`, `gcd(|num|, den) == 1`, zero is `0 / 1`).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Rat {
    Small(i128, i128),
    Big {
        neg: bool,
        num: BigUint,
        den: BigUint,
    },
}

impl Rat {
    pub const ZERO: Rat = Rat::Small(0, 1);
    pub const ONE: Rat = Rat::Small(1, 1);
    pub const HALF: Rat = Rat::Small(1, 2);

    #[inline]
    pub fn new(num: i128, den: i128) -> Self {
        assert!(den != 0, "Rat denominator cannot be zero");
        if num == 0 {
            return Rat::ZERO;
        }
        let neg = (num < 0) ^ (den < 0);
        let un = num.unsigned_abs();
        let ud = den.unsigned_abs();
        let g = gcd_u128(un, ud);
        let rn = un / g;
        let rd = ud / g;
        if rn <= INLINE_LIMIT as u128 && rd <= INLINE_LIMIT as u128 {
            let s_num = if neg { -(rn as i128) } else { rn as i128 };
            Rat::Small(s_num, rd as i128)
        } else {
            Rat::Big {
                neg,
                num: BigUint::from_u128(rn),
                den: BigUint::from_u128(rd),
            }
        }
    }

    pub fn from_big(neg: bool, num: BigUint, den: BigUint) -> Self {
        assert!(!den.is_zero(), "Rat::from_big zero denominator");
        if num.is_zero() {
            return Rat::ZERO;
        }
        let g = BigUint::gcd(&num, &den);
        let (rn, _) = num.div_rem(&g);
        let (rd, _) = den.div_rem(&g);
        if let (Some(un), Some(ud)) = (rn.to_u128(), rd.to_u128()) {
            if un <= INLINE_LIMIT as u128 && ud <= INLINE_LIMIT as u128 {
                let s_num = if neg { -(un as i128) } else { un as i128 };
                return Rat::Small(s_num, ud as i128);
            }
        }
        Rat::Big {
            neg,
            num: rn,
            den: rd,
        }
    }

    #[inline]
    pub fn from_i64(n: i64) -> Self {
        Rat::Small(n as i128, 1)
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        matches!(self, Rat::Small(0, _))
    }

    #[inline]
    pub fn is_negative(&self) -> bool {
        match self {
            Rat::Small(n, _) => *n < 0,
            Rat::Big { neg, .. } => *neg,
        }
    }

    fn to_parts(&self) -> (bool, BigUint, BigUint) {
        match self {
            Rat::Small(n, d) => (*n < 0, BigUint::from_u128(n.unsigned_abs()), BigUint::from_u128(*d as u128)),
            Rat::Big { neg, num, den } => (*neg, num.clone(), den.clone()),
        }
    }

    #[inline]
    pub fn add(&self, rhs: &Self) -> Self {
        if let (Rat::Small(an, ad), Rat::Small(bn, bd)) = (self, rhs) {
            // Since |an|, ad, |bn|, bd <= 10^18, an * bd + bn * ad <= 2 * 10^36 < i128::MAX (~1.7e38)!
            let num = (*an) * (*bd) + (*bn) * (*ad);
            let den = (*ad) * (*bd);
            return Rat::new(num, den);
        }
        let (aneg, anum, aden) = self.to_parts();
        let (bneg, bnum, bden) = rhs.to_parts();
        let t1 = anum.mul(&bden);
        let t2 = bnum.mul(&aden);
        let den = aden.mul(&bden);
        if aneg == bneg {
            Rat::from_big(aneg, t1.add(&t2), den)
        } else if t1 >= t2 {
            Rat::from_big(aneg, t1.sub(&t2), den)
        } else {
            Rat::from_big(bneg, t2.sub(&t1), den)
        }
    }

    #[inline]
    pub fn sub(&self, rhs: &Self) -> Self {
        self.add(&rhs.neg())
    }

    #[inline]
    pub fn neg(&self) -> Self {
        match self {
            Rat::Small(0, _) => Rat::ZERO,
            Rat::Small(n, d) => Rat::Small(-*n, *d),
            Rat::Big { neg, num, den } => Rat::Big {
                neg: !*neg,
                num: num.clone(),
                den: den.clone(),
            },
        }
    }

    #[inline]
    pub fn mul(&self, rhs: &Self) -> Self {
        if let (Rat::Small(an, ad), Rat::Small(bn, bd)) = (self, rhs) {
            if *an == 0 || *bn == 0 {
                return Rat::ZERO;
            }
            let neg = (*an < 0) ^ (*bn < 0);
            let ua = an.unsigned_abs();
            let ub = bn.unsigned_abs();
            let ud1 = *ad as u128;
            let ud2 = *bd as u128;
            // Cross-cancel GCDs BEFORE multiplying so we stay in `Small` as long as possible!
            let g1 = gcd_u128(ua, ud2);
            let g2 = gcd_u128(ub, ud1);
            let num = (ua / g1) * (ub / g2);
            let den = (ud1 / g2) * (ud2 / g1);
            if num <= INLINE_LIMIT as u128 && den <= INLINE_LIMIT as u128 {
                let s_num = if neg { -(num as i128) } else { num as i128 };
                return Rat::Small(s_num, den as i128);
            }
            return Rat::Big {
                neg,
                num: BigUint::from_u128(num),
                den: BigUint::from_u128(den),
            };
        }
        let (aneg, anum, aden) = self.to_parts();
        let (bneg, bnum, bden) = rhs.to_parts();
        if anum.is_zero() || bnum.is_zero() {
            return Rat::ZERO;
        }
        Rat::from_big(aneg ^ bneg, anum.mul(&bnum), aden.mul(&bden))
    }

    #[inline]
    pub fn div(&self, rhs: &Self) -> Self {
        assert!(!rhs.is_zero(), "Rat division by zero");
        let recip = match rhs {
            Rat::Small(n, d) => {
                if *n < 0 {
                    Rat::Small(-*d, -*n)
                } else {
                    Rat::Small(*d, *n)
                }
            }
            Rat::Big { neg, num, den } => Rat::Big {
                neg: *neg,
                num: den.clone(),
                den: num.clone(),
            },
        };
        self.mul(&recip)
    }

    pub fn to_f64(&self) -> f64 {
        match self {
            Rat::Small(n, d) => (*n as f64) / (*d as f64),
            Rat::Big { neg, num, den } => {
                // Align bit lengths if huge so neither overflows f64!
                let nb = num.bit_len();
                let db = den.bit_len();
                let max_b = nb.max(db);
                let val = if max_b > 900 {
                    let shift = max_b - 900;
                    let mut sn = num.clone();
                    let mut sd = den.clone();
                    sn.shr_bits(shift);
                    sd.shr_bits(shift);
                    sn.to_f64() / sd.to_f64()
                } else {
                    num.to_f64() / den.to_f64()
                };
                if *neg { -val } else { val }
            }
        }
    }

    /// Rissanen MDL universal description length (in bits) of a reduced rational `p/q`:
    /// `\log_2(|p| + 1) + \log_2(q)`.
    pub fn mdl_bits(&self) -> f64 {
        match self {
            Rat::Small(n, d) => {
                ((n.unsigned_abs() as f64) + 1.0).log2() + (*d as f64).log2()
            }
            Rat::Big { num, den, .. } => (num.bit_len() as f64) + (den.bit_len() as f64),
        }
    }

    pub fn den_bit_len(&self) -> u32 {
        match self {
            Rat::Small(_, d) => 128 - (*d as u128).leading_zeros(),
            Rat::Big { den, .. } => den.bit_len(),
        }
    }

    pub fn num_den_strings(&self) -> (String, String) {
        match self {
            Rat::Small(n, d) => (n.to_string(), d.to_string()),
            Rat::Big { neg, num, den } => {
                let ns = if *neg {
                    format!("-{}", num.to_dec_string())
                } else {
                    num.to_dec_string()
                };
                (ns, den.to_dec_string())
            }
        }
    }
}

impl Ord for Rat {
    fn cmp(&self, other: &Self) -> Ordering {
        if self == other {
            return Ordering::Equal;
        }
        match (self.is_negative(), other.is_negative()) {
            (true, false) => return Ordering::Less,
            (false, true) => return Ordering::Greater,
            _ => {}
        }
        if let (Rat::Small(an, ad), Rat::Small(bn, bd)) = (self, other) {
            return ((*an) * (*bd)).cmp(&((*bn) * (*ad)));
        }
        let (aneg, anum, aden) = self.to_parts();
        let (_, bnum, bden) = other.to_parts();
        let lhs = anum.mul(&bden);
        let rhs = bnum.mul(&aden);
        if aneg {
            rhs.cmp(&lhs)
        } else {
            lhs.cmp(&rhs)
        }
    }
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (ns, ds) = self.num_den_strings();
        if ds == "1" {
            write!(f, "{}", ns)
        } else {
            write!(f, "{}/{}", ns, ds)
        }
    }
}
