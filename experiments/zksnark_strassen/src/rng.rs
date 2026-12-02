//! Deterministic SplitMix64 PRNG and exact modular arithmetic over F_p (p = 2^61 - 1).

/// Mersenne prime p = 2^61 - 1 = 2305843009213693951.
pub const MOD_P: u64 = (1u64 << 61) - 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Fp(pub u64);

impl Fp {
    pub const ZERO: Fp = Fp(0);
    pub const ONE: Fp = Fp(1);

    #[inline]
    pub fn from_i64(v: i64) -> Self {
        if v >= 0 {
            Fp((v as u64) % MOD_P)
        } else {
            let mag = (v.unsigned_abs()) % MOD_P;
            if mag == 0 {
                Fp(0)
            } else {
                Fp(MOD_P - mag)
            }
        }
    }

    #[inline]
    pub fn is_zero(self) -> bool {
        self.0 == 0
    }

    #[inline]
    pub fn add(self, rhs: Fp) -> Fp {
        let s = self.0 + rhs.0;
        let s = (s & MOD_P) + (s >> 61);
        Fp(if s >= MOD_P { s - MOD_P } else { s })
    }

    #[inline]
    pub fn sub(self, rhs: Fp) -> Fp {
        if self.0 >= rhs.0 {
            Fp(self.0 - rhs.0)
        } else {
            Fp(MOD_P - (rhs.0 - self.0))
        }
    }

    #[inline]
    pub fn neg(self) -> Fp {
        if self.0 == 0 {
            Fp(0)
        } else {
            Fp(MOD_P - self.0)
        }
    }

    #[inline]
    pub fn mul(self, rhs: Fp) -> Fp {
        let prod = (self.0 as u128) * (rhs.0 as u128);
        let lo = (prod as u64) & MOD_P;
        let hi = (prod >> 61) as u64;
        // Since self.0, rhs.0 < 2^61 - 1, prod < 2^122, so hi < 2^61.
        let s = lo + hi;
        let s = (s & MOD_P) + (s >> 61);
        Fp(if s >= MOD_P { s - MOD_P } else { s })
    }

    pub fn pow(mut self, mut exp: u64) -> Fp {
        let mut acc = Fp::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul(self);
            }
            self = self.mul(self);
            exp >>= 1;
        }
        acc
    }

    #[inline]
    pub fn inv(self) -> Fp {
        debug_assert!(self.0 != 0, "division by zero in Fp");
        // Fermat's Little Theorem: a^(p - 2) mod p
        self.pow(MOD_P - 2)
    }

    /// Format small signed field elements human-readably (e.g. -1 instead of p-1).
    pub fn to_signed_i64(self) -> Option<i64> {
        if self.0 <= 1_000_000_000 {
            Some(self.0 as i64)
        } else if MOD_P - self.0 <= 1_000_000_000 {
            Some(-((MOD_P - self.0) as i64))
        } else {
            None
        }
    }
}

/// Fast deterministic SplitMix64 PRNG.
#[derive(Clone, Debug)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }

    #[inline]
    pub fn gen_usize(&mut self, bound: usize) -> usize {
        debug_assert!(bound > 0);
        (self.next_u64() % (bound as u64)) as usize
    }

    #[inline]
    pub fn gen_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }

    #[inline]
    pub fn gen_bool(&mut self, prob: f64) -> bool {
        self.gen_f64() < prob
    }

    #[inline]
    pub fn gen_fp_nonzero(&mut self) -> Fp {
        loop {
            let v = (self.next_u64() & MOD_P) % MOD_P;
            if v != 0 {
                return Fp(v);
            }
        }
    }
}
