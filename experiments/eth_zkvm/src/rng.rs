//! Deterministic SplitMix64 PRNG and exact prime-field arithmetic for Ethereum L1 zkEVM primes:
//! - Plonky3 / leanVM KoalaBear: p = 2^31 - 2^24 + 1 = 2130706433
//! - RISC Zero / SP1 BabyBear:   p = 2^31 - 2^27 + 1 = 2013265921

pub const KOALABEAR_P: u64 = (1u64 << 31) - (1u64 << 24) + 1; // 2130706433
pub const BABYBEAR_P: u64 = (1u64 << 31) - (1u64 << 27) + 1;  // 2013265921

#[inline]
pub fn fp_from_i64(v: i64, p: u64) -> u64 {
    if v >= 0 {
        (v as u64) % p
    } else {
        let m = v.unsigned_abs() % p;
        if m == 0 { 0 } else { p - m }
    }
}

#[inline]
pub fn fp_add(a: u64, b: u64, p: u64) -> u64 {
    let s = a + b;
    if s >= p { s - p } else { s }
}

#[inline]
pub fn fp_sub(a: u64, b: u64, p: u64) -> u64 {
    if a >= b { a - b } else { p - (b - a) }
}

#[inline]
pub fn fp_neg(a: u64, p: u64) -> u64 {
    if a == 0 { 0 } else { p - a }
}

#[inline]
pub fn fp_mul(a: u64, b: u64, p: u64) -> u64 {
    ((a as u128 * b as u128) % (p as u128)) as u64
}

pub fn fp_pow(mut base: u64, mut exp: u64, p: u64) -> u64 {
    let mut acc = 1u64 % p;
    base %= p;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = fp_mul(acc, base, p);
        }
        base = fp_mul(base, base, p);
        exp >>= 1;
    }
    acc
}

#[inline]
pub fn fp_inv(a: u64, p: u64) -> u64 {
    debug_assert!(a % p != 0, "division by zero in F_p");
    fp_pow(a, p - 2, p)
}

/// Format field elements nicely as small signed integers or small rationals c/d (|c|<=64, d in {1,2,3,4,6,8,12,24}).
pub fn fp_to_pretty(a: u64, p: u64) -> String {
    if a == 0 {
        return "0".to_string();
    }
    if a <= 200_000 {
        return format!("{}", a);
    }
    if p - a <= 200_000 {
        return format!("-{}", p - a);
    }
    for &den in &[2u64, 3, 4, 6, 8, 9, 12, 16, 18, 24, 36, 48, 72] {
        let num_pos = fp_mul(a, den, p);
        if num_pos <= 64 {
            return format!("{}/{}", num_pos, den);
        }
        if p - num_pos <= 64 {
            return format!("-{}/{}", p - num_pos, den);
        }
    }
    format!("{}", a)
}

pub fn fp_to_small_i64(a: u64, p: u64, limit: u64) -> Option<i64> {
    if a <= limit {
        Some(a as i64)
    } else if p - a <= limit {
        Some(-((p - a) as i64))
    } else {
        None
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
    pub fn gen_fp_nonzero(&mut self, p: u64) -> u64 {
        loop {
            let v = self.next_u64() % p;
            if v != 0 {
                return v;
            }
        }
    }
}
