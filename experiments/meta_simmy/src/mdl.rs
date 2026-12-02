//! Core Rissanen Universal MDL & Coupled Parallel Tempering primitives for Meta-Simmy.

#[derive(Clone, Debug)]
pub struct Rng {
    state: u64,
}

impl Rng {
    pub fn new(seed: u64) -> Self {
        Self {
            state: if seed == 0 { 0x9E3779B97F4A7C15 } else { seed },
        }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.state = x;
        x.wrapping_mul(0x2545F4914F6CDD1D)
    }

    #[inline]
    pub fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }

    #[inline]
    pub fn gen_range(&mut self, upper: usize) -> usize {
        if upper <= 1 {
            0
        } else {
            (self.next_u64() as usize) % upper
        }
    }
}

/// Rissanen's Universal Prior for positive integers L^*(n) = log2(c_0) + log2(n) + log2(log2(n)) + ...
pub fn rissanen_int_bits(n: u64) -> f64 {
    if n == 0 {
        return 1.0;
    }
    let mut total = 1.518_569; // log2(2.865064)
    let mut x = (n as f64) + 1.0;
    while x > 1.0 {
        let lx = x.log2();
        if lx <= 0.0 {
            break;
        }
        total += lx;
        x = lx;
    }
    total
}

/// Rissanen universal bit cost for a signed rational p/q (in lowest terms).
pub fn rissanen_rational_bits(num: i64, den: i64) -> f64 {
    if num == 0 {
        return 1.0;
    }
    let sign_bit = 1.0;
    let un = num.unsigned_abs();
    let ud = den.unsigned_abs();
    if ud == 1 {
        if un == 1 {
            sign_bit + 1.0
        } else {
            sign_bit + rissanen_int_bits(un)
        }
    } else {
        sign_bit + rissanen_int_bits(un) + rissanen_int_bits(ud)
    }
}

/// Universal token-stream MDL bits for an expression string or AST of `num_tokens` tokens
/// over an alphabet of `alphabet_size` symbols plus rational literal overheads.
pub fn ast_universal_bits(num_tokens: usize, alphabet_size: usize, coeff_bits: f64) -> f64 {
    let alpha = (alphabet_size.max(2) as f64).log2();
    rissanen_int_bits(num_tokens as u64) + (num_tokens as f64) * alpha + coeff_bits
}

pub fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    if a == 0 { 1 } else { a }
}

/// Modular arithmetic mod P (64-bit prime < 2^31).
#[inline]
pub fn mod_add(a: u64, b: u64, p: u64) -> u64 {
    let s = a + b;
    if s >= p { s - p } else { s }
}

#[inline]
pub fn mod_sub(a: u64, b: u64, p: u64) -> u64 {
    if a >= b { a - b } else { a + p - b }
}

#[inline]
pub fn mod_mul(a: u64, b: u64, p: u64) -> u64 {
    ((a as u128 * b as u128) % (p as u128)) as u64
}

pub fn mod_pow(mut base: u64, mut exp: u64, p: u64) -> u64 {
    let mut res = 1u64;
    base %= p;
    while exp > 0 {
        if exp & 1 == 1 {
            res = mod_mul(res, base, p);
        }
        base = mod_mul(base, base, p);
        exp >>= 1;
    }
    res
}

#[inline]
pub fn mod_inv(a: u64, p: u64) -> u64 {
    debug_assert!(a % p != 0, "Zero inverse mod p");
    mod_pow(a, p - 2, p)
}

/// Continued-fraction / extended-Euclidean rational reconstruction mod p:
/// Finds (num, den) with |num| <= bound, 1 <= den <= bound such that num * den^-1 === val (mod p).
pub fn rational_reconstruct(val: u64, p: u64, bound: i64) -> Option<(i64, i64)> {
    if val == 0 {
        return Some((0, 1));
    }
    let mut r0: i128 = p as i128;
    let mut r1: i128 = (val % p) as i128;
    let mut t0: i128 = 0;
    let mut t1: i128 = 1;

    let b128 = bound as i128;
    while r1 > b128 {
        let q = r0 / r1;
        let r2 = r0 - q * r1;
        let t2 = t0 - q * t1;
        r0 = r1;
        r1 = r2;
        t0 = t1;
        t1 = t2;
    }
    if t1 == 0 || t1.abs() > b128 || r1.abs() > b128 {
        return None;
    }
    let (mut num, mut den) = if t1 < 0 {
        (-r1 as i64, -t1 as i64)
    } else {
        (r1 as i64, t1 as i64)
    };
    let g = gcd_i64(num, den);
    num /= g;
    den /= g;
    // Double check congruence
    let lhs = if num >= 0 {
        (num as u64) % p
    } else {
        (p - ((-num as u64) % p)) % p
    };
    let rhs = mod_mul(val % p, (den as u64) % p, p);
    if lhs == rhs {
        Some((num, den))
    } else {
        None
    }
}

/// Acceptance kernel for Coupled Parallel Tempering:
/// - Gibbs (nu -> 0): exp(-beta * (e_cand - e_curr))
/// - DropletStatic (TOI arXiv:2603.13613 with fixed floor anchor E_0; exact detailed balance!):
///   w(E) = [1 - beta * nu * (E - E_0)]_+^(1/nu)
/// - DropletAdaptive (dynamic best_energy anchor; adaptive horizon ratchet):
///   w(E) = [1 - beta * nu * (E - E_best)]_+^(1/nu)
#[derive(Clone, Copy, Debug)]
pub enum AcceptanceLaw {
    Gibbs,
    DropletStatic { nu: f64, floor_anchor: f64 },
    DropletAdaptive { nu: f64 },
}

impl AcceptanceLaw {
    pub fn name(&self) -> String {
        match *self {
            AcceptanceLaw::Gibbs => "Gibbs(nu->0)".to_string(),
            AcceptanceLaw::DropletStatic { nu, .. } => format!("DropletStatic(nu={nu:.2})"),
            AcceptanceLaw::DropletAdaptive { nu } => format!("DropletRatchet(nu={nu:.2})"),
        }
    }

    #[inline]
    pub fn effective_anchor(&self, best_energy: f64) -> f64 {
        match *self {
            AcceptanceLaw::Gibbs => best_energy,
            AcceptanceLaw::DropletStatic { floor_anchor, .. } => floor_anchor,
            AcceptanceLaw::DropletAdaptive { .. } => best_energy,
        }
    }

    #[inline]
    pub fn log_weight(&self, energy: f64, best_energy: f64, temp: f64) -> f64 {
        let anchor = self.effective_anchor(best_energy);
        let beta = 1.0 / temp.max(1e-9);
        match *self {
            AcceptanceLaw::Gibbs => -beta * (energy - anchor),
            AcceptanceLaw::DropletStatic { nu, .. } | AcceptanceLaw::DropletAdaptive { nu } => {
                let exc = (energy - anchor).max(0.0);
                let inside = 1.0 - beta * nu * exc;
                if inside <= 0.0 {
                    f64::NEG_INFINITY
                } else {
                    inside.ln() / nu
                }
            }
        }
    }

    #[inline]
    pub fn accept(&self, e_curr: f64, e_cand: f64, best_energy: f64, temp: f64, rng: &mut Rng) -> bool {
        if e_cand <= e_curr {
            return true;
        }
        match *self {
            AcceptanceLaw::Gibbs => {
                let delta = e_cand - e_curr;
                rng.next_f64() < (-delta / temp).exp()
            }
            AcceptanceLaw::DropletStatic { .. } | AcceptanceLaw::DropletAdaptive { .. } => {
                let lw_cand = self.log_weight(e_cand, best_energy, temp);
                if lw_cand.is_infinite() && lw_cand.is_sign_negative() {
                    return false;
                }
                let lw_curr = self.log_weight(e_curr, best_energy, temp);
                if lw_curr.is_infinite() && lw_curr.is_sign_negative() {
                    return true;
                }
                let log_ratio = lw_cand - lw_curr;
                log_ratio >= 0.0 || rng.next_f64().ln() < log_ratio
            }
        }
    }
}

