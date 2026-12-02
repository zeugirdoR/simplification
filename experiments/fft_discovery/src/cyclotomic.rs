//! Exact arithmetic in the cyclotomic ring `Z[w_N] = Z[x] / (Phi_N(x))`
//! where `Phi_N(x)` is the `N`-th cyclotomic polynomial computed from `x^N - 1`
//! by exact monic polynomial division, with zero floating-point operations.

pub const MAX_PHI_DEG: usize = 8;

/// Element of `Z[w_N]` stored in canonical basis `[1, w_N, ..., w_N^(deg-1)]`
/// where `deg = euler_totient(N) <= MAX_PHI_DEG`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CycElem {
    pub coeffs: [i64; MAX_PHI_DEG],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScalarKind {
    Zero,
    /// `+1` or `-1` (cost `0.0`).
    TrivialSign(i8),
    /// Pure integer `k` with `|k| >= 2` (represents repeated addition, never a single mul gate).
    PureInt(i64),
    /// `+i` or `-i`, i.e., `+- w_N^(N/4)` when `4 | N` (cost `0.2` real/imag swap+negate).
    ImagFlip {
        /// `+1` means `(-i) = w_N^(N/4)`, `-1` means `(+i) = -w_N^(N/4)`.
        neg_i_sign: i8,
    },
    /// Pure root of unity `+- w_N^r` (`0 <= r < N`) that is neither `+-1` nor `+-i` (cost `5.0`).
    UnitTwiddle {
        sign: i8,
        exp: usize,
    },
    /// General non-integer cyclotomic element `g * prim` (`g >= 1` integer content, `prim` primitive).
    CompositeCyclotomic {
        content: i64,
        prim_nnz: usize,
    },
}

/// Cyclotomic ring descriptor `Z[w_N] = Z[w] / (Phi_N(w))`.
#[derive(Clone, Debug)]
pub struct CycRing {
    pub n: usize,
    pub deg: usize,
    /// Monic `Phi_N(x) = sum_{d=0}^deg phi[d] * x^d` with `phi[deg] == 1`.
    pub phi: Vec<i64>,
    /// Precomputed powers `w_N^r` for `r = 0 .. N-1`.
    pub powers: Vec<CycElem>,
    /// Whether `4 | N` (so `w_N^(N/4) = -i` is in the ring).
    pub has_imag_unit: bool,
    /// Canonical `(-i) = w_N^(N/4)` if `4 | N`.
    pub neg_i: Option<CycElem>,
}

impl CycElem {
    pub const ZERO: CycElem = CycElem {
        coeffs: [0; MAX_PHI_DEG],
    };

    #[inline]
    pub fn from_int(v: i64) -> Self {
        let mut c = [0i64; MAX_PHI_DEG];
        c[0] = v;
        Self { coeffs: c }
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.coeffs.iter().all(|&x| x == 0)
    }

    #[inline]
    pub fn add(self, rhs: Self) -> Self {
        let mut c = [0i64; MAX_PHI_DEG];
        for i in 0..MAX_PHI_DEG {
            c[i] = self.coeffs[i] + rhs.coeffs[i];
        }
        Self { coeffs: c }
    }

    #[inline]
    pub fn sub(self, rhs: Self) -> Self {
        let mut c = [0i64; MAX_PHI_DEG];
        for i in 0..MAX_PHI_DEG {
            c[i] = self.coeffs[i] - rhs.coeffs[i];
        }
        Self { coeffs: c }
    }

    #[inline]
    pub fn neg(self) -> Self {
        let mut c = [0i64; MAX_PHI_DEG];
        for i in 0..MAX_PHI_DEG {
            c[i] = -self.coeffs[i];
        }
        Self { coeffs: c }
    }

    #[inline]
    pub fn scale_int(self, s: i64) -> Self {
        let mut c = [0i64; MAX_PHI_DEG];
        for i in 0..MAX_PHI_DEG {
            c[i] = self.coeffs[i] * s;
        }
        Self { coeffs: c }
    }

    #[inline]
    pub fn nnz(&self) -> usize {
        self.coeffs.iter().filter(|&&x| x != 0).count()
    }

    #[inline]
    pub fn max_abs(&self) -> i64 {
        self.coeffs.iter().map(|x| x.abs()).max().unwrap_or(0)
    }

    /// Return `(sign, canonical)` with `sign in {+1, -1}` such that the first nonzero entry of
    /// `canonical` is strictly positive.
    pub fn canonical_sign(self) -> (i8, Self) {
        for &v in &self.coeffs {
            if v > 0 {
                return (1, self);
            } else if v < 0 {
                return (-1, self.neg());
            }
        }
        (1, Self::ZERO)
    }

    /// Factor integer content `g >= 1` and first-nonzero sign `s in {+1, -1}` so `self = (s * g) * prim`.
    pub fn factor_content(self) -> (i8, i64, Self) {
        if self.is_zero() {
            return (1, 0, Self::ZERO);
        }
        let mut g = 0i64;
        for &v in &self.coeffs {
            g = gcd_i64(g, v.abs());
        }
        let mut div = [0i64; MAX_PHI_DEG];
        for i in 0..MAX_PHI_DEG {
            div[i] = self.coeffs[i] / g;
        }
        let (sgn, prim) = (Self { coeffs: div }).canonical_sign();
        (sgn, g, prim)
    }
}

#[inline]
pub fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a.abs()
}

/// Exact division of monic integer polynomials `num / den` (asserting zero remainder).
fn poly_exact_div(mut num: Vec<i64>, den: &[i64]) -> Vec<i64> {
    let d_deg = den.len() - 1;
    assert_eq!(den[d_deg], 1);
    if num.len() < den.len() {
        assert!(num.iter().all(|&x| x == 0));
        return vec![0];
    }
    let q_deg = num.len() - 1 - d_deg;
    let mut quot = vec![0i64; q_deg + 1];
    for i in (0..=q_deg).rev() {
        let lead = num[i + d_deg];
        quot[i] = lead;
        if lead != 0 {
            for j in 0..=d_deg {
                num[i + j] -= lead * den[j];
            }
        }
    }
    assert!(num.iter().all(|&x| x == 0), "non-exact cyclotomic polynomial division");
    quot
}

/// Compute all cyclotomic polynomials `Phi_1 .. Phi_n` and return `Phi_n(x)`.
pub fn cyclotomic_polynomial(n: usize) -> Vec<i64> {
    assert!(n >= 1);
    let mut phis: Vec<Vec<i64>> = vec![Vec::new(); n + 1];
    for m in 1..=n {
        // Start with x^m - 1
        let mut poly = vec![0i64; m + 1];
        poly[0] = -1;
        poly[m] = 1;
        for d in 1..m {
            if m % d == 0 {
                poly = poly_exact_div(poly, &phis[d]);
            }
        }
        phis[m] = poly;
    }
    phis.pop().unwrap()
}

impl CycRing {
    pub fn new(n: usize) -> Self {
        let phi = cyclotomic_polynomial(n);
        let deg = phi.len() - 1;
        assert!(
            deg <= MAX_PHI_DEG,
            "Phi_{} has degree {} > MAX_PHI_DEG={}",
            n,
            deg,
            MAX_PHI_DEG
        );
        let has_imag_unit = n % 4 == 0;
        let mut ring = Self {
            n,
            deg,
            phi,
            powers: Vec::with_capacity(n),
            has_imag_unit,
            neg_i: None,
        };
        let mut cur = CycElem::from_int(1);
        let w1 = if deg > 1 {
            let mut c = [0i64; MAX_PHI_DEG];
            c[1] = 1;
            CycElem { coeffs: c }
        } else {
            // deg == 1: Phi_1(x) = x - 1 => w = 1; Phi_2(x) = x + 1 => w = -1
            CycElem::from_int(-ring.phi[0])
        };
        for _ in 0..n {
            ring.powers.push(cur);
            cur = ring.mul(cur, w1);
        }
        assert_eq!(cur, CycElem::from_int(1), "w_N^N must equal 1 in Z[w_N]");
        if has_imag_unit {
            ring.neg_i = Some(ring.powers[n / 4]);
        }
        ring
    }

    /// Multiply two elements in `Z[w_N] = Z[x] / (Phi_N(x))`.
    pub fn mul(&self, a: CycElem, b: CycElem) -> CycElem {
        let d = self.deg;
        let mut prod = [0i64; 2 * MAX_PHI_DEG];
        for i in 0..d {
            let ai = a.coeffs[i];
            if ai != 0 {
                for j in 0..d {
                    prod[i + j] += ai * b.coeffs[j];
                }
            }
        }
        for k in (d..(2 * d - 1)).rev() {
            let lead = prod[k];
            if lead != 0 {
                for j in 0..d {
                    prod[k - d + j] -= lead * self.phi[j];
                }
                prod[k] = 0;
            }
        }
        let mut out = [0i64; MAX_PHI_DEG];
        for i in 0..d {
            out[i] = prod[i];
        }
        CycElem { coeffs: out }
    }

    #[inline]
    pub fn pow_w(&self, exp: usize) -> CycElem {
        self.powers[exp % self.n]
    }

    /// Classify a scalar `c in Z[w_N]` according to the Rissanen Two-Part MDL cost model.
    pub fn classify(&self, c: CycElem) -> ScalarKind {
        if c.is_zero() {
            return ScalarKind::Zero;
        }
        // Pure integer check
        if c.coeffs[1..self.deg].iter().all(|&x| x == 0) {
            let v = c.coeffs[0];
            if v == 1 {
                return ScalarKind::TrivialSign(1);
            } else if v == -1 {
                return ScalarKind::TrivialSign(-1);
            } else {
                return ScalarKind::PureInt(v);
            }
        }
        // Check +-i if 4 | N
        if let Some(ni) = self.neg_i {
            if c == ni {
                return ScalarKind::ImagFlip { neg_i_sign: 1 };
            }
            if c == ni.neg() {
                return ScalarKind::ImagFlip { neg_i_sign: -1 };
            }
        }
        // Check pure torsion root of unity +- w_N^r
        for r in 1..self.n {
            let pr = self.powers[r];
            if c == pr {
                return ScalarKind::UnitTwiddle { sign: 1, exp: r };
            }
            if c == pr.neg() {
                return ScalarKind::UnitTwiddle { sign: -1, exp: r };
            }
        }
        let (_, g, prim) = c.factor_content();
        // Also check if `prim` itself is +-i or +-w_N^r (when |g| >= 2)
        if g > 1 {
            if let Some(ni) = self.neg_i {
                if prim == ni || prim == ni.neg() {
                    return ScalarKind::CompositeCyclotomic {
                        content: g,
                        prim_nnz: 1,
                    };
                }
            }
            for r in 1..self.n {
                if prim == self.powers[r] || prim == self.powers[r].neg() {
                    return ScalarKind::CompositeCyclotomic {
                        content: g,
                        prim_nnz: 1,
                    };
                }
            }
        }
        ScalarKind::CompositeCyclotomic {
            content: g,
            prim_nnz: prim.nnz(),
        }
    }

    /// Exact division `a / b` when `b = +- w_N^r` is a torsion unit (`b^-1 = +- w_N^((N - r) mod N)`).
    #[allow(dead_code)]
    pub fn div_by_unit_twiddle(&self, a: CycElem, sign: i8, exp: usize) -> CycElem {
        let inv_exp = (self.n - (exp % self.n)) % self.n;
        let inv = self.powers[inv_exp].scale_int(sign as i64);
        self.mul(a, inv)
    }

    /// Check if `a == eta * b` for some cheap unit `eta in {+1, -1}` or `{+1, -1, +i, -i}`.
    /// Returns `Some(eta)` if so.
    pub fn cheap_unit_ratio(&self, a: CycElem, b: CycElem) -> Option<CycElem> {
        if a == b {
            return Some(CycElem::from_int(1));
        }
        if a == b.neg() {
            return Some(CycElem::from_int(-1));
        }
        if let Some(ni) = self.neg_i {
            let b_ni = self.mul(b, ni);
            if a == b_ni {
                return Some(ni);
            }
            if a == b_ni.neg() {
                return Some(ni.neg());
            }
        }
        None
    }

    /// Human-readable formatting of `c in Z[w_N]`.
    pub fn format_elem(&self, c: CycElem) -> String {
        match self.classify(c) {
            ScalarKind::Zero => "0".to_string(),
            ScalarKind::TrivialSign(s) => {
                if s >= 0 {
                    "1".to_string()
                } else {
                    "-1".to_string()
                }
            }
            ScalarKind::PureInt(v) => v.to_string(),
            ScalarKind::ImagFlip { neg_i_sign } => {
                if neg_i_sign >= 0 {
                    "(-i)".to_string()
                } else {
                    "(+i)".to_string()
                }
            }
            ScalarKind::UnitTwiddle { sign, exp } => {
                if sign > 0 {
                    format!("w{}^{}", self.n, exp)
                } else {
                    format!("-w{}^{}", self.n, exp)
                }
            }
            ScalarKind::CompositeCyclotomic { .. } => {
                let mut parts = Vec::new();
                for d in 0..self.deg {
                    let v = c.coeffs[d];
                    if v == 0 {
                        continue;
                    }
                    let term = if d == 0 {
                        format!("{}", v)
                    } else if d == 1 {
                        if v == 1 {
                            format!("w{}", self.n)
                        } else if v == -1 {
                            format!("-w{}", self.n)
                        } else {
                            format!("{}*w{}", v, self.n)
                        }
                    } else if v == 1 {
                        format!("w{}^{}", self.n, d)
                    } else if v == -1 {
                        format!("-w{}^{}", self.n, d)
                    } else {
                        format!("{}*w{}^{}", v, self.n, d)
                    };
                    parts.push(term);
                }
                format!("({})", parts.join(" + ").replace("+ -", "- "))
            }
        }
    }
}
