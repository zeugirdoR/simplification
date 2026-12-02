//! Exact Rational Analytic Number Theory Objective Functions over Exponent Pairs `(k, l)`.
//!
//! 1. **Dirichlet Divisor / Gauss Circle Problem `\Delta(x) \ll_\epsilon x^{\theta + \epsilon}`**:
//!    By truncated Voronoï / Vaaler Fourier series on `\sum_{n \le \sqrt{x}} \psi(x/n)`
//!    (Graham & Kolesnik, *Van der Corput's Method of Exponential Sums*, Ch. 4; ANTEDB Sec. 16):
//!    For EVERY valid exponent pair `(k, l)` (since `l >= k` and `l <= 1` always hold):
//!      `\theta_{\text{div}}(k, l) = \frac{k + l}{2k + 2}`.
//!
//! 2. **Riemann Zeta Growth Function `\mu(\sigma)` (`\zeta(\sigma + it) \ll_\epsilon |t|^{\theta + \epsilon}`)**
//!    for `\sigma \in [1/2, 1]` (Titchmarsh Ch. 5; Ivić *The Riemann Zeta-Function* Lemma 7.1 & Thm 7.3; ANTEDB Sec. 5):
//!    - When `l - k >= \sigma` (Approximate Functional Equation balanced at `x = y \asymp t^{1/2}`):
//!        `\theta_{\zeta(\sigma)}(k, l) = \frac{k + l - \sigma}{2}`.
//!    - When `l - k < \sigma` (Euler-Maclaurin / dyadic split balanced against trivial bound `N^{1 - \sigma}` at `N_0 = t^{k / (1 - l + k)}`):
//!        `\theta_{\zeta(\sigma)}(k, l) = \frac{k(1 - \sigma)}{1 - l + k}`.
//!    Notice both branches meet continuously at the ridge `l - k = \sigma`, where `\theta_{\zeta(\sigma)}(k, l) = k`!
//!    Because `\theta_{\zeta(\sigma)}` has a non-smooth convex ridge along `l - k = \sigma`,
//!    2-branch Convex-Hull DAG nodes `Conv(t, P1, P2)` straddling `l - k = \sigma` strictly outperform
//!    every un-interpolated pure `A/B` exponent pair!

use crate::rat::Rat;

#[derive(Clone, Debug)]
pub enum Objective {
    /// Dirichlet divisor / Gauss circle problem: `(k + l) / (2k + 2)`
    DirichletDivisor,
    /// Riemann zeta vertical-line growth order `\mu(\sigma)` for `\sigma \in [1/2, 1]`
    ZetaOrder { sigma: Rat },
}

impl Objective {
    /// Exact rational evaluation `\theta(k, l) \in \mathbb{Q}` (zero floating-point error).
    pub fn eval_exact(&self, k: &Rat, l: &Rat) -> Rat {
        match self {
            Objective::DirichletDivisor => {
                let two = Rat::from_i64(2);
                k.add(l).div(&two.mul(k).add(&two))
            }
            Objective::ZetaOrder { sigma } => {
                let diff = l.sub(k);
                if &diff >= sigma {
                    k.add(l).sub(sigma).div(&Rat::from_i64(2))
                } else {
                    let num = k.mul(&Rat::ONE.sub(sigma));
                    let den = Rat::ONE.sub(&diff);
                    num.div(&den)
                }
            }
        }
    }

    /// Fast `f64` evaluation used only for Metropolis-Hastings acceptance ratios inside MCMC inner loops;
    /// every candidate record / final certificate is evaluated and verified via `eval_exact`!
    #[inline]
    pub fn eval_f64(&self, k: f64, l: f64) -> f64 {
        match self {
            Objective::DirichletDivisor => (k + l) / (2.0 * k + 2.0),
            Objective::ZetaOrder { sigma } => {
                let sig = sigma.to_f64();
                let diff = l - k;
                if diff >= sig {
                    0.5 * (k + l - sig)
                } else {
                    k * (1.0 - sig) / (1.0 - diff)
                }
            }
        }
    }

    /// If this objective has a piecewise ridge (e.g. `l - k = sigma`) straddled by `P1 = (k1, l1)`
    /// and `P2 = (k2, l2)`, returns the exact algebraic ridge-crossing weight `t* in (0, 1)`
    /// such that `(1 - t*) * P1 + t* * P2` hits the ridge `l - k = sigma` with zero rounding error!
    pub fn exact_ridge_weight(&self, k1: &Rat, l1: &Rat, k2: &Rat, l2: &Rat) -> Option<Rat> {
        match self {
            Objective::DirichletDivisor => None, // Fractional-linear `(k+l)/(2k+2)` is monotone on segments
            Objective::ZetaOrder { sigma } => {
                let d1 = l1.sub(k1);
                let d2 = l2.sub(k2);
                if d1 == d2 {
                    return None;
                }
                // Solve `(1 - t)*d1 + t*d2 == sigma` => `t = (sigma - d1) / (d2 - d1)`
                let t = sigma.sub(&d1).div(&d2.sub(&d1));
                if t > Rat::ZERO && t < Rat::ONE {
                    Some(t)
                } else {
                    None
                }
            }
        }
    }
}
