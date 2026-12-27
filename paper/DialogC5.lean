/-
  DialogC5.lean
  =============================================================================
  Bare-kernel Lean 4.36.0 certificate (`Init` only, no Mathlib, no `sorry`) for the
  algebra of Dialog C5:

    "The Hessian metric of the Theory of Ignorance on a curved Fisher background:
     Gaussian location-scale, the general centre formula, and the gamma family."

  Authors: Carlos C. Rodríguez (crod569@gmail.com) & Claude (Anthropic)
  Date:    December 27, 2026

  WHAT IS CERTIFIED HERE, AND WHAT IS NOT.
  The calculus (covariant Hessians, Taylor coefficients at the centre, limits) is
  done in `dialogC5_simmy.py` with SymPy, and the raw expressions are simplified by
  Simmy.  That script prints the twelve Taylor coefficients ("jets") of the slice
  metric h that enter the Brioschi formula for the Gaussian curvature.  This file
  takes those jets as INPUT and certifies every algebraic step after them:

    Part 1  the Brioschi formula as a polynomial `brNum4` and two sanity checks;
    Part 2  the general centre theorem in d = 2, from the jets of h;
    Part 3  curvature of a Hessian metric (exponential families): K = Q/4;
    Part 4  the third derivative of the affinity in normal coordinates;
    Part 5  assembly: K_h(centre) = 4ν + (8 K_F + (1-2ν)² Q/4)/γ;
    Part 6  Gaussian location-scale;
    Part 7  gamma family;
    Part 8  consequences at the centre (R = 0, Einstein, 1+3 values);
    Part 9  signature at γ = 1: asymptotic determinant and the ν = 1/2 polynomial.

  Identities without division are stated over an arbitrary commutative ring
  (`Lean.Grind.CommRing`), so they hold verbatim over the reals.  Statements with
  division or order are stated over `Rat`, the only ordered field in `Init`; they
  are identities of rational functions with rational coefficients, so their truth
  over `Rat` for all arguments is their truth as formal identities.

  Axioms used: `propext`, `Classical.choice`, `Quot.sound` (through `grind`).
-/

set_option autoImplicit false

namespace DialogC5

open Lean Grind

/-! ## Part 0: order helpers over `Rat` -/

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases (Rat.le_total (a := 0) (b := x)) with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have h2 : 0 ≤ (-x) * (-x) := Rat.mul_nonneg h' h'
    have h3 : (-x) * (-x) = x * x := by grind
    rw [h3] at h2; exact h2

/-! ## Part 1: the Brioschi formula

For a surface metric `E dx² + 2F dx dy + G dy²` the Gaussian curvature is
`K = brNum4(jet) / (4 (EG - F²)²)`, where the jet is
`(E, F, G, E_x, E_y, F_x, F_y, G_x, G_y, E_yy, F_xy, G_xx)` at the point.
`brNum4` is four times the difference of the two Brioschi determinants. -/

section ring
variable {R : Type} [CommRing R]

def brNum4 (E F G Ex Ey Fx Fy Gx Gy Eyy Fxy Gxx : R) : R :=
  (2 * (-Eyy + 2 * Fxy - Gxx) * (E * G - F * F)
     - Ex * ((2 * Fy - Gx) * G - F * Gy)
     + (2 * Fx - Ey) * ((2 * Fy - Gx) * F - E * Gy))
  - (-(Ey * (Ey * G - F * Gx)) + Gx * (Ey * F - E * Gx))

/-- Sanity check 1: Riemann normal coordinates on a surface of curvature `κ`, metric scaled
by 3 to avoid fractions: `3g = 3δ - κ (y, -x)(y, -x)ᵀ`.  Curvature of `3g` is `κ/3`. -/
theorem brioschi_normal_coords (κ : R) :
    3 * brNum4 (3 : R) 0 3 0 0 0 0 0 0 (-(2 * κ)) κ (-(2 * κ)) = κ * (4 * ((3 * 3 - 0 * 0) * (3 * 3 - 0 * 0))) := by
  unfold brNum4; grind

/-- Sanity check 2: a conformally flat metric `e^{2ω} δ` at a critical point of `ω`, with
`e^{2ω} = 1 + s x² + t y² + …`:  `K = -(ω_xx + ω_yy) = -(s + t)`. -/
theorem brioschi_conformal (s t : R) :
    brNum4 (1 : R) 0 1 0 0 0 0 0 0 (2 * t) 0 (2 * s) = -(s + t) * (4 * ((1 * 1 - 0 * 0) * (1 * 1 - 0 * 0))) := by
  unfold brNum4; grind

/-! ## Part 2: the general centre theorem in d = 2 (ring form)

Input (from `dialogC5_simmy.py`, task S2): in Riemann normal coordinates of a Fisher metric
of curvature `κ` at the centre, with
`Φ = 1 + (a/2)(x² + y²) + c30 x³ + c21 x²y + c12 xy² + c03 y³ + q22 x²y² + …`,
the jets of `12 ν h`, `h = ∇²Φ/(4νΦ)`, are the arguments below. -/

theorem centre_ring (a κ c30 c21 c12 c03 q22 : R) :
    brNum4 (3 * a) 0 (3 * a) (18 * c30) (6 * c21) (6 * c21) (6 * c12) (6 * c12) (18 * c03)
      (-3 * a * a - 4 * a * κ + 12 * q22) (2 * a * κ + 12 * q22) (-3 * a * a - 4 * a * κ + 12 * q22)
    = 108 * a * (a * a * a + 2 * κ * a * a + c21 * c21 + c12 * c12 - 3 * c30 * c12 - 3 * c21 * c03) := by
  unfold brNum4; grind

/-! ## Part 3: curvature of a Hessian metric

If `g = Hess ψ` (an exponential family in natural parameters) then
`E_x = ψ_xxx = t111`, `E_y = F_x = t112`, `F_y = G_x = t122`, `G_y = t222`, and
`E_yy = F_xy = G_xx = ψ_xxyy = w`.  The fourth derivative cancels and
`4 (det g)² K` equals `(det g)² Q`, with `Q = g^{mn}(T_12m T_12n - T_11m T_22n)/det g`. -/

def Qnum (g11 g12 g22 t111 t112 t122 t222 : R) : R :=
  g22 * (t112 * t112 - t111 * t122) - g12 * (t112 * t122 - t111 * t222) + g11 * (t122 * t122 - t112 * t222)

theorem hessian_metric_curvature (g11 g12 g22 t111 t112 t122 t222 w : R) :
    brNum4 g11 g12 g22 t111 t112 t112 t122 t122 t222 w w w = Qnum g11 g12 g22 t111 t112 t122 t222 := by
  unfold brNum4 Qnum; grind

/-- `Qnum` is the adjugate contraction: `Σ_{m,n} adj(g)^{mn} (T_12m T_12n - T_11m T_22n)`. -/
theorem Qnum_is_contraction (g11 g12 g22 t111 t112 t122 t222 : R) :
    Qnum g11 g12 g22 t111 t112 t122 t222
      = g22 * (t112 * t112 - t111 * t122) + (-g12) * (t112 * t122 - t111 * t222)
        + (-g12) * (t122 * t112 - t112 * t122) + g11 * (t122 * t122 - t112 * t222) := by
  unfold Qnum; grind

/-! ## Part 4: third derivative of the affinity `H = ∫ p_θ^{1-ν} p_0^ν` at the centre

With `T = E[ℓ_i ℓ_j ℓ_k]`, `S = E[ℓ_ij ℓ_k] + E[ℓ_ik ℓ_j] + E[ℓ_jk ℓ_i]` and
`E[ℓ_ijk] = -(S + T)`, differentiation gives
`H_ijk = (1-ν)((1-ν)² T + (1-ν) S + E[ℓ_ijk])`.
In normal coordinates `∂_k g_ij = 0` reads `a_{ik,j} + a_{jk,i} = -T` for each of the three
arrangements, where `a_{ij,k} = E[ℓ_ij ℓ_k]`. -/

theorem normal_coords_S (a1 a2 a3 T : R) (h1 : a2 + a3 = -T) (h2 : a1 + a3 = -T) (h3 : a1 + a2 = -T) :
    2 * (a1 + a2 + a3) = -(3 * T) := by grind

theorem affinity_third_derivative (ν T S : R) (hS : 2 * S = -(3 * T)) :
    2 * ((1 - ν) * ((1 - ν) * (1 - ν) * T + (1 - ν) * S + (-(S + T)))) = -(ν * (1 - ν) * (1 - 2 * ν) * T) := by
  grind

end ring

/-! ## Part 2 (field form) and Part 5: assembly over `Rat` -/

/-- Gaussian curvature from a 2-jet. -/
def brioschi (E F G Ex Ey Fx Fy Gx Gy Eyy Fxy Gxx : Rat) : Rat :=
  brNum4 E F G Ex Ey Fx Fy Gx Gy Eyy Fxy Gxx / (4 * ((E * G - F * F) * (E * G - F * F)))

/-- The general centre theorem in d = 2, with the jets of `h` itself (task S2). -/
theorem centre_theorem (a ν κ c30 c21 c12 c03 q22 : Rat) (ha : a ≠ 0) (hν : ν ≠ 0) :
    brioschi (a / (4 * ν)) 0 (a / (4 * ν)) (3 * c30 / (2 * ν)) (c21 / (2 * ν)) (c21 / (2 * ν))
      (c12 / (2 * ν)) (c12 / (2 * ν)) (3 * c03 / (2 * ν))
      ((-3 * a * a - 4 * a * κ + 12 * q22) / (12 * ν)) ((a * κ + 6 * q22) / (6 * ν))
      ((-3 * a * a - 4 * a * κ + 12 * q22) / (12 * ν))
    = 4 * ν * (1 + 2 * κ / a)
      + (ν / (a * a * a)) * ((2 * c21) * (2 * c21) + (2 * c12) * (2 * c12) - (6 * c30) * (2 * c12) - (2 * c21) * (6 * c03)) := by
  unfold brioschi brNum4; grind

/-- The skewness invariant in an orthonormal frame: `Q = Σ_m (T_12m² - T_11m T_22m)`. -/
def Qorth (T111 T112 T122 T222 : Rat) : Rat :=
  T112 * T112 + T122 * T122 - T111 * T122 - T112 * T222

/-- Assembly.  With `a = γν` (second-order coefficient of `Φ`) and
`Φ_ijk = γ ν (1-2ν) T_ijk / 2` (Part 4, and `Φ = N^{-1/(1-ν)}`, `N = 1 - γ(1-H)`),
that is `c30 = Φ_111/6`, `c21 = Φ_112/2`, `c12 = Φ_122/2`, `c03 = Φ_222/6`:

  `K_h(centre) = 4ν + (8 κ + (1-2ν)² Q/4)/γ`. -/
theorem centre_formula (ν γ κ T111 T112 T122 T222 q22 : Rat) (hγ : γ ≠ 0) (hν : ν ≠ 0) :
    brioschi (γ * ν / (4 * ν)) 0 (γ * ν / (4 * ν))
      (3 * (γ * ν * (1 - 2 * ν) * T111 / 12) / (2 * ν)) ((γ * ν * (1 - 2 * ν) * T112 / 4) / (2 * ν))
      ((γ * ν * (1 - 2 * ν) * T112 / 4) / (2 * ν)) ((γ * ν * (1 - 2 * ν) * T122 / 4) / (2 * ν))
      ((γ * ν * (1 - 2 * ν) * T122 / 4) / (2 * ν)) (3 * (γ * ν * (1 - 2 * ν) * T222 / 12) / (2 * ν))
      ((-3 * (γ * ν) * (γ * ν) - 4 * (γ * ν) * κ + 12 * q22) / (12 * ν)) (((γ * ν) * κ + 6 * q22) / (6 * ν))
      ((-3 * (γ * ν) * (γ * ν) - 4 * (γ * ν) * κ + 12 * q22) / (12 * ν))
    = 4 * ν + (8 * κ + (1 - 2 * ν) * (1 - 2 * ν) * Qorth T111 T112 T122 T222 / 4) / γ := by
  have ha : γ * ν ≠ 0 := by grind
  rw [centre_theorem (γ * ν) ν κ (γ * ν * (1 - 2 * ν) * T111 / 12) (γ * ν * (1 - 2 * ν) * T112 / 4)
        (γ * ν * (1 - 2 * ν) * T122 / 4) (γ * ν * (1 - 2 * ν) * T222 / 12) q22 ha hν]
  unfold Qorth; grind

/-- Exponential (dually flat) families have `Q = 4 K_F` (Part 3), hence
`K_h(centre) = 4ν + (8 + (1-2ν)²) K_F / γ`. -/
theorem centre_formula_exponential (ν γ κ Q : Rat) (hQ : Q = 4 * κ) :
    4 * ν + (8 * κ + (1 - 2 * ν) * (1 - 2 * ν) * Q / 4) / γ = 4 * ν + (8 + (1 - 2 * ν) * (1 - 2 * ν)) * κ / γ := by
  subst hQ; grind

/-- At `ν = 1/2` the skewness term drops out for every model: `K_h(centre) = 2 + 8 K_F/γ`. -/
theorem centre_formula_half (γ κ Q : Rat) :
    4 * (1 / 2 : Rat) + (8 * κ + (1 - 2 * (1 / 2 : Rat)) * (1 - 2 * (1 / 2 : Rat)) * Q / 4) / γ = 2 + 8 * κ / γ := by
  grind

/-! ## Part 6: Gaussian location-scale `N(μ, σ² Iₙ)` -/

/-- Fisher metric `(dμ² + 2n dσ²)/σ²` in coordinates `(μ, σ)`: curvature `-1/(2n)`. -/
theorem gauss_fisher_curvature (n σ : Rat) (hn : n ≠ 0) (hσ : σ ≠ 0) :
    brioschi (1 / (σ * σ)) 0 (2 * n / (σ * σ)) 0 (-2 / (σ * σ * σ)) 0 0 0 (-(4 * n) / (σ * σ * σ))
      (6 / (σ * σ * σ * σ)) 0 0
    = -1 / (2 * n) := by
  unfold brioschi brNum4; grind

/-- Skewness of the Gaussian family in the orthonormal frame `(σ ∂_μ, (σ/√(2n)) ∂_σ)`:
`T_112 = 2/√(2n)`, `T_222 = 8n/(2n)^{3/2}`, `T_111 = T_122 = 0`, so with `r = 1/√(2n)`,
`r² = 1/(2n)`:  `Q = T_112² - T_112 T_222 = 4r² - 2r · 8n r³ = -2/n = 4 K_F`. -/
theorem gauss_Q (n r : Rat) (hn : n ≠ 0) (hr : r * r = 1 / (2 * n)) :
    Qorth 0 (2 * r) 0 (8 * n * (r * r * r)) = 4 * (-1 / (2 * n)) := by
  unfold Qorth
  have h1 : (2 * r) * (2 * r) = 4 * (r * r) := by grind
  have h2 : (2 * r) * (8 * n * (r * r * r)) = 16 * n * ((r * r) * (r * r)) := by grind
  rw [show (2 * r) * (2 * r) + 0 * 0 - 0 * 0 - (2 * r) * (8 * n * (r * r * r))
        = 4 * (r * r) - 16 * n * ((r * r) * (r * r)) by grind, hr]
  grind

/-- `K_h(centre) = 4ν - (8 + (1-2ν)²)/(2nγ)` for the Gaussian location-scale family. -/
theorem gauss_centre (ν γ n : Rat) (hγ : γ ≠ 0) (hn : n ≠ 0) :
    4 * ν + (8 + (1 - 2 * ν) * (1 - 2 * ν)) * (-1 / (2 * n)) / γ
      = 4 * ν - (8 + (1 - 2 * ν) * (1 - 2 * ν)) / (2 * n * γ) := by
  grind

/-- Direct certificate, independent of the general theorem: the jets of `h` at the centre
`(μ, σ) = (0, 1)` in the coordinates `(μ₁, σ)`, computed by brute force in task S5b, give the
same value. -/
theorem gauss_centre_direct (ν γ n : Rat) (hγ : γ ≠ 0) (hn : n ≠ 0) :
    brioschi (γ / 4) 0 (γ * n / 2) 0 (-(γ * (2 * ν + 1)) / 4) (-(γ * (2 * ν - 1)) / 4) 0 0 (-(2 * γ * n * ν))
      (-(γ * (2 * γ * n * ν * ν - 2 * γ * n * ν - 2 * n * ν * ν + 2 * n * ν - 8 * ν * ν - 2 * ν - 3)) / 4)
      (-(γ * (2 * γ * n * ν * ν - 4 * γ * n * ν - 2 * n * ν * ν + 2 * n * ν - 8 * ν * ν + 4 * ν + 1)) / 4)
      (-(γ * ν * (γ * n * ν - γ * n - n * ν + n - 4 * ν + 2)) / 2)
    = 4 * ν - (8 + (1 - 2 * ν) * (1 - 2 * ν)) / (2 * n * γ) := by
  unfold brioschi brNum4; grind

/-! ## Part 7: the gamma family (shape `α`, rate `β`; `p1 = ψ₁(α)`, `p2 = ψ₂(α)`) -/

/-- Fisher metric `[[p1, -1/β], [-1/β, α/β²]]` in coordinates `(α, β)`:
`K_F = (p1 + α p2) / (4 (α p1 - 1)²)`. -/
theorem gamma_fisher_curvature (α β p1 p2 : Rat) (hβ : β ≠ 0) (hD : α * p1 - 1 ≠ 0) :
    brioschi p1 (-1 / β) (α / (β * β)) p2 0 0 (1 / (β * β)) (1 / (β * β)) (-(2 * α) / (β * β * β)) 0 0 0
    = (p1 + α * p2) / (4 * ((α * p1 - 1) * (α * p1 - 1))) := by
  unfold brioschi brNum4; grind

/-- Skewness tensor `T_ααα = p2`, `T_ααβ = 0`, `T_αββ = 1/β²`, `T_βββ = -2α/β³`:
the invariant `Q = Qnum/(det g)²` equals `4 K_F`. -/
theorem gamma_Q (α β p1 p2 : Rat) (hβ : β ≠ 0) (hD : α * p1 - 1 ≠ 0) :
    Qnum p1 (-1 / β) (α / (β * β)) p2 0 (1 / (β * β)) (-(2 * α) / (β * β * β))
        / ((p1 * (α / (β * β)) - (-1 / β) * (-1 / β)) * (p1 * (α / (β * β)) - (-1 / β) * (-1 / β)))
    = 4 * ((p1 + α * p2) / (4 * ((α * p1 - 1) * (α * p1 - 1)))) := by
  unfold Qnum; grind

/-- `K_h(centre) = 4ν + (8 + (1-2ν)²)(p1 + α p2)/(4γ(α p1 - 1)²)` for the gamma family. -/
theorem gamma_centre (ν γ α p1 p2 : Rat) (hγ : γ ≠ 0) (hD : α * p1 - 1 ≠ 0) :
    4 * ν + (8 + (1 - 2 * ν) * (1 - 2 * ν)) * ((p1 + α * p2) / (4 * ((α * p1 - 1) * (α * p1 - 1)))) / γ
      = 4 * ν + (8 + (1 - 2 * ν) * (1 - 2 * ν)) * (p1 + α * p2) / (4 * γ * ((α * p1 - 1) * (α * p1 - 1))) := by
  grind

/-- Direct certificate, independent of the general theorem: the jets of `8h` at the centre in
the coordinates `(α, β)`, computed by brute force in task S6f, written without division:
`b` stands for `1/β` and `D` for `1/(α p1 - 1)` (hypothesis `hD`).  The pentagamma `ψ₃` has
already dropped out of the jets.  With `Δ = EG - F²` of `8h`, the Brioschi formula reads
`K(8h) = brNum4 / (4Δ²)` and `K_h = 8 K(8h)`, so the statement is

  `4γ K_h = 16νγ + (8 + (1-2ν)²)(p1 + α p2) D²`. -/
theorem gamma_centre_direct {R : Type} [CommRing R] (ν γ α b p1 p2 D : R) (hD : (α * p1 - 1) * D = 1) :
    32 * γ * brNum4 (2 * γ * p1) (-(2 * γ * b)) (2 * α * γ * (b * b))
      (-(γ * p2 * (2 * ν - 3))) 0 0 (-(γ * (2 * ν - 3) * (b * b))) (-(γ * (2 * ν - 3) * (b * b)))
      (2 * α * γ * (2 * ν - 3) * (b * b * b))
      (-(γ * ν * (2 * α * α * γ * ν * p1 * p1 - 2 * α * α * γ * p1 * p1 - 2 * α * α * ν * p1 * p1 + 2 * α * α * p1 * p1
                  + 2 * α * γ * ν * p1 - 6 * α * γ * p1 - 2 * α * ν * p1 + 2 * α * p1 + α * p2
                  - 4 * γ * ν + 8 * γ + 4 * ν - 4) * (b * b) * D))
      (-(γ * ν * (2 * α * α * γ * ν * p1 * p1 - 4 * α * α * γ * p1 * p1 - 2 * α * α * ν * p1 * p1 + 2 * α * α * p1 * p1
                  + 2 * α * γ * ν * p1 - 2 * α * γ * p1 - 2 * α * ν * p1 + 2 * α * p1
                  - 4 * γ * ν + 6 * γ + 4 * ν - p1 - 4) * (b * b) * D))
      (-(γ * ν * (2 * α * α * γ * ν * p1 * p1 - 2 * α * α * γ * p1 * p1 - 2 * α * α * ν * p1 * p1 + 2 * α * α * p1 * p1
                  + 2 * α * γ * ν * p1 - 6 * α * γ * p1 - 2 * α * ν * p1 + 2 * α * p1 + α * p2
                  - 4 * γ * ν + 8 * γ + 4 * ν - 4) * (b * b) * D))
    = (16 * ν * γ + (8 + (1 - 2 * ν) * (1 - 2 * ν)) * (p1 + α * p2) * (D * D))
      * (4 * (((2 * γ * p1) * (2 * α * γ * (b * b)) - (2 * γ * b) * (2 * γ * b))
              * ((2 * γ * p1) * (2 * α * γ * (b * b)) - (2 * γ * b) * (2 * γ * b)))) := by
  unfold brNum4; grind

/-! ## Part 8: consequences at the centre

With `K` the (isotropic) slice curvature at the centre, `d` the parameter dimension and
`u = 4(1-ν)F`:  `R u = d(4νd - (d-1)(K+1))`, `ρ u = d(d-1)(K+1-4ν)/2`,
`p u = (d-1)((K+1)(2-d)/2 + 2ν(d-1))`. -/

def Ru (d ν K : Rat) : Rat := d * (4 * ν * d - (d - 1) * (K + 1))
def rhou (d ν K : Rat) : Rat := d * (d - 1) * (K + 1 - 4 * ν) / 2
def pu (d ν K : Rat) : Rat := (d - 1) * ((K + 1) * (2 - d) / 2 + 2 * ν * (d - 1))
def Kgauss (ν γ n : Rat) : Rat := 4 * ν - (8 + (1 - 2 * ν) * (1 - 2 * ν)) / (2 * n * γ)

/-- Trace of the Einstein tensor in `d + 1` dimensions. -/
theorem trace_identity (d ν K : Rat) : (d - 1) * Ru d ν K = -2 * (rhou d ν K - d * pu d ν K) := by
  unfold Ru rhou pu; grind

/-- Flat Fisher metric and symmetric margin (`K = 4ν`, Dialog C4): `R u = d(4ν - d + 1)`. -/
theorem flat_case (d ν : Rat) : Ru d ν (4 * ν) = d * (4 * ν - d + 1) := by
  unfold Ru; grind

/-- Gaussian location-scale: `R u = (n+1)(4ν - n + (8 + (1-2ν)²)/(2γ))`. -/
theorem gauss_Ru (ν γ n : Rat) (hγ : γ ≠ 0) (hn : n ≠ 0) :
    Ru (n + 1) ν (Kgauss ν γ n) = (n + 1) * (4 * ν - n + (8 + (1 - 2 * ν) * (1 - 2 * ν)) / (2 * γ)) := by
  unfold Ru Kgauss; grind

/-- `R = 0` at the centre exactly when `n = 4ν + (8 + (1-2ν)²)/(2γ)` (for `n ≠ -1`). -/
theorem gauss_R_zero_iff (ν γ n : Rat) (hγ : γ ≠ 0) (hn : n ≠ 0) (hn1 : n + 1 ≠ 0) :
    Ru (n + 1) ν (Kgauss ν γ n) = 0 ↔ n = 4 * ν + (8 + (1 - 2 * ν) * (1 - 2 * ν)) / (2 * γ) := by
  rw [gauss_Ru ν γ n hγ hn]
  constructor
  · intro h
    have h2 : 4 * ν - n + (8 + (1 - 2 * ν) * (1 - 2 * ν)) / (2 * γ) = 0 := by grind
    grind
  · intro h; grind

/-- `1+3` (`n = 2`), `ν = 1/2`:  `R u = 12/γ`, `ρ u = 3(1 - 2/γ)`, `p u = 1 + 2/γ`. -/
theorem gauss_1p3_R (γ : Rat) (hγ : γ ≠ 0) : Ru 3 (1 / 2) (Kgauss (1 / 2) γ 2) = 12 / γ := by
  unfold Ru Kgauss; grind
theorem gauss_1p3_rho (γ : Rat) (hγ : γ ≠ 0) : rhou 3 (1 / 2) (Kgauss (1 / 2) γ 2) = 3 * (1 - 2 / γ) := by
  unfold rhou Kgauss; grind
theorem gauss_1p3_p (γ : Rat) (hγ : γ ≠ 0) : pu 3 (1 / 2) (Kgauss (1 / 2) γ 2) = 1 + 2 / γ := by
  unfold pu Kgauss; grind

/-- `ρ + p = (d-1)(K + 1 - 2ν)`: the Ricci tensor is pure trace at the centre iff `K = 2ν - 1`. -/
theorem einstein_condition (d ν K : Rat) : rhou d ν K + pu d ν K = (d - 1) * (K + 1 - 2 * ν) := by
  unfold rhou pu; grind

/-- For the Gaussian family `K = 2ν - 1` reads `2nγ(2ν+1) = 8 + (1-2ν)²`. -/
theorem gauss_einstein_iff (ν γ n : Rat) (hγ : γ ≠ 0) (hn : n ≠ 0) :
    Kgauss ν γ n = 2 * ν - 1 ↔ 2 * n * γ * (2 * ν + 1) = 8 + (1 - 2 * ν) * (1 - 2 * ν) := by
  unfold Kgauss
  constructor
  · intro h; grind
  · intro h; grind

/-- `1+3`, `ν = 1/2`, `γ = 1`: the centre is Einstein with `R u = 12`, `ρ u = -3`, `p u = 3`. -/
theorem gauss_1p3_gamma1 :
    Kgauss (1 / 2) 1 2 = 0 ∧ Ru 3 (1 / 2) 0 = 12 ∧ rhou 3 (1 / 2) 0 = -3 ∧ pu 3 (1 / 2) 0 = 3 := by
  unfold Kgauss Ru rhou pu; grind

/-! ## Part 9: signature at `γ = 1`

Task S7a: as `σ → 0` with `m = μσ` fixed, `σ² · 4νh` tends to the matrix with entries
`A11 = (k+q)/c + q`, `A12² = q (1-k-q)²`, `A22 = (k+q)² - 2q`, where `k = nν/(1-ν)`,
`q = (νm/(1-ν))²`, `c = 2n`. -/

section ring9
variable {R : Type} [CommRing R]

/-- The limit determinant, multiplied by `c`. -/
theorem asymptotic_det (k q c : R) :
    ((k + q) + c * q) * ((k + q) * (k + q) - 2 * q) - c * (q * ((1 - k - q) * (1 - k - q)))
      = c * (q * (2 * k - 1)) + (k + q) * ((k + q) * (k + q) - 2 * q) := by grind

theorem complete_square (k q : R) :
    (k + q) * (k + q) - 2 * q = (q + k - 1) * (q + k - 1) + (2 * k - 1) := by grind

/-- At `q = 1 - k` the limit determinant (times `c`) is `(2k-1)(c(1-k) + 1)`. -/
theorem asymptotic_det_witness (k c : R) :
    c * ((1 - k) * (2 * k - 1)) + (k + (1 - k)) * ((k + (1 - k)) * (k + (1 - k)) - 2 * (1 - k))
      = (2 * k - 1) * (c * (1 - k) + 1) := by grind

/-- `ν = 1/2`, `γ = 1`: the numerator `P` of `det(4νh)` in `M = μ²`, `S = σ²`. -/
def Pnum (n M S : R) : R :=
  M * M * M * (S * S * S)
  + M * M * ((2 - n) * (S * S * S * S) + 2 * n * (S * S * S) + (3 * n - 2) * (S * S))
  + M * (3 * n * n * (S * S * S * S * S) + 4 * n * (n + 2) * (S * S * S * S) + 6 * n * (n + 2) * (S * S * S)
         + 12 * n * n * (S * S) + n * (7 * n - 4) * S)
  + n * n * (n * (S * S * S * S * S * S) + 2 * (n + 2) * (S * S * S * S * S) - (n - 16) * (S * S * S * S)
             - 4 * (n - 6) * (S * S * S) - (n - 16) * (S * S) + 2 * (n + 2) * S + n)

theorem Pnum_decomposition (n M S : R) :
    4 * Pnum n M S
      = M * (S * S * S) * ((2 * M - (n - 2) * S) * (2 * M - (n - 2) * S) + (11 * n * n + 4 * n - 4) * (S * S))
        + 4 * (n * n * ((S + 1) * (S + 1) * (S + 1) * (S + 1)) * (n * ((S - 1) * (S - 1)) + 4 * S))
        + 4 * (M * S * (2 * n * M * (S * S) + (3 * n - 2) * M * S + 4 * n * (n + 2) * (S * S * S)
                        + 6 * n * (n + 2) * (S * S) + 12 * n * n * S + n * (7 * n - 4))) := by
  unfold Pnum; grind

end ring9

/-- For `2k > 1` the diagonal limit entry `(k+q)² - 2q` is positive for every `q`. -/
theorem asymptotic_entry_pos (k q : Rat) (h : 2 * k - 1 > 0) : (k + q) * (k + q) - 2 * q > 0 := by
  have h1 := complete_square k q
  have h2 := sq_nonneg (q + k - 1)
  grind

/-- For `2k > 1`, `q ≥ 0`, `c > 0` the limit determinant is positive: the signature survives
the corner `σ → 0`.  (`k = nν/(1-ν)`, so `2k > 1` is `ν > 1/(2n+1)`.) -/
theorem asymptotic_det_pos (k q c : Rat) (hk : 2 * k - 1 > 0) (hq : 0 ≤ q) (hc : 0 < c) :
    c * (q * (2 * k - 1)) + (k + q) * ((k + q) * (k + q) - 2 * q) > 0 := by
  have h1 : 0 < (k + q) * (k + q) - 2 * q := asymptotic_entry_pos k q hk
  have h2 : 0 < k + q := by grind
  have h3 : 0 < (k + q) * ((k + q) * (k + q) - 2 * q) := Rat.mul_pos h2 h1
  have h4 : 0 ≤ q * (2 * k - 1) := Rat.mul_nonneg hq (by grind)
  have h5 : 0 ≤ c * (q * (2 * k - 1)) := Rat.mul_nonneg (by grind) h4
  grind

/-- For `2k < 1`, `c > 0` the limit determinant is negative at `q = 1 - k > 0`:
the signature is lost near `σ → 0`.  (`2k < 1` is `ν < 1/(2n+1)`.) -/
theorem asymptotic_det_neg (k c : Rat) (hk : 2 * k - 1 < 0) (hc : 0 < c) :
    0 < 1 - k ∧ c * ((1 - k) * (2 * k - 1)) + (k + (1 - k)) * ((k + (1 - k)) * (k + (1 - k)) - 2 * (1 - k)) < 0 := by
  refine ⟨by grind, ?_⟩
  rw [asymptotic_det_witness k c]
  have h1 : 0 < c * (1 - k) + 1 := by
    have : 0 < c * (1 - k) := Rat.mul_pos hc (by grind)
    grind
  have h2 : 0 < (1 - 2 * k) * (c * (1 - k) + 1) := Rat.mul_pos (by grind) h1
  grind

/-- The quadratic form in `P` is non-negative, and positive when `S ≠ 0`, for `n ≥ 1`. -/
theorem quadratic_form_pos (n M S : Rat) (hn : 1 ≤ n) (hS : 0 < S) :
    0 < (2 * M - (n - 2) * S) * (2 * M - (n - 2) * S) + (11 * n * n + 4 * n - 4) * (S * S) := by
  have h1 := sq_nonneg (2 * M - (n - 2) * S)
  have h2 : 0 < S * S := Rat.mul_pos hS hS
  have h3 : 0 ≤ (n - 1) * (n - 1) := sq_nonneg (n - 1)
  have h3' : (n - 1) * (n - 1) = n * n - 2 * n + 1 := by grind
  have h4 : 0 < 11 * n * n + 4 * n - 4 := by grind
  have h5 : 0 < (11 * n * n + 4 * n - 4) * (S * S) := Rat.mul_pos h4 h2
  grind

/-- The middle group of `P`: `n(S-1)² + 4S > 0` for `n ≥ 1`, `S > 0`. -/
theorem middle_group_pos (n S : Rat) (hn : 1 ≤ n) (hS : 0 < S) : 0 < n * ((S - 1) * (S - 1)) + 4 * S := by
  have h1 := sq_nonneg (S - 1)
  have h2 : 0 ≤ n * ((S - 1) * (S - 1)) := Rat.mul_nonneg (by grind) h1
  grind

end DialogC5

#print axioms DialogC5.centre_ring
#print axioms DialogC5.centre_formula
#print axioms DialogC5.gamma_fisher_curvature
#print axioms DialogC5.asymptotic_det_pos
#print axioms DialogC5.Pnum_decomposition
#print axioms DialogC5.gauss_centre_direct
#print axioms DialogC5.gamma_centre_direct
