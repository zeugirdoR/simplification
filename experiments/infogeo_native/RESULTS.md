# Out-of-Sample Benchmark & 3-Way Ablation: Native Rust `Sim 2.0` in Information Geometry

All 17 Fisher-Rao / Amari-Chentsov curvature invariants (2D, 3D, and 4D statistical manifolds) are constructed from raw unsimplified partial derivatives and explicit $2\times 2$, $3\times 3$, and $4\times 4$ Cramer-adjugate matrix inverses `g^{ij}` with **ZERO** SymPy `simplify` / `cancel` / `sqf` / `factor` calls anywhere inside `sim_rs.Sim`. Every output across every baseline and ablation stage is verified at 8 random parameter points in 50-digit `mpmath` arbitrary precision (`max_rel_err < 1e-40`).

## 1. Three-Way Algorithmic Ablation (`SymPy cancel()+factor()` vs `poly.rs (steps=0)` vs `Full Sim 2.0`)

To separate exact algebraic GCD/square-free normalization from stochastic search and Two-Part MDL coordinate invention, we evaluate:
- **(1) `SymPy cancel() + factor()`** (`sp.factor(sp.cancel(expr))`, 20s timeout, componentwise on `pair`),
- **(2) Deterministic `poly.rs` GCD/Sqf Only (`steps=0`)** (`Sim(..., steps=0, two_part_mdl=False)`, zero MCMC proposals),
- **(3) Full Native Rust `Sim 2.0` (`steps=10000`, `two_part_mdl=True`)** (`poly.rs` + Metropolis-accepted Coupled Parallel Tempering (`_psf`, Horner, Laurent split, radical merge) + Two-Part MDL).

| Benchmark | Regime | Raw Chars (MDL) | (1) `SymPy cancel()+factor()` Chars / Time (MDL) | (2) `poly.rs` GCD/Sqf Only (`steps=0`) Chars / Time (MDL) | (3) **Full `Sim 2.0` (`poly.rs` + PT + MDL)** Chars / Time (MDL) | PT+MDL Gain over `poly.rs` |
|---|---|---:|---:|---:|---:|---:|
| `A1_gaussian_std_R` | `syzygy_collapse` | 2 (2.0) | 2 / 0.000s (2.0) | 2 / 0.000s (2.0) | **2** / 0.000s (**2.0**) | 0.0 (Solved at Step 0) |
| `A2_gaussian_natural_R` | `syzygy_collapse` | 2,633 (1427.0) | 2 / 0.047s (2.0) | 2 / 0.001s (2.0) | **2** / 0.001s (**2.0**) | 0.0 (Solved at Step 0) |
| `A3_gaussian_natural_R_alpha` | `syzygy_collapse` | 6,019 (3095.0) | 23 / 0.103s (11.0) | 12 / 0.001s (6.0) | **12** / 0.014s (**6.0**) | 0.0 (Solved at Step 0) |
| `A4_inv_gaussian_natural_R` | `syzygy_collapse` | 7,995 (3912.0) | 2 / 0.487s (2.0) | 2 / 0.001s (2.0) | **2** / 0.001s (**2.0**) | 0.0 (Solved at Step 0) |
| `A5_inv_gaussian_natural_R_alpha` | `syzygy_collapse` | 13,943 (6499.0) | 23 / 1.062s (11.0) | 12 / 0.001s (6.0) | **12** / 0.015s (**6.0**) | 0.0 (Solved at Step 0) |
| `A6_inv_gaussian_skewness_T2` | `irreducible_invariant` | 773 (391.0) | 72 / 0.051s (42.0) | 52 / 0.000s (20.0) | **22** / 0.031s (**10.0**) | **-10.0 MDL (2.00x)** |
| `B1_bivar_normal_3d_R` | `syzygy_collapse` | 491,227 (262382.0) | **TIMEOUT (>20s)** (20.00s) | 2 / 0.018s (2.0) | **2** / 0.016s (**2.0**) | 0.0 (Solved at Step 0) |
| `B2_bivar_normal_3d_Ricci_form` | `irreducible_invariant` | 446,228 (236953.0) | **TIMEOUT (>20s)** (20.00s) | 160 / 0.016s (81.0) | **55 (69 tot)** / 0.079s (**34.5**) | **-46.5 MDL (2.35x)** |
| `C1_beta_R` | `irreducible_invariant` | 6,280 (2843.0) | **TIMEOUT (>20s)** (20.00s) | 88 / 0.001s (30.0) | **87** / 0.056s (**29.0**) | **-1.0 MDL (1.03x)** |
| `C2_beta_skewness_T2` | `irreducible_invariant` | 1,057 (495.0) | 333 / 0.028s (141.0) | 312 / 0.001s (141.0) | **170 (196 tot)** / 0.127s (**89.0**) | **-52.0 MDL (1.58x)** |
| `C3_beta_pair_R_T2` | `irreducible_invariant` | 7,345 (3352.0) | **TIMEOUT (>20s)** (20.00s) | 408 / 0.002s (174.0) | **237 (283 tot)** / 0.215s (**122.0**) | **-52.0 MDL (1.43x)** |
| `D1_gamma_R` | `syzygy_collapse` | 1,821 (837.0) | 37 / 0.031s (17.0) | 42 / 0.001s (17.0) | **42** / 0.027s (**17.0**) | 0.0 (Solved at Step 0) |
| `D2_gamma_skewness_T2` | `irreducible_invariant` | 289 (133.0) | 89 / 0.006s (40.0) | 88 / 0.000s (40.0) | **86** / 0.065s (**38.0**) | **-2.0 MDL (1.05x)** |
| `D3_weibull_R` | `syzygy_collapse` | 3,717 (1794.0) | 9 / 0.066s (7.0) | 11 / 0.001s (7.0) | **11** / 0.011s (**7.0**) | 0.0 (Solved at Step 0) |
| `D4_dirichlet3_R` | `irreducible_invariant` | 152,361 (66409.0) | 374 / 2.911s (112.0) | 366 / 0.008s (110.0) | **270** / 0.175s (**86.0**) | **-24.0 MDL (1.28x)** |
| `E1_bivar_normal_4d_R` | `syzygy_collapse` | 76,067 (44845.0) | 2 / 13.416s (2.0) | 2 / 0.004s (2.0) | **2** / 0.004s (**2.0**) | 0.0 (Solved at Step 0) |
| `E2_dirichlet4_R` | `irreducible_invariant` | 1,895,493 (836068.0) | **TIMEOUT (>20s)** (20.00s) | 1,050 / 0.047s (338.0) | **520 (625 tot)** / 0.511s (**197.5**) | **-140.5 MDL (1.71x)** |

## 2. Full Comparison vs `sympy.simplify()` and Pre-Upgrade `Old Pure Sim`

| Benchmark | Raw Chars (MDL) | `sympy.simplify` Chars / Time (MDL) | Old Pure `Sim` Chars / Time (MDL) | **Full Native Rust `Sim 2.0`** Chars / Time (MDL) | Max Rel Err |
|---|---:|---:|---:|---:|---:|
| `A1_gaussian_std_R` | 2 (2.0) | 2 / 0.000s (2.0) | 2 / 0.006s (2.0) | **2** / 0.000s (**2.0**) | 0.00e+00 |
| `A2_gaussian_natural_R` | 2,633 (1427.0) | 2 / 0.133s (2.0) | 2 / 0.010s (2.0) | **2** / 0.001s (**2.0**) | 2.61e-49 |
| `A3_gaussian_natural_R_alpha` | 6,019 (3095.0) | 12 / 0.180s (6.0) | 12 / 0.014s (6.0) | **12** / 0.014s (**6.0**) | 2.87e-49 |
| `A4_inv_gaussian_natural_R` | 7,995 (3912.0) | 2 / 0.457s (2.0) | 2 / 0.075s (2.0) | **2** / 0.001s (**2.0**) | 2.94e-50 |
| `A5_inv_gaussian_natural_R_alpha` | 13,943 (6499.0) | 12 / 0.587s (6.0) | 12 / 0.099s (6.0) | **12** / 0.015s (**6.0**) | 5.37e-50 |
| `A6_inv_gaussian_skewness_T2` | 773 (391.0) | 28 / 0.051s (12.0) | 22 / 0.025s (10.0) | **22** / 0.031s (**10.0**) | 0.00e+00 |
| `B1_bivar_normal_3d_R` | 491,227 (262382.0) | **TIMEOUT (>20s)** (20.00s) | 2,964 / 0.921s (1641.0) | **2** / 0.016s (**2.0**) | 4.94e-50 |
| `B2_bivar_normal_3d_Ricci_form` | 446,228 (236953.0) | **TIMEOUT (>20s)** (20.00s) | 9,481 / 1.898s (5033.0) | **55 (69 tot)** / 0.079s (**34.5**) | 4.53e-50 |
| `C1_beta_R` | 6,280 (2843.0) | 158 / 2.057s (61.0) | 2,550 / 0.266s (926.0) | **87** / 0.056s (**29.0**) | 1.30e-49 |
| `C2_beta_skewness_T2` | 1,057 (495.0) | 533 / 0.146s (243.0) | 292 / 0.043s (131.5) | **170 (196 tot)** / 0.127s (**89.0**) | 4.75e-49 |
| `C3_beta_pair_R_T2` | 7,345 (3352.0) | 699 / 0.576s (307.0) | 3,079 / 0.240s (1133.0) | **237 (283 tot)** / 0.215s (**122.0**) | 3.17e-49 |
| `D1_gamma_R` | 1,821 (837.0) | 53 / 0.102s (21.0) | 42 / 0.016s (17.0) | **42** / 0.027s (**17.0**) | 5.69e-49 |
| `D2_gamma_skewness_T2` | 289 (133.0) | 89 / 0.028s (40.0) | 86 / 0.021s (38.0) | **86** / 0.065s (**38.0**) | 6.96e-50 |
| `D3_weibull_R` | 3,717 (1794.0) | 9 / 0.155s (7.0) | 11 / 0.012s (7.0) | **11** / 0.011s (**7.0**) | 0.00e+00 |
| `D4_dirichlet3_R` | 152,361 (66409.0) | 587 / 5.720s (195.0) | 52,459 / 3.409s (17387.0) | **270** / 0.175s (**86.0**) | 7.15e-50 |
| `E1_bivar_normal_4d_R` | 76,067 (44845.0) | 2 / 1.965s (2.0) | N/A (New 4D) | **2** / 0.004s (**2.0**) | 0.00e+00 |
| `E2_dirichlet4_R` | 1,895,493 (836068.0) | **TIMEOUT (>20s)** (20.00s) | N/A (New 4D) | **520 (625 tot)** / 0.511s (**197.5**) | 5.14e-50 |

## 3. Discovered Formulas & Invented Auxiliary Coordinates

### `A1_gaussian_std_R` — 2D Gaussian (mu, sigma) standard coords — Scalar Curvature R
- **Note**: Constant hyperbolic curvature R = -1 (K = -1/2).
- **`sympy.simplify()`** (`0.000s`, len `2`, MDL `2.0`): `-1`
- **(1) `SymPy cancel()+factor()`** (`0.000s`, len `2`, MDL `2.0`): `-1`
- **(2) `poly.rs` GCD/Sqf Only (`steps=0`)** (`0.000s`, len `2`, MDL `2.0`): `-1`
- **(3) Full Native Rust `Sim 2.0`** (`0.000s`, body len `2`, total len `2`, MDL `2.0`): `-1`

### `A2_gaussian_natural_R` — 2D Gaussian natural coords (t1, t2) — Scalar Curvature R
- **Note**: Non-diagonal natural-coord Hessian collapses from 2,633 chars to R = -1 via deterministic poly.rs GCD.
- **`sympy.simplify()`** (`0.133s`, len `2`, MDL `2.0`): `-1`
- **(1) `SymPy cancel()+factor()`** (`0.047s`, len `2`, MDL `2.0`): `-1`
- **(2) `poly.rs` GCD/Sqf Only (`steps=0`)** (`0.001s`, len `2`, MDL `2.0`): `-1`
- **(3) Full Native Rust `Sim 2.0`** (`0.001s`, body len `2`, total len `2`, MDL `2.0`): `-1`

### `A3_gaussian_natural_R_alpha` — 2D Gaussian natural coords (t1, t2) — Amari-Chentsov alpha-Curvature R^(alpha)
- **Note**: Collapses from 6,019 chars to -1 + alpha^2 at Step 0 via poly.rs GCD (note SymPy factor() expands to (alpha-1)*(alpha+1)).
- **`sympy.simplify()`** (`0.180s`, len `12`, MDL `6.0`): `alpha**2 - 1`
- **(1) `SymPy cancel()+factor()`** (`0.103s`, len `23`, MDL `11.0`): `(alpha - 1)*(alpha + 1)`
- **(2) `poly.rs` GCD/Sqf Only (`steps=0`)** (`0.001s`, len `12`, MDL `6.0`): `-1 + alpha^2`
- **(3) Full Native Rust `Sim 2.0`** (`0.014s`, body len `12`, total len `12`, MDL `6.0`): `-1 + alpha^2`

### `A4_inv_gaussian_natural_R` — 2D Inverse-Gaussian natural coords (u1, u2) — Scalar Curvature R
- **Note**: 7,995-char radical Hessian collapses to R = -1 in 1ms via poly.rs half-integer radical lifting.
- **`sympy.simplify()`** (`0.457s`, len `2`, MDL `2.0`): `-1`
- **(1) `SymPy cancel()+factor()`** (`0.487s`, len `2`, MDL `2.0`): `-1`
- **(2) `poly.rs` GCD/Sqf Only (`steps=0`)** (`0.001s`, len `2`, MDL `2.0`): `-1`
- **(3) Full Native Rust `Sim 2.0`** (`0.001s`, body len `2`, total len `2`, MDL `2.0`): `-1`

### `A5_inv_gaussian_natural_R_alpha` — 2D Inverse-Gaussian natural coords (u1, u2) — alpha-Curvature R^(alpha)
- **Note**: 13,943-char radical expression collapses to -1 + alpha^2 via poly.rs radical-polynomial GCD.
- **`sympy.simplify()`** (`0.587s`, len `12`, MDL `6.0`): `alpha**2 - 1`
- **(1) `SymPy cancel()+factor()`** (`1.062s`, len `23`, MDL `11.0`): `(alpha - 1)*(alpha + 1)`
- **(2) `poly.rs` GCD/Sqf Only (`steps=0`)** (`0.001s`, len `12`, MDL `6.0`): `-1 + alpha^2`
- **(3) Full Native Rust `Sim 2.0`** (`0.015s`, body len `12`, total len `12`, MDL `6.0`): `-1 + alpha^2`

### `A6_inv_gaussian_skewness_T2` — 2D Inverse-Gaussian natural coords (u1, u2) — Skewness Norm ||T||^2
- **Note**: poly.rs reduces fraction to MDL 17.0; Parallel Tempering Laurent split + radical merge reaches MDL 10.0.
- **`sympy.simplify()`** (`0.051s`, len `28`, MDL `12.0`): `14 + 9/(2*sqrt(u1)*sqrt(u2))`
- **(1) `SymPy cancel()+factor()`** (`0.051s`, len `72`, MDL `42.0`): `(28*u1**(57/2)*u2**(107/2) + 9*u1**28*u2**53)/(2*u1**(57/2)*u2**(107/2))`
- **(2) `poly.rs` GCD/Sqf Only (`steps=0`)** (`0.000s`, len `52`, MDL `20.0`): `(1/2)*(9 + sqrt(u1)*sqrt(u2)*28)/(sqrt(u2)*sqrt(u1))`
- **(3) Full Native Rust `Sim 2.0`** (`0.031s`, body len `22`, total len `22`, MDL `10.0`): `14 + (9/2)/sqrt(u1*u2)`

### `B1_bivar_normal_3d_R` — 3D Correlated Bivariate Normal (s1, s2, rho) — Scalar Curvature R
- **Note**: 491,227-char 3D Riemann contraction collapses at Step 0 in poly.rs to R = -2.
- **`sympy.simplify()`**: `TIMEOUT (>20s)`
- **(1) `SymPy cancel()+factor()`**: `TIMEOUT (>20s)`
- **(2) `poly.rs` GCD/Sqf Only (`steps=0`)** (`0.018s`, len `2`, MDL `2.0`): `-2`
- **(3) Full Native Rust `Sim 2.0`** (`0.016s`, body len `2`, total len `2`, MDL `2.0`): `-2`

### `B2_bivar_normal_3d_Ricci_form` — 3D Correlated Bivariate Normal (s1, s2, rho) — Ricci Quadratic Form Q_Ric
- **Note**: poly.rs alone stops at single-fraction MDL 79.0; Full Sim 2.0 Laurent-splits & invents a1 := -1 + rho^2 to reach MDL 34.5.
- **`sympy.simplify()`**: `TIMEOUT (>20s)`
- **(1) `SymPy cancel()+factor()`**: `TIMEOUT (>20s)`
- **(2) `poly.rs` GCD/Sqf Only (`steps=0`)** (`0.016s`, len `160`, MDL `81.0`): `-s1^(-2)*s2^(-2)*(drho^2*s1^2*s2^2 - rho^2*s1^2*ds2^2 + 2*rho^2*s1*s2*ds1*ds2 - rho^2*s2^2*ds1^2 + s1^2*ds2^2 + s1*s2*ds1*ds2*-2 + s2^2*ds1^2)*(-1 + rho^2)^(-2)`
- **(3) Full Native Rust `Sim 2.0`** (`0.079s`, body len `55`, total len `69`, MDL `34.5`): `s1^(-2)*s2^(-2)*(s1*ds2 - s2*ds1)^2/a1 - drho^2*a1^(-2)` where `{'a1': '-1 + rho^2'}`

### `C1_beta_R` — 2D Beta(alpha, beta) in 9 polygamma symbols — Scalar Curvature R
- **Note**: Pentagammas cancel and sqf factors det(g)^(-2) to MDL 29.0; PT compresses further under Universal bit-MDL.
- **`sympy.simplify()`** (`2.057s`, len `158`, MDL `61.0`): `(p1a*p2ab*p2b - p1ab*p2a*p2b + p1b*p2a*p2ab)/(2*(p1a**2*p1ab**2 - 2*p1a**2*p1ab*p1b + p1a**2*p1b**2 + 2*p1a*p1ab**2*p1b - 2*p1a*p1ab*p1b**2 + p1ab**2*p1b**2))`
- **(1) `SymPy cancel()+factor()`**: `TIMEOUT (>20s)`
- **(2) `poly.rs` GCD/Sqf Only (`steps=0`)** (`0.001s`, len `88`, MDL `30.0`): `(-1/2)*(p1ab*p2a*p2b - p2a*p2ab*p1b - p2ab*p1a*p2b)*(p1ab*p1b + p1ab*p1a - p1b*p1a)^(-2)`
- **(3) Full Native Rust `Sim 2.0`** (`0.056s`, body len `87`, total len `87`, MDL `29.0`): `(1/2)*(p1ab*p1b + p1ab*p1a - p1b*p1a)^(-2)*(p2a*p2ab*p1b + p2ab*p1a*p2b - p1ab*p2a*p2b)`
- **Full Native Rust `Sim 2.0` (`RissanenUniversalLoss`)** (`0.054s`, `92.1905` bits): `(1/2)*(p1ab*(p1b + p1a) - p1b*p1a)^(-2)*(p2a*p2ab*p1b + p2ab*p1a*p2b - p1ab*p2a*p2b)`

### `C2_beta_skewness_T2` — 2D Beta(alpha, beta) in 9 polygamma symbols — Amari-Chentsov Skewness Norm ||T||^2
- **Note**: SymPy cancel+factor & poly.rs stop at 16-term irreducible numerator (MDL 150.0); PT + Two-Part MDL reaches MDL 89.0.
- **`sympy.simplify()`** (`0.146s`, len `533`, MDL `243.0`): `(-6*p1ab**3*p2ab**2 + 2*p1ab**3*(p2a - p2ab)*(p2ab - p2b) + 6*p1ab**2*p2ab**2*(-p1a + p1ab) + 6*p1ab**2*p2ab**2*(p1ab - p1b) - 6*p1ab**2*p2ab*(p1a - p1ab)*(p2ab - p2b) - 6*p1ab**2*p2ab*(p1ab - p1b)*(p2a - p2ab) + 12*p...`
- **(1) `SymPy cancel()+factor()`** (`0.028s`, len `333`, MDL `141.0`): `-(p1a**3*p2ab**2 - 2*p1a**3*p2ab*p2b + p1a**3*p2b**2 - 3*p1a**2*p1ab*p2b**2 + 3*p1a**2*p1b*p2ab**2 + 3*p1a*p1ab**2*p2b**2 + 3*p1a*p1b**2*p2ab**2 - p1ab**3*p2a**2 + 2*p1ab**3*p2a*p2b - p1ab**3*p2b**2 + 3*p1ab**2*p1b*p2...`
- **(2) `poly.rs` GCD/Sqf Only (`steps=0`)** (`0.001s`, len `312`, MDL `141.0`): `(p1ab^3*p2a^2 + p1ab^3*p2a*p2b*-2 + p1ab^3*p2b^2 + p1ab^2*p1a*-3*p2b^2 + p1ab^2*p1b*-3*p2a^2 + 3*p1ab*p2b^2*p1a^2 + 3*p1ab*p2a^2*p1b^2 - p2ab^2*p1a^3 + p2ab^2*p1b*-3*p1a^2 + p2ab^2*p1a*-3*p1b^2 - p2ab^2*p1b^3 + 2*p2ab...`
- **(3) Full Native Rust `Sim 2.0`** (`0.127s`, body len `170`, total len `196`, MDL `89.0`): `(p1a*p1b - p1ab*a1)^(-3)*(p2b*p1a^3*(p2b + p2ab*-2) + p2a*p1b^3*(p2a + p2ab*-2) + p2ab^2*a1^3 + p1ab*(3*p1b*(p1ab - p1b)*p2a^2 + p1a*(p1a - p1ab)*-3*p2b^2 - p1ab^2*a2^2))` where `{'a1': 'p1a + p1b', 'a2': 'p2a - p2b'}`
- **Full Native Rust `Sim 2.0` (`RissanenUniversalLoss`)** (`0.125s`, `266.5499` bits): `-(p1a*p1b - p1ab*(p1a + p1b))^(-3)*(p1ab^3*(p2a - p2b)^2 + p2ab*(2*p2b*p1a^3 + 2*p2a*p1b^3 - p2ab*(p1a + p1b)^3) - p1b*p2a^2*(p1b^2 + 3*p1ab*(p1ab - p1b)) - p1a*p2b^2*(p1a^2 + 3*p1ab*(p1ab - p1a)))`

### `C3_beta_pair_R_T2` — 2D Beta(alpha, beta) — Joint Curvature-Skewness Pair pair(R, ||T||^2)
- **Note**: SymPy cancel+factor & poly.rs stop at MDL 182.0; PT + Two-Part MDL invents a1 := -det(g) & a2 := p1a+p1b to reach MDL 114.0.
- **`sympy.simplify()`** (`0.576s`, len `699`, MDL `307.0`): `pair((p1a*p2ab*p2b - p1ab*p2a*p2b + p1b*p2a*p2ab)/(2*(p1a**2*p1ab**2 - 2*p1a**2*p1ab*p1b + p1a**2*p1b**2 + 2*p1a*p1ab**2*p1b - 2*p1a*p1ab*p1b**2 + p1ab**2*p1b**2)), (-6*p1ab**3*p2ab**2 + 2*p1ab**3*(p2a - p2ab)*(p2ab -...`
- **(1) `SymPy cancel()+factor()`**: `TIMEOUT (>20s)`
- **(2) `poly.rs` GCD/Sqf Only (`steps=0`)** (`0.002s`, len `408`, MDL `174.0`): `pair((-1/2)*(p1ab*p2a*p2b - p2a*p2ab*p1b - p2ab*p1a*p2b)*(p1ab*p1b + p1ab*p1a - p1b*p1a)^(-2), (p1ab^3*p2a^2 + p2a*p2b*p1ab^3*-2 + p1ab^3*p2b^2 + p1b*p1ab^2*-3*p2a^2 + p1ab^2*p1a*-3*p2b^2 + 3*p1ab*p2a^2*p1b^2 + 3*p1ab...`
- **(3) Full Native Rust `Sim 2.0`** (`0.215s`, body len `237`, total len `283`, MDL `122.0`): `pair((-1/2)*(p1ab*p2a*p2b - p2ab*(p1a*p2b + p2a*p1b))*a1^(-2), -a1^(-3)*(p1ab^2*(3*p1b*p2a^2 + 3*p1a*p2b^2 - p1ab*(p2a - p2b)^2) + p2a^2*p1b^2*(p1b + p1ab*-3) + p2b^2*p1a^2*(p1a + p1ab*-3) - p2ab*(2*p2a*p1b^3 + 2*p2b*p1a^3 - p2ab*a2^3)))` where `{'a1': 'p1ab*p1b + p1ab*p1a - p1b*p1a', 'a2': 'p1b + p1a'}`
- **Full Native Rust `Sim 2.0` (`RissanenUniversalLoss`)** (`0.151s`, `334.2106` bits): `pair((1/2)*(p2a*p2ab*p1b + p2ab*p1a*p2b - p1ab*p2a*p2b)*a1^(-2), -(p2ab^2*(p1b + p1a)^3 - p1ab^3*(p2a - p2b)^2 + p2a*p1b*(p1b^2*(p2a + p2ab*-2) + 3*p1ab*p2a*(p1ab - p1b)) + p1a*p2b*(p1a^2*(p2b + p2ab*-2) + 3*p1ab*p2b*(p1ab - p1a)))*a1^(-3))` where `{'a1': 'p1ab*(p1b + p1a) - p1b*p1a'}`

### `D1_gamma_R` — 2D Gamma(alpha, beta) — Scalar Curvature R
- **Note**: Rate beta and pentagamma p3 cancel; sqf factors (-1 + alpha*p1)^(-2) to MDL 17.0.
- **`sympy.simplify()`** (`0.102s`, len `53`, MDL `21.0`): `(alpha*p2 + p1)/(2*(alpha**2*p1**2 - 2*alpha*p1 + 1))`
- **(1) `SymPy cancel()+factor()`** (`0.031s`, len `37`, MDL `17.0`): `(alpha*p2 + p1)/(2*(alpha*p1 - 1)**2)`
- **(2) `poly.rs` GCD/Sqf Only (`steps=0`)** (`0.001s`, len `42`, MDL `17.0`): `(1/2)*(p1 + alpha*p2)*(-1 + alpha*p1)^(-2)`
- **(3) Full Native Rust `Sim 2.0`** (`0.027s`, body len `42`, total len `42`, MDL `17.0`): `(1/2)*(p1 + alpha*p2)*(-1 + alpha*p1)^(-2)`

### `D2_gamma_skewness_T2` — 2D Gamma(alpha, beta) — Amari-Chentsov Skewness Norm ||T||^2
- **Note**: poly.rs & SymPy cancel+factor stop at MDL 40.0; PT Horner/partial-sum factoring reaches MDL 38.0.
- **`sympy.simplify()`** (`0.028s`, len `89`, MDL `40.0`): `(alpha**3*p2**2 + 4*alpha**2*p1**3 - 9*alpha*p1**2 + 2*alpha*p2 + 6*p1)/(alpha*p1 - 1)**3`
- **(1) `SymPy cancel()+factor()`** (`0.006s`, len `89`, MDL `40.0`): `(alpha**3*p2**2 + 4*alpha**2*p1**3 - 9*alpha*p1**2 + 2*alpha*p2 + 6*p1)/(alpha*p1 - 1)**3`
- **(2) `poly.rs` GCD/Sqf Only (`steps=0`)** (`0.000s`, len `88`, MDL `40.0`): `(alpha^3*p2^2 + 6*p1 + 4*alpha^2*p1^3 + 2*alpha*p2 + alpha*p1^2*-9)*(-1 + alpha*p1)^(-3)`
- **(3) Full Native Rust `Sim 2.0`** (`0.065s`, body len `86`, total len `86`, MDL `38.0`): `(-1 + alpha*p1)^(-3)*(alpha^3*p2^2 + 2*alpha*p2 + p1*(6 + alpha*p1*(-9 + alpha*p1*4)))`

### `D3_weibull_R` — 2D Weibull(k, lam) with Euler-Mascheroni gamma_euler — Scalar Curvature R
- **Note**: All gamma_euler, k, and lam cancel at Step 0 via poly.rs GCD to exact constant -12*pi^(-2).
- **`sympy.simplify()`** (`0.155s`, len `9`, MDL `7.0`): `-12/pi**2`
- **(1) `SymPy cancel()+factor()`** (`0.066s`, len `9`, MDL `7.0`): `-12/pi**2`
- **(2) `poly.rs` GCD/Sqf Only (`steps=0`)** (`0.001s`, len `11`, MDL `7.0`): `-12*pi^(-2)`
- **(3) Full Native Rust `Sim 2.0`** (`0.011s`, body len `11`, total len `11`, MDL `7.0`): `-12*pi^(-2)`

### `D4_dirichlet3_R` — 3D Dirichlet-3(alpha1, alpha2, alpha3) in 12 polygamma symbols — Scalar Curvature R
- **Note**: SymPy cancel+factor & poly.rs stop at 24-term irreducible numerator (MDL 150.0); PT Horner/_psf reaches MDL 86.0.
- **`sympy.simplify()`** (`5.720s`, len `587`, MDL `195.0`): `(p1_1**2*p1_2*p2_3*p2_s + p1_1**2*p1_3*p2_2*p2_s - p1_1**2*p1_s*p2_2*p2_3 + p1_1*p1_2**2*p2_3*p2_s + p1_1*p1_3**2*p2_2*p2_s + p1_1*p1_s**2*p2_2*p2_3 + p1_2**2*p1_3*p2_1*p2_s - p1_2**2*p1_s*p2_1*p2_3 + p1_2*p1_3**2*p2_...`
- **(1) `SymPy cancel()+factor()`** (`2.911s`, len `374`, MDL `112.0`): `(p1_1**2*p1_2*p2_3*p2_s + p1_1**2*p1_3*p2_2*p2_s - p1_1**2*p1_s*p2_2*p2_3 + p1_1*p1_2**2*p2_3*p2_s + p1_1*p1_3**2*p2_2*p2_s + p1_1*p1_s**2*p2_2*p2_3 + p1_2**2*p1_3*p2_1*p2_s - p1_2**2*p1_s*p2_1*p2_3 + p1_2*p1_3**2*p2_...`
- **(2) `poly.rs` GCD/Sqf Only (`steps=0`)** (`0.008s`, len `366`, MDL `110.0`): `(1/2)*(p1_s^2*p1_1*p2_3*p2_2 + p1_s^2*p1_2*p2_1*p2_3 + p1_s^2*p2_1*p1_3*p2_2 - p1_s*p2_3*p2_2*p1_1^2 - p1_s*p2_1*p2_3*p1_2^2 - p1_s*p2_1*p2_2*p1_3^2 + p1_2*p2_s*p2_3*p1_1^2 + p2_s*p1_3*p2_2*p1_1^2 + p1_1*p2_s*p2_3*p1_...`
- **(3) Full Native Rust `Sim 2.0`** (`0.175s`, body len `270`, total len `270`, MDL `86.0`): `(1/2)*(p1_1*p1_2*p1_3 - p1_s*(p1_2*p1_3 + p1_1*p1_3 + p1_1*p1_2))^(-2)*(p1_2*(p1_1*p2_s*p2_3*(p1_1 + p1_2) + p1_s*p2_1*p2_3*(p1_s - p1_2) + p2_1*p2_s*p1_3*(p1_2 + p1_3)) + p1_1*p2_s*p1_3*p2_2*(p1_1 + p1_3) + p1_s*p2_2*(p2_1*p1_3*(p1_s - p1_3) + p1_1*p2_3*(p1_s - p1_1)))`

### `E1_bivar_normal_4d_R` — 4D Correlated Bivariate Normal (mu1, mu2, s, rho) — Scalar Curvature R
- **Note**: 4D 256-component Riemann contraction collapses at Step 0 in poly.rs (4ms) to exact constant R = -2.
- **`sympy.simplify()`** (`1.965s`, len `2`, MDL `2.0`): `-2`
- **(1) `SymPy cancel()+factor()`** (`13.416s`, len `2`, MDL `2.0`): `-2`
- **(2) `poly.rs` GCD/Sqf Only (`steps=0`)** (`0.004s`, len `2`, MDL `2.0`): `-2`
- **(3) Full Native Rust `Sim 2.0`** (`0.004s`, body len `2`, total len `2`, MDL `2.0`): `-2`
- **Full Native Rust `Sim 2.0` (`RissanenUniversalLoss`)** (`0.004s`, `4.0` bits): `-2`

### `E2_dirichlet4_R` — 4D Dirichlet-4(alpha1..alpha4) in 15 polygamma symbols — Scalar Curvature R
- **Note**: 1.90M-char 4D curvature: poly.rs (steps=0) cancels 5 pentagammas to 80-term numerator (MDL 586.0); PT + Two-Part MDL compresses ~3x to MDL 197.5.
- **`sympy.simplify()`**: `TIMEOUT (>20s)`
- **(1) `SymPy cancel()+factor()`**: `TIMEOUT (>20s)`
- **(2) `poly.rs` GCD/Sqf Only (`steps=0`)** (`0.047s`, len `1050`, MDL `338.0`): `(1/2)*(p1_s^2*p1_1*p2_4*p2_2*p1_3^2 + p1_s^2*p2_1*p1_4*p2_2*p1_3^2 + p1_s^2*p2_1*p1_2*p2_4*p1_3^2 + p1_s^2*p1_3*p2_4*p2_2*p1_1^2 + p1_s^2*p1_3*p2_1*p2_2*p1_4^2 + p1_s^2*p1_3*p2_1*p2_4*p1_2^2 + p1_s^2*p1_4*p2_3*p2_2*p1...`
- **(3) Full Native Rust `Sim 2.0`** (`0.511s`, body len `520`, total len `625`, MDL `197.5`): `(1/2)*(p1_3*p1_1*p1_2*p1_4 - p1_s*(p1_3*p1_1*p1_4 + p1_3*p1_1*p1_2 + p1_3*p1_2*p1_4 + p1_1*p1_2*p1_4))^(-2)*(p2_s*(p1_1*p1_2*p1_4*p2_3*(p1_1*p1_4 + p1_1*p1_2 + p1_2*p1_4) + p1_3*(a1 + a2 + p1_3*(p2_1*p1_2*p1_4*a3 + p1_1*p1_2*p2_4*a4 + p1_1*p1_4*p2_2*a5))) - p1_s*(p1_3^2*(p2_4*p2_2*p1_1^2 + p2_1*p2_2*p1_4^2 + p2_1*p2_4*p1_2^2) + p2_3*(a1 + a2) - p1_s*(p1_3*p1_1*p2_4*p2_2*(p1_3 + p1_1) + p1_3*p2_1*(p1_2*p2_4*(p1_3 + p1_2) + p1_4*p2_2*(p1_3 + p1_4)) + p2_1*p1_2*p1_4*p2_3*a3 + p1_1*p2_3*(p1_2*p2_4*a4 + p1_4*p2_2*a5))))` where `{'a1': 'p1_1^2*(p2_2*p1_4^2 + p2_4*p1_2^2)', 'a2': 'p2_1*p1_4^2*p1_2^2', 'a3': 'p1_2 + p1_4', 'a4': 'p1_1 + p1_2', 'a5': 'p1_1 + p1_4'}`
- **Full Native Rust `Sim 2.0` (`RissanenUniversalLoss`)** (`0.241s`, `560.1228` bits): `(-1/2)*(p1_3*p1_1*p1_2*p1_4 - p1_s*(p1_1*p1_2*p1_4 + p1_3*a3))^(-2)*(p1_s*(p2_3*(p2_1*p1_4^2*p1_2^2 - p1_s*a1 + p1_1^2*a2) - p1_3*(p1_s*(p2_1*(p2_2*p1_4^2 + p2_4*p1_2^2 + p1_3*(p1_4*p2_2 + p1_2*p2_4)) + p1_1*p2_4*p2_2*(p1_3 + p1_1)) - p1_3*(p2_4*p2_2*p1_1^2 + p2_1*a2))) - p2_s*(p1_3*(p2_1*p1_4^2*p1_2^2 + p1_3*a1 + p1_1^2*a2) + p1_1*p1_2*p1_4*p2_3*a3))` where `{'a1': 'p1_1*(p2_2*p1_4^2 + p2_4*p1_2^2 + p1_1*(p1_4*p2_2 + p1_2*p2_4)) + p2_1*p1_2*p1_4*(p1_2 + p1_4)', 'a2': 'p2_2*p1_4^2 + p2_4*p1_2^2', 'a3': 'p1_2*p1_4 + p1_1*(p1_2 + p1_4)'}`
