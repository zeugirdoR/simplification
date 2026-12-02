# Experiment 3: Blind Discovery in Information Geometry

All Fisher-Rao / Amari-Chentsov curvature invariants computed from raw unsimplified partial derivatives, explicit Cramer-adjugate matrix inverses `g^{ij}`, Christoffel symbols, and Riemann contractions without intermediate `sympy.simplify()`. Every simplified formula and Two-Part MDL dictionary program is verified numerically at 8 random parameter points in 50-digit arbitrary precision (`max_err < 1e-45 << 1e-11`).

## Summary Comparison Table

| Benchmark | Raw Plain / LaTeX (MDL) | `sympy.simplify` Plain / Time (MDL) | Pure `Sim` Plain / Time (MDL) | Hybrid `Sim 2.0 + MDL` Plain (w/ Dict) / Time (MDL) | Max Num Err |
|---|---:|---:|---:|---:|---:|
| `A1_gaussian_std_R` | 2 / 2 (2.0) | 2 / 0.000s (2.0) | 2 / 0.006s (2.0) | **2** / 0.023s (**2.0**) | 0.00e+00 |
| `A2_gaussian_natural_R` | 2,633 / 5,386 (1427.0) | 2 / 0.118s (2.0) | 2 / 0.010s (2.0) | **2** / 0.038s (**2.0**) | 2.61e-49 |
| `A3_gaussian_natural_R_alpha` | 6,019 / 12,407 (3095.0) | 12 / 0.182s (6.0) | 12 / 0.014s (6.0) | **12** / 0.114s (**6.0**) | 2.87e-49 |
| `A4_inv_gaussian_natural_R` | 7,995 / 16,667 (3912.0) | 2 / 0.482s (2.0) | 2 / 0.075s (2.0) | **2** / 0.107s (**2.0**) | 2.94e-50 |
| `A5_inv_gaussian_natural_R_alpha` | 13,943 / 28,415 (6499.0) | 12 / 0.589s (6.0) | 12 / 0.099s (6.0) | **12** / 0.205s (**6.0**) | 5.37e-50 |
| `A6_inv_gaussian_skewness_T2` | 773 / 1,639 (391.0) | 28 / 0.049s (12.0) | 22 / 0.025s (10.0) | **22** / 0.090s (**10.0**) | 0.00e+00 |
| `B1_bivar_normal_3d_R` | 491,227 / 980,229 (262382.0) | **TIMEOUT (>20s)** (20.00s) | 2,964 / 0.921s (1641.0) | **2** / 4.992s (**2.0**) | 4.94e-50 |
| `B2_bivar_normal_3d_Ricci_form` | 446,228 / 890,109 (236953.0) | **TIMEOUT (>20s)** (20.00s) | 9,481 / 1.898s (5033.0) | **56** (70 tot) / 16.093s (**34.5**) | 4.53e-50 |
| `C1_beta_R` | 6,280 / 11,899 (2843.0) | 158 / 2.068s (61.0) | 2,550 / 0.266s (926.0) | **87** / 0.716s (**29.0**) | 1.30e-49 |
| `C2_beta_skewness_T2` | 1,057 / 1,915 (495.0) | 533 / 0.147s (243.0) | 292 / 0.043s (131.5) | **240** / 0.373s (**106.0**) | 2.01e-49 |
| `C3_beta_pair_R_T2` | 7,345 / 13,850 (3352.0) | 699 / 0.571s (307.0) | 3,079 / 0.240s (1133.0) | **280** (311 tot) / 0.890s (**134.5**) | 1.07e-48 |
| `D1_gamma_R` | 1,821 / 3,513 (837.0) | 53 / 0.100s (21.0) | 42 / 0.016s (17.0) | **42** / 0.068s (**17.0**) | 5.69e-49 |
| `D2_gamma_skewness_T2` | 289 / 533 (133.0) | 89 / 0.028s (40.0) | 86 / 0.021s (38.0) | **86** / 0.147s (**38.0**) | 6.94e-50 |
| `D3_weibull_R` | 3,717 / 7,065 (1794.0) | 9 / 0.154s (7.0) | 11 / 0.012s (7.0) | **11** / 0.050s (**7.0**) | 0.00e+00 |
| `D4_dirichlet3_R` | 152,361 / 327,123 (66409.0) | 587 / 5.431s (195.0) | 52,459 / 3.409s (17387.0) | **276** / 14.797s (**93.0**) | 7.15e-50 |

## Discovered Formulas & Auxiliary Coordinates

### `A1_gaussian_std_R` — 2D Gaussian (mu, sigma) standard coords — Scalar Curvature R
- **Note**: Constant hyperbolic curvature R = -1 (K = -1/2).
- **`sympy.simplify()`** (`0.000s`, len `2`): `-1`
- **Pure `sim_rs.Sim`** (`0.006s`, len `2`, MDL `2.0`): `-1`
- **Hybrid `Sim 2.0 + Two-Part MDL`** (`0.023s`, body len `2`, total len `2`, MDL `2.0`): `-1`

### `A2_gaussian_natural_R` — 2D Gaussian natural coords (t1, t2) — Scalar Curvature R
- **Note**: Non-diagonal natural-coord Hessian collapses from 2,633 chars to R = -1.
- **`sympy.simplify()`** (`0.118s`, len `2`): `-1`
- **Pure `sim_rs.Sim`** (`0.010s`, len `2`, MDL `2.0`): `-1`
- **Hybrid `Sim 2.0 + Two-Part MDL`** (`0.038s`, body len `2`, total len `2`, MDL `2.0`): `-1`

### `A3_gaussian_natural_R_alpha` — 2D Gaussian natural coords (t1, t2) — Amari-Chentsov alpha-Curvature R^(alpha)
- **Note**: Collapses from 6,019 chars to alpha^2 - 1 (vanishing at dual-flat alpha = +-1).
- **`sympy.simplify()`** (`0.182s`, len `12`): `alpha**2 - 1`
- **Pure `sim_rs.Sim`** (`0.014s`, len `12`, MDL `6.0`): `-1 + alpha^2`
- **Hybrid `Sim 2.0 + Two-Part MDL`** (`0.114s`, body len `12`, total len `12`, MDL `6.0`): `-1 + alpha^2`

### `A4_inv_gaussian_natural_R` — 2D Inverse-Gaussian natural coords (u1, u2) — Scalar Curvature R
- **Note**: 7,995-char nested radical Hessian expression collapses to R = -1.
- **`sympy.simplify()`** (`0.482s`, len `2`): `-1`
- **Pure `sim_rs.Sim`** (`0.075s`, len `2`, MDL `2.0`): `-1`
- **Hybrid `Sim 2.0 + Two-Part MDL`** (`0.107s`, body len `2`, total len `2`, MDL `2.0`): `-1`

### `A5_inv_gaussian_natural_R_alpha` — 2D Inverse-Gaussian natural coords (u1, u2) — alpha-Curvature R^(alpha)
- **Note**: 13,943-char radical expression collapses to alpha^2 - 1.
- **`sympy.simplify()`** (`0.589s`, len `12`): `alpha**2 - 1`
- **Pure `sim_rs.Sim`** (`0.099s`, len `12`, MDL `6.0`): `-1 + alpha^2`
- **Hybrid `Sim 2.0 + Two-Part MDL`** (`0.205s`, body len `12`, total len `12`, MDL `6.0`): `-1 + alpha^2`

### `A6_inv_gaussian_skewness_T2` — 2D Inverse-Gaussian natural coords (u1, u2) — Skewness Norm ||T||^2
- **Note**: Non-constant skewness ||T||^2 = 14 + 9/(2*sqrt(u1*u2)) distinguishing IG from Gaussian.
- **`sympy.simplify()`** (`0.049s`, len `28`): `14 + 9/(2*sqrt(u1)*sqrt(u2))`
- **Pure `sim_rs.Sim`** (`0.025s`, len `22`, MDL `10.0`): `(9/2)/sqrt(u1*u2) + 14`
- **Hybrid `Sim 2.0 + Two-Part MDL`** (`0.090s`, body len `22`, total len `22`, MDL `10.0`): `14 + (9/2)/sqrt(u1*u2)`

### `B1_bivar_normal_3d_R` — 3D Correlated Bivariate Normal (s1, s2, rho) — Scalar Curvature R
- **Note**: 353,560-char 3D Riemann contraction collapses to R = -2 (SPD(2) = R x H^2).
- **`sympy.simplify()`**: `TIMEOUT (>20s)`
- **Pure `sim_rs.Sim`** (`0.921s`, len `2964`, MDL `1641.0`): `-(4 + 4*rho^4 + rho^2*-8)^(-3)*(rho^2*32 + rho^4*-176 + rho^6*384 + rho^8*-240*(rho^2 - (-1 + rho)*(1 + rho))^2 + rho^14*(rho^2 - (-1 + rho)*(1 + rho))^2*96 + rho^4*-16*((rho^2 - (-1 + rho)*(1 + rho))^2 - rho^8*(3 + r...` where `{'a1': 'rho^4 + rho*4 + 3*rho^2 - 2 + rho^8 - 3*rho^6 + rho^5*8 - 2*rho^7 + rho^3*-10', 'a2': '-4 + rho^8*20 + rho*8 + rho^3*-40 + rho^10*-16 + 40*rho^9 + rho^7*-80 + rho^2*4*(4 + rho^10 + rho^2*-5 - 2*rho^9 + rho^3*20)', 'a3': '4 + 4*rho^5 + 4*rho^4 + rho^6*-6 + 2*rho^7 + rho^3*-10 + rho*-12 + rho^2*14', 'a4': '2 + 2*rho^4 + rho^7 - 3*rho^6 + rho^2*7 + 2*rho^5 + rho^3*-5 + rho*-6', 'a5': '1 + rho^3 + 3*rho^2 + 3*rho', 'a6': '4 + 4*rho^3 + rho^2*12 + rho*12'}`
- **Hybrid `Sim 2.0 + Two-Part MDL`** (`4.992s`, body len `2`, total len `2`, MDL `2.0`): `-2`

### `B2_bivar_normal_3d_Ricci_form` — 3D Correlated Bivariate Normal (s1, s2, rho) — Ricci Quadratic Form Q_Ric
- **Note**: 318,281-char raw Ricci form where sympy.simplify hangs; Two-Part MDL invents a1 := -1 + rho^2.
- **`sympy.simplify()`**: `TIMEOUT (>20s)`
- **Pure `sim_rs.Sim`** (`1.898s`, len `9481`, MDL `5033.0`): `s1^(-2)*s2^(-2)*(-1 + rho)^(-2)*(1 + rho)^(-2)*(4 + 4*rho^4 + rho^2*-8)^(-2)*(rho^4*s1^2*ds2^2*(1 + rho)*8*a2/(-1 + rho) + rho^2*s1^2*ds2^2*(1 + rho)*24*a2/(-1 + rho) + drho*rho*s2*s1^2*ds2*(1 + rho)*(4 + 2*rho^4 + rh...` where `{'a1': 'rho^2*8 + rho^6*32 + rho^8*-20 + 8*rho^10 - 2*rho^12 + 2*rho^2*(1 + rho^3 + 3*rho^2 + 3*rho)*(4 + 4*rho^4 + 4*rho^5 + 2*rho^7 + rho^6*-6 + rho*-12 + rho^2*14 + rho^3*-10) + rho^4*-26 - (4 + 4*rho^4 + 4*rho^5 + 2*rho^7 + rho^6*-6 + rho*-12 + rho^2*14 + rho^3*-10)*(4 + 4*rho^3 + rho^2*12 + rho*12) + 4*(1 + rho)^2*(rho^4 + rho*4 + 3*rho^2 - 2 + rho^8 - 3*rho^6 - 2*rho^7 + rho^5*8 + rho^3*-10) + rho^2*-2*(1 + rho)^2*(rho^4 + rho*4 + 3*rho^2 - 2 + rho^8 - 3*rho^6 - 2*rho^7 + rho^5*8 + rho^3*-10)', 'a2': '-1 + 2*rho + rho^2*5 - rho^14 + 5*rho^8 + rho^4*-9 + rho^3*-12 + rho^7*-40 + 5*rho^6 + 2*rho^13 + rho^5*30 + rho^9*30 - 12*rho^11 + 5*rho^12 + rho^10*-9', 'a3': 'rho^4 + rho*4 + 3*rho^2 - 2 + rho^8 - 3*rho^6 - 2*rho^7 + rho^5*8 + rho^3*-10', 'a4': '4 + 4*rho^4 + 4*rho^5 + 2*rho^7 + rho^6*-6 + rho*-12 + rho^2*14 + rho^3*-10', 'a5': '1 + rho^4 + rho^2*-2', 'a6': '2 + 2*rho^4 + 2*rho^5 + rho^7 + rho^2*7 - 3*rho^6 + rho^3*-5 + rho*-6'}`
- **Hybrid `Sim 2.0 + Two-Part MDL`** (`16.093s`, body len `56`, total len `70`, MDL `34.5`): `-drho^2*a1^(-2) + (ds2*s1 - ds1*s2)^2*s1^(-2)*s2^(-2)/a1` where `{'a1': '-1 + rho^2'}`

### `C1_beta_R` — 2D Beta(alpha, beta) in 9 polygamma symbols — Scalar Curvature R
- **Note**: Pentagammas (p3*) cancel; sympy.simplify leaves 6-term quartic denominator bloat.
- **`sympy.simplify()`** (`2.068s`, len `158`): `(p1a*p2ab*p2b - p1ab*p2a*p2b + p1b*p2a*p2ab)/(2*(p1a**2*p1ab**2 - 2*p1a**2*p1ab*p1b + p1a**2*p1b**2 + 2*p1a*p1ab**2*p1b - 2*p1a*p1ab*p1b**2 + p1ab**2*p1b**2))`
- **Pure `sim_rs.Sim`** (`0.266s`, len `2550`, MDL `926.0`): `(1/2)*(2*(p1ab - p1b)*(p1ab - p1a) - 2*a2)^(-2)*((p1ab - p1b)*(p1ab - p1a) - a2)^(-3)*((p1ab - p1a)*(p1ab*p2a*p2ab*p1a*8*p1b^4 + p2a*p2ab*-4*p1b^4*a1 + p2a*p2b*-4*p1ab^4*a1 + p2a*p2ab*-4*p1b^4*a2 + p2a*p1a*p2b*-8*p1b^...` where `{'a1': 'p1a^2', 'a2': 'p1ab^2', 'a3': 'p1b^2', 'a4': '2*p2ab*p1b*a1 + p1ab*-2*(p2ab*p1b*p1a - p1ab*p2a*p1b + p2a*p1b*p1a + p2ab*a1) + 2*p2a*p1a*a2', 'a5': 'p1ab^3', 'a6': 'p2ab^2'}`
- **Hybrid `Sim 2.0 + Two-Part MDL`** (`0.716s`, body len `87`, total len `87`, MDL `29.0`): `(1/2)*(p1a*p2ab*p2b - p2b*p1ab*p2a + p2ab*p2a*p1b)*(p1a*p1ab + p1ab*p1b - p1a*p1b)^(-2)`
- **Hybrid `Sim 2.0` (`RissanenUniversalLoss`)** (`0.680s`, `92.1905` bits): `(1/2)*(p1a*p2ab*p2b - p2b*p1ab*p2a + p2ab*p2a*p1b)*(p1a*p1b - p1ab*(p1a + p1b))^(-2)`

### `C2_beta_skewness_T2` — 2D Beta(alpha, beta) in 9 polygamma symbols — Amari-Chentsov Skewness Norm ||T||^2
- **Note**: Pure Sim beats sympy.simplify 3.5x faster (len 292 vs 533); Hybrid Sim compresses MDL 243 -> 106.
- **`sympy.simplify()`** (`0.147s`, len `533`): `(-6*p1ab**3*p2ab**2 + 2*p1ab**3*(p2a - p2ab)*(p2ab - p2b) + 6*p1ab**2*p2ab**2*(-p1a + p1ab) + 6*p1ab**2*p2ab**2*(p1ab - p1b) - 6*p1ab**2*p2ab*(p1a - p1ab)*(p2ab - p2b) - 6*p1ab**2*p2ab*(p1ab - p1b)*(p2a - p2ab) + 12*p...`
- **Pure `sim_rs.Sim`** (`0.043s`, len `292`, MDL `131.5`): `-((p1a - p1ab)*(p1ab - p1b) + a1)^(-3)*(p1a^3*p2b^2 + p2ab*p2b*-2*p1a^3 - p1ab^3*p2a^2 + 3*p1a*p2b^2*a1 - p1ab*p2b*(3*p2b*p1a^2 + (p2b + p2a*-2)*a1) + p1a^3*a2 + p1b^3*a2 + 3*p1b*p1a^2*a2 + p1ab*-3*p2a^2*a3 + p1b*p2a*...` where `{'a1': 'p1ab^2', 'a2': 'p2ab^2', 'a3': 'p1b^2'}`
- **Hybrid `Sim 2.0 + Two-Part MDL`** (`0.373s`, body len `240`, total len `240`, MDL `106.0`): `-(p1a*p1ab + p1ab*p1b - p1a*p1b)^(-3)*(p2ab^2*p1b^3 + (p2ab - p2b)^2*p1a^3 - p2a*(p1ab^3*p2a + 2*p2ab*p1b^3 - p1b*p2a*(p1b^2 + 3*p1ab*(p1ab - p1b))) - p2b*p1ab^3*(p2b + p2a*-2) + 3*p1a*p1b*p2ab^2*(p1a + p1b) + 3*p1a*p1ab*p2b^2*(p1ab - p1a))`
- **Hybrid `Sim 2.0` (`RissanenUniversalLoss`)** (`0.371s`, `338.0195` bits): `((p1a - p1ab)*p1b - p1ab*p1a)^(-3)*(p1b^3*p2a^2 + p1ab*p2a^2*p1b^2*-3 - p1ab^3*(p2b - p2a)^2 + p2ab*-2*(p1b^3*p2a + p1a^3*p2b) + p1a^3*(p2ab^2 + p2b^2) + p1b*p2ab^2*(p1b^2 + 3*p1a^2 + 3*p1a*p1b) + p1ab*-3*(p2b^2*p1a^2 - p1ab*(p1a*p2b^2 + p1b*p2a^2)))`

### `C3_beta_pair_R_T2` — 2D Beta(alpha, beta) — Joint Curvature-Skewness Pair pair(R, ||T||^2)
- **Note**: Two-Part MDL autonomously invents Fisher determinant a1 := p1a*p1b - p1ab*(p1a + p1b) = det(g).
- **`sympy.simplify()`** (`0.571s`, len `699`): `pair((p1a*p2ab*p2b - p1ab*p2a*p2b + p1b*p2a*p2ab)/(2*(p1a**2*p1ab**2 - 2*p1a**2*p1ab*p1b + p1a**2*p1b**2 + 2*p1a*p1ab**2*p1b - 2*p1a*p1ab*p1b**2 + p1ab**2*p1b**2)), (-6*p1ab**3*p2ab**2 + 2*p1ab**3*(p2a - p2ab)*(p2ab -...`
- **Pure `sim_rs.Sim`** (`0.240s`, len `3079`, MDL `1133.0`): `pair((1/2)*((p1ab - p1b)*(p1ab - p1a) - a2)^(-3)*(2*(p1ab - p1b)*(p1ab - p1a) - 2*a2)^(-2)*((p1ab - p1a)*(p1ab*p1a*p2ab^2*-4*p1b^4 + p1ab*p2a*p2ab*p1a*8*p1b^4 + p2a*p2ab*p1a*p1b^3*-16*a2 + p1a*p2ab^2*4*p1b^3*a2 + 2*p2...` where `{'a1': 'p1b^2', 'a2': 'p1ab^2', 'a3': 'p1a^2', 'a4': 'p1ab^3', 'a5': 'p1a^3', 'a6': '2*p1ab*p2ab*p1b*p1a + 2*p1ab*p2a*p1b*p1a + p2a*p1b*-2*a2 + p2a*p1a*-2*a2 + 2*p1ab*p2ab*a3 + p2ab*p1b*-2*a3'}`
- **Hybrid `Sim 2.0 + Two-Part MDL`** (`0.890s`, body len `280`, total len `311`, MDL `134.5`): `pair((-1/2)*(p1ab*p2b*p2a - p1b*p2a*p2ab - p1a*p2b*p2ab)*a1^(-2), (2*p2a*p2ab*p1b^3 - p2a^2*p1b^3 - p1b*p2ab^2*(p1b*(p1b + 3*p1a) + 3*p1a^2) + p1ab*(3*p2b^2*p1a^2 + 3*p1b*p2a^2*(p1b - p1ab) + p2a*p1ab^2*(p2a + p2b*-2) + p1ab*p2b^2*(p1ab + p1a*-3)) - p1a^3*(p2ab - p2b)^2)*a1^(-3))` where `{'a1': 'p1ab*p1b + p1a*(p1ab - p1b)'}`
- **Hybrid `Sim 2.0` (`RissanenUniversalLoss`)** (`0.868s`, `393.0561` bits): `pair((1/2)*(p2ab*p2a*p1b + p2ab*p2b*p1a - p2a*p2b*p1ab)*a1^(-2), (p2a*p1b^3*(p2a + p2ab*-2) - p2a*p1ab*(3*p2a*p1b*(p1b - p1ab) + p1ab^2*(p2a + p2b*-2)) + p2b^2*(p1a^3 - p1ab*(p1ab^2 + 3*p1a*(p1a - p1ab))) + p2ab*(p2ab*p1b^2*(p1b + 3*p1a) + p1a^2*(3*p2ab*p1b + p1a*(p2ab + p2b*-2))))*a1^(-3))` where `{'a1': 'p1b*p1a - p1ab*(p1b + p1a)'}`

### `D1_gamma_R` — 2D Gamma(alpha, beta) — Scalar Curvature R
- **Note**: Rate beta and pentagamma p3 cancel; Pure Sim factors (alpha*p1 - 1)^(-2) directly.
- **`sympy.simplify()`** (`0.100s`, len `53`): `(alpha*p2 + p1)/(2*(alpha**2*p1**2 - 2*alpha*p1 + 1))`
- **Pure `sim_rs.Sim`** (`0.016s`, len `42`, MDL `17.0`): `(1/2)*(-1 + alpha*p1)^(-2)*(p1 + alpha*p2)`
- **Hybrid `Sim 2.0 + Two-Part MDL`** (`0.068s`, body len `42`, total len `42`, MDL `17.0`): `(1/2)*(p1 + alpha*p2)*(-1 + alpha*p1)^(-2)`

### `D2_gamma_skewness_T2` — 2D Gamma(alpha, beta) — Amari-Chentsov Skewness Norm ||T||^2
- **Note**: Rate beta cancels; Pure Sim compresses numerator & (-1 + alpha*p1)^(-3) in 20ms.
- **`sympy.simplify()`** (`0.028s`, len `89`): `(alpha**3*p2**2 + 4*alpha**2*p1**3 - 9*alpha*p1**2 + 2*alpha*p2 + 6*p1)/(alpha*p1 - 1)**3`
- **Pure `sim_rs.Sim`** (`0.021s`, len `86`, MDL `38.0`): `(-1 + alpha*p1)^(-3)*(alpha^3*p2^2 + 6*p1 + 2*alpha*p2 + alpha*p1^2*(-9 + alpha*p1*4))`
- **Hybrid `Sim 2.0 + Two-Part MDL`** (`0.147s`, body len `86`, total len `86`, MDL `38.0`): `(-1 + alpha*p1)^(-3)*(alpha^3*p2^2 + p1*6 + 2*alpha*p2 + alpha*p1^2*(-9 + alpha*p1*4))`

### `D3_weibull_R` — 2D Weibull(k, lam) with Euler-Mascheroni gamma_euler — Scalar Curvature R
- **Note**: All gamma_euler, k, and lam cancel from 3,717 chars to exact constant -12/pi^2.
- **`sympy.simplify()`** (`0.154s`, len `9`): `-12/pi**2`
- **Pure `sim_rs.Sim`** (`0.012s`, len `11`, MDL `7.0`): `pi^(-2)*-12`
- **Hybrid `Sim 2.0 + Two-Part MDL`** (`0.050s`, body len `11`, total len `11`, MDL `7.0`): `pi^(-2)*-12`

### `D4_dirichlet3_R` — 3D Dirichlet-3(alpha1, alpha2, alpha3) in 12 polygamma symbols — Scalar Curvature R
- **Note**: 152,361-char raw 3D curvature; Hybrid Sim compresses irreducible numerator & det(g) 2.15x beyond sympy.simplify.
- **`sympy.simplify()`** (`5.431s`, len `587`): `(p1_1**2*p1_2*p2_3*p2_s + p1_1**2*p1_3*p2_2*p2_s - p1_1**2*p1_s*p2_2*p2_3 + p1_1*p1_2**2*p2_3*p2_s + p1_1*p1_3**2*p2_2*p2_s + p1_1*p1_s**2*p2_2*p2_3 + p1_2**2*p1_3*p2_1*p2_s - p1_2**2*p1_s*p2_1*p2_3 + p1_2*p1_3**2*p2_...`
- **Pure `sim_rs.Sim`** (`3.409s`, len `52459`, MDL `17387.0`): `(1/2)*(2*p1_2*a1 + 2*p1_3*a1 + (p1_1 - p1_s)*-2*((p1_s - p1_3)*(p1_s - p1_2) - a1))^(-2)*(p1_2*a1 + p1_3*a1 - (p1_1 - p1_s)*((p1_s - p1_3)*(p1_s - p1_2) - a1))^(-3)*(((p1_1 - p1_s)*(p1_s - p1_3) + a1)*(p1_s*p1_3*p2_s^...` where `{'a1': 'p1_s^2', 'a2': 'p1_2^2', 'a3': 'p1_3^2', 'a4': 'p1_1^2', 'a5': 'p1_s*p1_1*p1_2 + p1_s*p1_1*p1_3 - p1_1*p1_2*p1_3 + p1_s*p1_2*p1_3', 'a6': 'p1_1*p1_3*8*a1*a2 + p1_1*p1_2*8*a1*a3 + 4*a1*a2*a3 + p1_s*p1_1*-8*a2*a3 + 4*a1*a2*a4 + p1_2*p1_3*8*a1*a4 + p1_s*p1_3*-8*a2*a4 + p1_s*p1_2*-8*a3*a4 + 4*a1*a3*a4 + 4*a2*a3*a4'}`
- **Hybrid `Sim 2.0 + Two-Part MDL`** (`14.797s`, body len `276`, total len `276`, MDL `93.0`): `(1/2)*(p1_1*p1_2*p1_3 - p1_1*p1_2*p1_s - p1_3*p1_s*(p1_1 + p1_2))^(-2)*(p2_3*(p1_s^2*(p1_1*p2_2 + p1_2*p2_1) + p1_2^2*(p1_1*p2_s - p1_s*p2_1) + p1_1^2*(p1_2*p2_s - p1_s*p2_2)) + p1_2*p1_3*p2_s*p2_1*(p1_2 + p1_3) + p1_3*p2_2*(p1_s*p2_1*(p1_s - p1_3) + p1_1*p2_s*(p1_1 + p1_3)))`
