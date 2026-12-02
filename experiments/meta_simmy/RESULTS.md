# `Meta-Simmy`: Climbing the 4-Rung Abstraction Sequence via Hierarchical Rissanen MDL

This directory contains a standalone native Rust + 50-digit `mpmath` + Lean 4.36.0 implementation of **`Meta-Simmy`**, extending single-instance symbolic simplification (`Sim`, Level 0) and per-instance local dictionary invention (`Sim 2.0`, Level 1) to cross-instance **theory, schema, and axiom discovery** (Levels 2 & 3) under the Hierarchical Rissanen Minimum Description Length objective:

$$E(\mathcal{T}) = L(\mathcal{T}) + \sum_{m=1}^{M} L(F_m \mid \mathcal{T})$$

All artifacts are self-contained inside `/home/crod569/antigravity/simplification/experiments/meta_simmy/`:
- `Cargo.toml`, `src/mdl.rs`, `src/climb1_infogeo.rs`, `src/climb2_transforms.rs`, `src/climb3_axioms.rs`, `src/main.rs` — Standalone zero-dependency Rust `Meta-Simmy` engine (`22.28 s` total runtime across all three climbs and multi-seed benchmarks).
- `verify_meta_simmy.py` — Independent 65-digit internal (`> 50`-digit certified) `mpmath` out-of-sample verifier and Lean 4.36.0 kernel runner.
- `meta_simmy_theorems.lean` — `113` theorems verified directly in Lean 4.36.0's C++ kernel in `0.509 s` with **`0` `sorry`**, **`0` `admit`**, and **`0` custom `axiom`** declarations.
- `results.json` & `data/rust_meta_simmy_output.json` — Complete machine-verified numerical and symbolic outputs.

---

## Summary Across the 4-Rung Abstraction Hierarchy

| Experiment | Rung 0 (Raw Corpus) | Rung 1 (`Sim 2.0` Per-Instance) | Rung 2 (`Meta-Simmy` Schema / Operator) | Rung 3 (Universal / Polymorphic / Minimal Theory) | Strict Out-of-Sample Verification |
|---|---:|---:|---:|---:|---|
| **Climb 1: Dirichlet InfoGeo ($d=1,2,3 \to \forall d$)** | `2,055,793` chars (`3,622,418.0` bits) | `1,154` chars (`1,100.6` bits; grows as $O(d^3)$) | `408.8` bits ($O(1)$ in $d$) | **`363.9` bits** (`107`-char factored all-$d$ law sharing $\Delta$) | Unseen $d = 4, 5, 8$: `max_rel_err = 1.82e-65` ($\det g$), `1.43e-65` ($R_{\text{Dir}}$ at $d=8$) |
| **Climb 2: Fast Transforms ($\mathbb{C}, \mathbb{Z}, \mathbb{Z}/17\mathbb{Z}$)** | `9` naive quadratic forms (`210` adds, `2,644.5` bits) | `9` concrete circuits (`51` gates, `102` adds, `996.0` bits) | `Butterfly` + `3` ring recursions (`324.8` bits) | **`145.9` bits** (`1` `CommRing`-polymorphic law + Lean 4 proof) | Unseen $N = 16$: `768/768` exact entries (`0` errs); $N = 32$ DFT `err = 1.91e-65` |
| **Climb 3A: Dual `Meta-Simmy` (`Group_32`)** | `32` compound theorems (`368` AST nodes) | Memorized $\mathcal{T}_0$ (`E = 768.0`) | **`4` minimal bounded-KBC axioms** (`32` AST nodes, **`E = 96.0`**) | Lean 4 `3`-axiom core (`22` AST nodes) + independence countermodels | **`32/32` train + `10/10` unseen** proved (`Level-3 dE = 0.00`) |
| **Climb 3B: Dual `Meta-Simmy` (`Boolean_24`)** | `24` identities (`176` AST nodes) | Memorized $\mathcal{T}_0$ (`E = 376.0`) | **`6` De Morgan semilattice axioms** (`38` AST nodes, `E = 380.0` at size $\le 11$ cap) | Lean 4 verification of all `24 + 8` identities | `13/24` train + `4/8` unseen within size-11 grammar (`Level-3 dE = 0.00`) |

---

## Climb 1 — Information Geometry Dimension Ladder ($d = 1, 2, 3 \to$ All-$d$ Dirichlet Law)

### Methodological Disclosure
- **Strict Training Boundary**: `src/climb1_infogeo.rs` asserts `1 <= d <= 3` inside `eval_raw_dirichlet_mod`. Only dimensions $d \in \{1, 2, 3\}$ ($\text{Beta}$, $\text{Dirichlet-3}$, $\text{Dirichlet-4}$, i.e., $K = d+1 \in \{2, 3, 4\}$ concentration parameters $\alpha_1, \dots, \alpha_{d+1}$) are ever evaluated during discovery (`65` training + `15` held-out validation points per dimension over two 30-bit primes $P_1 = 10^9+7$ and $P_2 = 10^9+9$).
- **Division of Labor**: An 8-replica Coupled Parallel Tempering outer loop (`1,280` evaluations, `431` accepted swaps, `4.34 s`) searches over 4 candidate coordinate charts (`RawPolygamma`, `InvPrecisionRawSkew`, `PrecisionNaturalSkew`, `NormalizedRatio`) and denominator ASTs built from `{1, d, u0, v0, Sum(u), Sum(v), Sum(u*v), Prod(u), Prod(v)}`. For each candidate `(chart, denom_AST)`, deterministic modular Gauss–Jordan elimination solves a `195 × 148` linear system over the unbiased weighted-degree-$\le 3$ symmetric aggregate basis (including 4th-derivative pentagamma coordinates $t_0, \text{Sum}(t)$, which `Meta-Simmy` autonomously zeroes out), followed by continued-fraction rational reconstruction (`|p|, q <= 1024`). Stage 2 runs a native Rust `Sim 2.0` stochastic algebraic factorizer (`400` trials verified mod $P_1$) that extracts binomial/monomial factors and shared invariants.

### Discovered Universal Laws (Valid for All $d \ge 1$)
`Meta-Simmy` selects the natural precision/skewness chart $w_i := 1/\psi_1(\alpha_i)$, $w_0 := 1/\psi_1(\sum_{j=1}^{d+1}\alpha_j)$, $r_i := \psi_2(\alpha_i)/\psi_1(\alpha_i)^2$, $r_0 := \psi_2(\sum_{j=1}^{d+1}\alpha_j)/\psi_1(\sum_{j=1}^{d+1}\alpha_j)^2$, invents the shared precision-deficit invariant:

$$\Delta := w_0 - \sum_{i=1}^{d+1} w_i$$

and discovers exact $O(1)$-length closed forms for both the Fisher determinant and the Levi-Civita scalar curvature:

$$\det(g_{\text{Dir}, d}) = \frac{\Delta}{w_0 \prod_{i=1}^{d+1} w_i}$$

$$R_{\text{Dir}}(d) = \frac{\Delta\left(\sum_{i=1}^{d+1} r_i^2 - \left(\sum_{i=1}^{d+1} r_i\right)^2\right) + 2\left(r_0 \sum_{i=1}^{d+1} w_i \sum_{i=1}^{d+1} r_i - \left(r_0 + \sum_{i=1}^{d+1} r_i\right)\sum_{i=1}^{d+1} w_i r_i + \sum_{i=1}^{d+1} w_i r_i^2\right)}{4\Delta^2}$$

### Strict Out-of-Sample 50-Digit `mpmath` Verification (`verify_meta_simmy.py`)
`verify_meta_simmy.py` parses the exact symbolic strings from `data/rust_meta_simmy_output.json` and compares them in 65-digit `mpmath` against full $(d+1)\times(d+1)$ numerical matrix inversion and $(d+1)^4$-component Christoffel/Riemann contractions $R = g^{ik} g^{jl} R_{ijkl}$:

| Dimension $d$ | Manifold ($K = d+1$) | Split | Raw Cramer–Adjugate Chars | Rung-1 `Sim 2.0` Chars | `Meta-Simmy` Law Chars | Max Rel Err $\det(g_d)$ | Max Rel Err $R_{\text{Dir}}(d)$ | Eval Speedup vs $O(K^5)$ Riemann |
|---:|---|---|---:|---:|---:|---:|---:|---:|
| `1` | `Beta` ($K=2$) | Train | `6,280` | `87` | `107` | `7.15e-66` | `8.34e-65` | `0.59x` |
| `2` | `Dirichlet-3` ($K=3$) | Train | `152,361` | `270` | `107` | `1.65e-65` | `2.25e-65` | `0.65x` |
| `3` | `Dirichlet-4` ($K=4$) | Train | `1,895,493` | `625` | `107` | `1.44e-65` | `2.30e-65` | `0.89x` |
| **`4`** | **`Dirichlet-5` ($K=5$)** | **Unseen OOS** | `~7.13e7` (est.) | — | **`107`** | **`1.82e-65`** | **`1.19e-65`** | **`1.33x`** |
| **`5`** | **`Dirichlet-6` ($K=6$)** | **Unseen OOS** | `~2.76e9` (est.) | — | **`107`** | **`1.79e-65`** | **`1.10e-65`** | **`2.11x`** |
| **`8`** | **`Dirichlet-9` ($K=9$)** | **Unseen OOS** | `~2.40e14` (est.) | — | **`107`** | **`1.10e-65`** | **`1.43e-65`** | **`7.65x`** |

In addition, `meta_simmy_theorems.lean` (`dirichlet_det_d1_identity`, `dirichlet_det_all_d_step`) formally proves the inductive rank-1 determinant step $D(p :: ps, p_s) = p \cdot D(ps, p_s) - p_s \prod ps$ over any commutative ring for all $d \ge 1$.

---

## Climb 2 — Fast Transform Operator & Ring Abstraction Ladder

### Methodological Framing
Downstream of flat-matrix sparse butterfly synthesis (as studied in `fft_discovery`), `src/climb2_transforms.rs` addresses **cross-size and cross-ring parametric schema identification** plus **formal commutative-ring unification in Lean 4.36.0**:
1. **Exact Ring Implementations**: Cyclotomic integers $\mathbb{Z}[\zeta_{16}] = \mathbb{Z}[x]/(x^8+1)$ for exact algebraic `DFT_{2,4,8}`, integers $\mathbb{Z}$ for Sylvester `WHT_{2,4,8}`, and Fermat prime field $\mathbb{Z}/17\mathbb{Z}$ ($\omega_8 = 2, \omega_4 = 4, \omega_2 = 16$) for `NTT_{2,4,8}`.
2. **Rung 1 $\to$ Rung 2 Anti-Unification (`1.60 ms`, `486` PT evaluations)**:
   - Across all 9 concrete factorized circuits (`51` 2-input-2-output linear gates, reducing `210` naive additions to `102` and `72` non-trivial multiplications to `12`), `51/51` (`100%`) match the single higher-order combinator `Butterfly(w, u, v) = (u + w*v, u - w*v)`.
   - Coupled Parallel Tempering searches a 96-state parametric `RecursiveSchema` space (`2 SplitModes × 4 sub_omega_pows × 3 twiddle_strides × 2 OutputModes × 2 base2_signs`), identifying `(EvenOdd, w^2, w^k, SplitHalves)` for both `DFT` ($\mathbb{C}$) and `NTT` ($\mathbb{Z}/17\mathbb{Z}$), and unifying `WHT` ($\mathbb{Z}$, $\omega = 1$) under `(HalfHalf, w^2, w^k, SplitHalves)` since $1^2 = 1$ and $1^k = 1$.
   - **Strict Out-of-Sample Size Generalization**: Evaluated at unseen $N = 16$ across all 3 rings (`DFT_16` over $\mathbb{Z}[\zeta_{16}]$, `WHT_16` over $\mathbb{Z}$, and `NTT_16` over $\mathbb{Z}/17\mathbb{Z}$ with $\omega_{16} = 11$, $11^2 \equiv 2 \pmod{17}$), achieving **`768/768` exact matrix entries (`0` mismatches)** with `64` additions vs `240` naive additions, plus 65-digit `mpmath` verification at $N = 32$ (`rel_err = 1.91e-65`).
3. **Rung 3 Ring-Polymorphic Certification in Lean 4.36.0 (`meta_simmy_theorems.lean`)**:
   - Proves over an arbitrary `[CommRingLaws R]` (built from the minimal 8 commutative ring axioms, zero external imports):
     - `butterfly_inv_first` & `butterfly_inv_second` ($y_0 + y_1 = 2u$, $y_0 - y_1 = 2wv$),
     - `butterfly_hadamard_involution` (self-dual 2x scaling roundtrip),
     - `butterfly_cyclic_convolution` (exact 2-point cyclic convolution over any `CommRing`),
     - `fastTransform4_eq_directDFT4` & `fastWHT4_eq_directWHT4` (polymorphic radix-2 Cooley–Tukey and Walsh–Hadamard algebraic equivalence),
     - `ntt8_root_mod17`, `ntt16_root_mod17`, and inductive complexity `radix2_adds_closed_form` ($A(2^m) = m \cdot 2^m$ for all $m \in \mathbb{N}$).

---

## Climb 3 — Dual `Meta-Simmy`: Autonomous Axiom Discovery, `TOI` Droplet Horizon & Fixed-Point Idempotence

### Autonomous Axiom Compression from Compound Ground Corpora
`src/climb3_axioms.rs` inverts `Sim`: given a corpus of derived algebraic identities, it enumerates small universal equations from an unbiased AST grammar (`size <= 11`), filters out unsound laws purely via finite test models (non-abelian $S_3 \times Q_8$ of orders 6 and 8 for groups; $\mathbb{B} = \{0, 1\}$ for Booleans), and minimizes $E(\mathcal{T}) = \lambda_{\text{theory}} \sum_{r \in \mathcal{T}} L(r) + \sum_m L_{\text{Sim}}(F_m \mid \mathcal{T})$ ($\lambda_{\text{theory}} = 2.0$) using a domain-agnostic inner `Sim` prover (fuel-bounded LPO Knuth–Bendix completion with rule inter-reduction + linear-time ground ShortLex normalization + bounded bidirectional congruence search).

1. **Corpus A (`NonAbelianGroup_32` — `32` compound group/conjugation/commutator theorems, `0` textbook axioms in input)**:
   - Finite-model soundness on $S_3 \times Q_8$ automatically rejects **`46,894` unsound equations** (including commutativity $xy = yx$ and finite-exponent laws $x^2 = e, x^4 = e$), retaining `116` sound candidates.
   - Starting from memorized $\mathcal{T}_0$ (`32` rules, `368` AST nodes, `E = 768.0`), `Meta-Simmy` collapses the theory **8.0x in MDL (`11.5x` in AST nodes)** to **4 textbook group/involution axioms** (`32` AST nodes, `E = 96.0`):
     - `x = e * x` (Left Identity)
     - `e = x^-1 * x` (Left Inverse)
     - `(x * y)^-1 = y^-1 * x^-1` (Anti-Automorphism / Sock-Shoe Involution)
     - `x * (y * z) = (x * y) * z` (Associativity)
   - Under the 13-node bounded inner KBC prover, all 4 axioms are required (deriving `(x*y)^-1 = y^-1*x^-1` from the other 3 requires a 14-node intermediate critical pair) and prove **`32/32` (`100%`) training theorems** plus **`10/10` (`100%`) unseen held-out theorems**.
   - In `meta_simmy_theorems.lean` (`DiscoveredGroupAxioms`), where deduction has no 13-node cap, we formally prove from **only the 3 minimal axioms** (`mul_assoc`, `one_mul`, `inv_mul`, `22` AST nodes) the 4th sock-shoe law (`mul_inv_rev`), **all 32 training theorems** (`group_train_01..32`), and **all 10 unseen theorems** (`group_unseen_01..10`).

2. **Corpus B (`BooleanAlgebra_24` — Syntactic Horizon Disclosure)**:
   - Finite-model soundness on $\mathbb{B}$ rejects `2,372,022` unsound candidates (`160` retained). Because full Boolean distributivity `x | (y & z) = (x | y) & (x | z)` requires **13 AST nodes** (exceeding the size-$\le 11$ candidate grammar), `Meta-Simmy` discovers the 6-axiom involutive De Morgan semilattice basis (`x = ~~x`, `x = x | x`, `x = x | 0`, `0 = ~(x | 1)`, `x | y = y | x`, `~x | y = ~(x & ~y)`, `38` AST nodes), eliminating `&` via De Morgan duality `~x | y = ~(x & ~y)` and proving `13/24` training and `4/8` unseen identities while transparently exposing the AST-13 distributivity threshold.

### Theory of Ignorance (`TOI`, `arXiv:2603.13613`) Verification

#### 1. Compact Droplet Horizon ($\nu = 1/2$) vs. Plain Boltzmann–Gibbs ($\nu \to 0$)
On uniform symmetric bit-flip proposals over $\{0, 1\}^{116}$, the combinatorial density of states $\binom{116}{k}$ creates strong upward entropic drift toward bloated axiom subsets at high replica temperatures. Across `12` independent random seeds (`80` pure stochastic PT sweeps, `8` replicas, zero post-hoc $T=0$ greedy polish), we compare:
- **`Gibbs(nu->0)`**: standard $e^{-\beta \Delta E}$ acceptance.
- **`DropletStatic(nu=0.50)`**: self-dual `TOI` escort weight $[1 - \beta \nu (E - E_0)]_+^{1/\nu}$ with **fixed, parameter-free floor anchor** $E_0 = M = 32.0$ (the exact data-likelihood lower bound, preserving a time-homogeneous Markov chain with exact detailed balance).
- **`DropletRatchet(nu=0.50)` / `DropletRatchet(nu=1.00)`**: dynamic `best_energy` anchor (disclosed explicitly as a non-stationary adaptive horizon ratchet).

| Ensemble Kernel | Anchor Mode | Mean Best Energy (`12` seeds) | Mean Hot-Replica Axioms | Max Hot-Replica AST Nodes | Replica Swap Rate |
|---|---|---:|---:|---:|---:|
| `Gibbs(nu->0)` | Translation-invariant | `198.83` | `29.10` | `408` | `35.1%` |
| **`DropletStatic(nu=0.50)`** | **Static floor $E_0 = 32.0$ (exact detailed balance)** | **`169.00`** | **`22.14`** | **`336`** | `0.2%` |
| `DropletRatchet(nu=0.50)` | Dynamic `best_energy` ratchet | `213.50` | `25.22` | `358` | `2.1%` |
| `DropletRatchet(nu=1.00)` | Dynamic `best_energy` linear horizon | `183.67` | `20.35` | `354` | `1.3%` |

`DropletStatic(nu=0.50)` achieves a **`15.0%` lower mean MDL energy** (`169.00` vs. `198.83`) while curtailing high-temperature entropic bloat (`22.14` vs. `29.10` hot axioms; `336` vs. `408` max AST nodes). Notice also an instructive trade-off: because compact horizons assign strictly zero weight outside $E_0 + T/\nu$, geometric temperature ladders tuned for exponential Gibbs tails exhibit much lower inter-replica swap rates (`0.2%–2.1%` vs. `35.1%`), motivating horizon-matched temperature spacing when pairing Droplet weights with replica exchange.

#### 2. `TOI` Conjecture 11.3 — Level-2 Fixed-Point Idempotence (`MetaSim(T^*) = T^*`)
To test *"Honest inference stops at level 2 — termination by fixed point, not by fiat"* without post-hoc clamping, Replica 0 of a fresh 80-sweep Level-3 `Meta-Simmy` search is initialized honestly at the discovered Level-2 theory $\mathcal{T}^*$ and allowed to explore freely:
- **Empirical MCMC Stationarity**: Both `NonAbelianGroup_32` and `BooleanAlgebra_24` return $\text{MetaSim}(\mathcal{T}^*) = \mathcal{T}^*$ identically with **`dE = 0.00` bits** (`0` further compression).
- **Formal Lean 4.36.0 Irreducibility Proof (`TOI_Irreducibility`)**: `meta_simmy_theorems.lean` proves three finite countermodel theorems (`axiom_assoc_independent` on `Fin 3`, `axiom_left_id_independent` on `Bool`, and `axiom_left_inv_independent` on `(Bool, &&, true)`), certifying in Lean's kernel that dropping **any single axiom** of the 3-axiom group core strictly breaks completeness.

---

## Reproducibility Commands

```bash
# 1. Build and run standalone Rust Meta-Simmy engine (~22s)
CARGO_HOME=/home/crod569/antigravity/simplification/.toolchain/cargo \
PATH=/home/crod569/antigravity/simplification/.toolchain/rust/bin:/usr/bin:/bin \
cargo run --release --manifest-path /home/crod569/antigravity/simplification/experiments/meta_simmy/Cargo.toml

# 2. Verify all 113 theorems in Lean 4.36.0 C++ kernel (~0.5s, 0 sorryAx)
PATH=/home/crod569/antigravity/simplification/.toolchain/lean4/bin:/usr/bin:/bin \
lean /home/crod569/antigravity/simplification/experiments/meta_simmy/meta_simmy_theorems.lean

# 3. Run 50-digit mpmath out-of-sample verification (d=4,5,8 & transforms up to N=32) + regenerate results.json (~3s)
python3 /home/crod569/antigravity/simplification/experiments/meta_simmy/verify_meta_simmy.py
```
