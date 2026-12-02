# From Local Simplification to Theory Discovery: Rissanen Two-Part MDL, The Ignorance Droplet, and Universal Symbolic Compression Across Algebra, Proofs, Circuits, and Physics

> **📄 Typeset PDF Edition**: [**View / Download `Simmy_TOI_Universal_MDL.pdf`**](Simmy_TOI_Universal_MDL.pdf) · [**Root `paper.pdf`**](../paper.pdf) · [**LaTeX Source (`.tex`)**](Simmy_TOI_Universal_MDL.tex)

**Carlos C. Rodríguez**  
Department of Mathematics and Statistics, University at Albany, SUNY  
[`https://omega0.xyz`](https://omega0.xyz) · [`https://github.com/zeugirdoR/simplification`](https://github.com/zeugirdoR/simplification)  
*December 2026*

---

## Abstract

Symbolic simplification, circuit synthesis, tensor-network contraction, and formal proof compression are traditionally treated as unrelated engineering problems governed by domain-specific heuristics. In this paper we show that all four—together with autonomous mathematical theory discovery—are manifestations of a single variational principle: minimizing **Hierarchical Two-Part Minimum Description Length (MDL)**, which coincides up to additive constants with the **Escort Ignorance Action** $`\mathcal{A}'`$ of the **Theory of Ignorance (`TOI` / *The Droplet*, `arXiv:2603.13613`)** restricted to the sufficiency manifold $`I_\delta(F:t) = 0`$ at self-dual exponent $`\delta = 1/2`$.

We implement this principle in **`Simmy`** (`sim-core`, a pure-Rust Arena e-DAG engine combining arbitrary-precision multivariate polynomial syzygy reduction, Metropolis-accepted Coupled Parallel Tempering, Two-Part DAG dictionary invention, ternary `BitNet b1.58` neural proposal guidance, and Lean 4 C++ kernel checking) and **`Meta-Simmy`** (a Level-2 theory climber over ensembles of objects). Subjected to an adversarial red-team audit ([`AUDIT_LEDGER.md`](../AUDIT_LEDGER.md)) with un-handicapped baselines (Sign-Canonical Paar CSE, `Greedy + FRAIG`, `Plonky3` Karatsuba, and 3-way `SymPy` / `poly.rs (steps=0)` / `Full Sim 2.0` ablations) and external mathematical oracles (`Lean 4.36.0` C++ kernel, 50–65-digit `mpmath`, exhaustive Boolean `LEC`, and finite-field `R1CS` evaluators), the same engine achieves:

1. **Blind Fast Transform & Bilinear Algorithm Discovery**: Rediscovers Duhamel–Hollmann **Split-Radix `FFT_16`** (`64` real additions, **`8` non-trivial twiddle multiplications**—hitting Winograd's $`\dim_{\mathbb{Q}(i)}\mathbb{Q}(\zeta_{16}) = 8`$ lower bound and beating 1965 Cooley–Tukey's `10` twiddles and Sign-Canonical Paar CSE's `56` twiddles in `0.89 s`); exhibits a rigorous phase transition on `2 × 2` matrix multiplication from **Strassen** (`7` mults, `18` adds under 1-Part MDL) to **Winograd** (`7` mults, **`15` adds**—Probert's 1976 lower bound under 2-Part MDL); discovers **Paterson–Stockmeyer** degree-9 `R1CS` evaluation (`26 -> 5` constraints) and reduces core gadgets of the proposed **ZK-SNARK-based Ethereum L1 VM** (`Keccak-256` χ-row `15 -> 10 Circom/CSE -> 8`, saving `15,360` constraints per `Keccak-f[1600]`; `KoalaBear` $`\mathbb{F}_{p^4}`$ `16 -> 9 Plonky3 -> 8 R1CS`; `EVM U256` `16 -> 9 Karatsuba -> 7 R1CS`; `EIP-197` $`\mathbb{F}_{p^3}`$ `9 -> 6 -> 5 R1CS`; and `Binius` $`\mathbb{F}_{2^4}`$ binary towers).
2. **Crossing Complexity Walls in Silicon, Living *E. coli* DNA, Black Holes, & Quantum Chemistry**: Hits exact complexity lower bounds across Khrapchenko's barrier (`PARITY_6`: `40`-leaf Yablonski formula vs. `15`-gate Two-Part DAG), Knuth's `MAJ_5` (`10` gates), and Boyar–Peralta's `Popcount_5` (`3` `AND`s) & `GF(2^4)` S-box (`5` `AND`s); compiles **`6/6` viable living *E. coli* `Cello` `{NOR2, NOT}` genetic circuits** below the 12-repressor toxicity wall (where `Greedy + FRAIG` leaves asymmetric `0xF601` toxic at `15`); escapes the $`\sin\theta`$ barrier on **4D Rotating Kerr Black Holes** (`54,713 -> 87` MDL, `628.9x`) by autonomously inventing Carter's oblate coordinate $`a_1 := a\cos\theta`$; and **blindly rediscovers all four Stanton–Gauss (1991) `CCSD` quantum-chemistry intermediates** (`1.918 × 10¹² -> 1.416 × 10⁹` FLOPs, beating un-handicapped Greedy's `1.736 × 10⁹` local minimum).
3. **Formal Proof Compression & Empirical Verification on the Nov 2026 Lean 4 Riemann Hypothesis Proof (`lsernau/grh-lean`)**: Compresses 300 Lean 4.36 `Init` `.olean` theorems **`10.10x`** in global C++ kernel DAG nodes and 60 `miniF2F` competition proofs (`0` `sorryAx`) **`11.02x`** in LoC / **`6.57x–8.29x`** in C++ kernel DAG nodes. Crucially, a 1,597-file Two-Part MDL X-ray of `lsernau/grh-lean` explains why aggressive LLM source-golfing (`299,902 -> 76,149` active LoC) paradoxically **bloated the exported Lean C++ kernel DAG from `4.49 GB` to `5.17 GB` (`+680 MB`)**: deleting `12,842` shared dictionary lemmas (`-55.3%`) forced `6x–17x` surges in `simp_all`/`<;>`/`grind` inline re-elaboration, which we cure in Lean 4.36.0's kernel (`10,423 -> 4,778` unfolded `._proof_k` export DAG nodes, `2.18x`).
4. **Level-2 Theory Discovery (`Meta-Simmy`) & First Bounded *Principia Ex Ignorantia* Pilot**: Learns the `107`-char all-`d` Dirichlet Fisher–Rao curvature law solely from `d = 1, 2, 3` and verifies it out-of-sample at `d = 8` (`~2.4 × 10¹⁴` raw chars); unifies 51 transforms into a `CommRing`-polymorphic `Butterfly` law; distills 4 minimal group axioms from 32 ground theorems (`113` Lean 4.36 kernel theorems verified in `0.51 s`, `DropletStatic(nu=0.50)` `-15.0%` vs `Gibbs`, fixed point `dE = 0.00` bits); and evolves **36 Parallel Peano Universes in pure Lean `prelude` vacuum (`1,485` declarations, `0` imports, `0` axioms)** driven by **Robbins–Monro (1951)** stochastic approximation on `TOI` Droplet bit-horizons.

---

## 1. Introduction: Why Local Greediness Fails Across Science

Why does `simplify()` in every mainstream computer algebra system stall on a 3D statistical manifold curvature, a rotating black hole invariant, or a coupled-cluster tensor contraction? Why does aggressive source-code golfing of a 300,000-line Lean 4 formalization (`lsernau/grh-lean`) make the compiled C++ kernel proof object *larger* by `680 MB` rather than smaller?

In every case, the failure mechanism is identical: **greedy 1-part local descent cannot cross entropic or structural barriers where an intermediate representation temporarily increases local cost before enabling global sharing.**

- **In General Relativity (4D Kerr Spacetime)**: Substituting $`\sin^2\theta \mapsto 1 - \cos^2\theta`$ inside a rational coframe expression initially *increases* description length (`54,713 -> 54,988` bits) by splitting one trigonometric leaf into a binomial difference—yet only after crossing that `+275`-bit ridge does polynomial algebra in $`(r, a\cos\theta)`$ unlock exact cancellation of the event-horizon polynomial $`\Delta = r^2 - 2Mr + a^2`$.
- **In Quantum Chemistry (`CCSD` Coupled-Cluster Doubles)**: On Step 1 of contracting the 21-diagram $`T_2`$ residual (`1.918 × 10¹²` FLOPs at `O=10, V=50`), contracting $`(t_1, v_{oovv})`$ sums out a virtual index of size `V=50` immediately (`4.49 × 10¹¹` FLOPs), strictly beating the outer product $`t_1 \otimes t_1`$ (`7.58 × 10¹¹` FLOPs, which sums out *zero* indices on Step 1). Every greedy optimizer rejects $`t_1 \otimes t_1`$—missing Stanton and Gauss's (1991) effective doubles tensor $`\tau^{ab}_{ij} = t^{ab}_{ij} + t^a_i t^b_j - t^b_i t^a_j`$ and losing `320 million` FLOPs downstream.
- **In Formal Proof Verification (`grh-lean`)**: Measuring simplicity solely by source lines of code $`L_{\mathrm{source}}(P)`$ treats the shared lemma library $`\mathcal{D}`$ as pure overhead, incentivizing deletion of `12,842` intermediate declarations whose inline tactic re-expansion (`simp_all`, `<;>`, `grind`) explodes the kernel `Expr` DAG.

---

## 2. Exact Mathematical Unification: `Simmy`, `Meta-Simmy`, and `TOI` (`The Droplet`)

### 2.1 Sufficient Transformations and the Equivalence Manifold

For a target mathematical object $`t`$ and candidate representation $`p`$, let $`I_\delta(p:t)`$ denote the $`\delta`$-information divergence (`TOI` §2). By **Theorem 2.1 of `TOI`**, a map $`T`$ is *sufficient* if and only if $`I_\delta(p:q) = I_\delta(p_T:q_T)`$. Every sound equivalence move in `Simmy` restricts dynamics strictly to the **exact sufficiency fiber**:

```math
\mathcal{M}_t = \{\, F : I_\delta(F : t) = 0 \,\}
```

On $`\mathcal{M}_t`$, approximation error vanishes identically, and inference reduces purely to the **Ignorance Prior** $`\pi_0(F) = 2^{-L(F)}`$, where $`L(F)`$ is Rissanen's prefix-free universal description length:

```math
L^*(n) = \log_2 c_0 + \log_2 n + \log_2\log_2 n + \cdots \quad (\text{positive terms}), \qquad c_0 \approx 2.865064
```

### 2.2 Why `δ = 1/2` Is Forced

Two independent theorems in `TOI` §4–5 single out $`\delta = 1/2`$:
1. **Geometric Self-Duality**: Amari's connection satisfies $`\nabla^{(\alpha)} = \nabla^{(-\alpha)}`$ at $`\alpha = 1 - 2\delta = 0 \iff \delta = 1/2`$.
2. **Gross-Error Robustness Ceiling**: Under gross contamination, worst-case inflation scales as $`[\delta(1-\delta)]^{-1}`$, attaining its unique global minimum `4` at $`\delta = 1/2`$.

### 2.3 The Escort Ignorance Action, Gibbs Annealing (`ν → 0`), and The Droplet (`ν > 0`)

Extremizing the **Escort Ignorance Action** (`TOI` §6–8) with escort order $`q = 1 - \nu`$:

```math
\mathcal{A}'[\eta] = -\frac{1}{\nu}\ln \left(\int \eta(p)^{1-\nu}\,dp\right) + \beta \int \eta(p)\,E(p)\,dp
```

yields **The Ignorance Droplet**:

```math
\eta_{\mathrm{Droplet}}(p) = \frac{1}{Z_{1-\nu}}\left[\pi_0(p)^\nu - \beta\nu\,\Delta E(p)\right]_+^{1/\nu}, \qquad [x]_+ := \max(x, 0)
```

Normalized relative to ground-state anchor $`E_0`$, replica $`r`$ assigns weight $`w_r(E) = [1 - \beta_r\nu(E - E_0)]_+^{1/\nu}`$, which vanishes for $`E - E_0 \ge H_r := (\beta_r\nu)^{-1}`$. Thus $`H_r = (\beta_r\nu)^{-1}`$ **is literally the exact Maximum Uphill Bit Allowance (Droplet Horizon Radius in bits)** on replica $`r`$!

### 2.4 Hierarchical Two-Part MDL, Empirical Bayes, and Conjecture 11.3

Across an ensemble $`\{F_m\}_{m=1}^M`$, learning a shared theory $`\mathcal{T}^*`$ is the symbolic counterpart of **Herb Robbins's (1956) Empirical Bayes**:

```math
E_{\mathrm{Meta}}(\mathcal{T}; \{F_m\}_{m=1}^M) = L_{\mathrm{prior}}(\mathcal{T} : \pi_0) + \lambda_{\mathrm{data}} \sum_{m=1}^M L_1(F_m \mid \mathcal{T}), \qquad \operatorname{MetaSim}(\mathcal{T}^*) = \mathcal{T}^*
```

---

## 3. Cross-Domain Empirical Summary

### 3.1 Information Geometry (`experiments/infogeo_native/`)

| Regime | Manifolds (`17` Total) | `(1) SymPy cancel()+factor()` | `(2) poly.rs Only (steps=0)` | `(3) Full Sim 2.0 (PT + 2-Part MDL)` |
|---|---|---|---|---|
| **Class I: Syzygy Collapse** | `9` (`A1–A5, B1, D1, D3, E1`) | Solves `8/9` (`13.42s` `E1`); **TIMEOUT `>20s`** on `491k`-char `B1` | **Solves `9/9` (`100%`) in `0.000s–0.018s`** (`3,355x` faster on `E1`) | Identical to `(2)` (`0` MCMC steps needed) |
| **Class II: Irreducible Wall** | `8` (`A6, B2, C1–C3, D2, D4, E2`) | Stalls at wall (`81, 141, 174, 110, 338` bits) | Exact same wall (`81, 141, 174, 110, 338` bits) | **Breaks wall on `8/8`**: `34.5, 89.0, 122.0, 86.0, 197.5` bits |

### 3.2 Blind Fast Transform Discovery (`experiments/fft_discovery/`)

| Transform | Naive `(Add / Mul / -i)` | Sign-Canonical Paar CSE `(MDL)` | Blind `Simmy` Discovery `(MDL)` | Mathematical Significance |
|---|---|---|---|---|
| `WHT_8` | `56 / 0 / 0` | `24 / 0 / 0` (`38.4`) | **`24 / 0 / 0` (`38.4`)** | Exact $`N\log_2 N = 24`$ Fast Walsh–Hadamard butterfly (`0.15s`) |
| `DFT_8` | `56 / 24 / 16` | `28 / 8 / 6` (`98.0`) | **`24 / 2 / 3` (`53.4`)** | Radix-2 `FFT_8` (`4x` fewer twiddles than Paar, `0.35s`) |
| **`DFT_16`** | `240 / 128 / 48` | `100 / 56 / 14` (`382.8`) | **`64 / 8 / 9` (`105.8`)** | **Duhamel–Hollmann Split-Radix `FFT_16` (`0.89s`)**: beats Cooley–Tukey (`10` twiddles) & hits **Winograd bound** `8` |
| **Prime `DFT_5`** | `20 / 16 / 0` | `20 / 16 / 0` (`144.0`, `0%` gain) | **`23 / 6 / 0` (`80.8`)** | Exploits $`\sum_{k=0}^4 \omega_5^k = 0`$ (`-62.5%` muls) |

### 3.3 Bilinear Complexity, Schönhage–Strassen, & Proposed Ethereum L1 zkVM (`zksnark_strassen`, `eth_zkvm`)
- **Strassen → Winograd Phase Transition**: `8` mults → **Strassen (`7` mults, `18` adds, 1-Part MDL)** → **Winograd (`7` mults, `15` adds, 2-Part MDL — Probert lower bound)**.
- **Schönhage–Strassen Fermat-17 NTT**: `16` mults → `5` mults over $`\mathbb{Z}[1/2]`$, and **`4` mults + `8/8/8` pure bit-shift Radix-2 Fermat-NTT** over $`\mathbb{Z}/17\mathbb{Z}`$.
- **Proposed Ethereum L1 zkVM (`12.83 s` across 15 benchmarks)**: `Keccak-256` χ-row **`15 -> 10 Circom/CSE -> 8` `R1CS` constraints** (saving **`15,360` constraints per `Keccak-f[1600]`**); `KoalaBear` $`\mathbb{F}_{p^4}`$ **`16 -> 9 Plonky3 -> 8` `R1CS` witness mults**; `EVM U256` **`16 -> 9 -> 7` `R1CS` mults (Toom-4)**; `EIP-197` $`\mathbb{F}_{p^3}`$ **`9 -> 6 -> 5` `R1CS`**; `Binius` $`\mathbb{F}_{2^4}`$ **`16 -> 9` `AND`s + `20` shared XORs**; `RV32I` mux `24 -> 20 -> 7`; `RV32IM` decode `64 -> 44 -> 24`; `leanISA` branch `26 -> 14 -> 4`.

### 3.4 Living *E. coli* `Cello` DNA, Verilog RTL, `MCSP`, Kerr Black Holes, & Blind `CCSD`
- **`Cello` Living DNA (`<= 12` Repressor Toxicity Wall)**: `Greedy + FRAIG` `5/6` viable (`0xF601` lethal at `15`); **`Simmy` `6/6` (`100%`) viable (`11` on `0xF601`)** + `24 -> 12` 6-gene GRN.
- **Verilog & `MCSP`**: Knuth `MAJ_5` (`10`), Boyar–Peralta `Popcount_5` (`3` `AND`s) & `GF(2^4)` S-box (`5` `AND`s), and Yablonski/Khrapchenko `PARITY_6` (`40`-leaf formula vs. `15`-gate DAG).
- **4D Kerr `(K, *RR)`**: `54,713 -> 87` bits (`628.9x`), inventing Carter's $`a_1 := a\cos\theta`$ and $`a_2 := M^2(r^2 + a_1^2)^{-6}`$:

```math
K = 48\,a_2\,(r^2 - a_1^2)\!\left((r^2 - a_1^2)^2 - 16\,r^2 a_1^2\right), \qquad *RR = 96\,a_2\,r\,a_1\,(3r^2 - a_1^2)(r^2 - 3a_1^2)
```

- **100% Blind `CCSD` Quantum Chemistry (`O=10, V=50`)**: `1.918 × 10¹²` (Raw) → `1.736 × 10⁹` (Unhandicapped Greedy) → **`1.416 × 10⁹` FLOPs (`Simmy`, blindly inventing all 4 Stanton–Gauss intermediates)**.

### 3.5 Two-Part MDL X-Ray of the Nov 2026 Lean 4 RH Proof (`lsernau/grh-lean`)

| Metric | `grh/` (Original) | `grh-compact/` (Golfed) | Delta / Ratio | Two-Part MDL Diagnosis |
|---|---|---|---|---|
| Active Lean LoC | `299,902` | `76,149` | **`-74.61%` (`3.94x` fewer LoC)** | Minimized 1-Part $`L_{\mathrm{source}}(P)`$ alone |
| Named Declarations $`\lvert\mathcal{D}\rvert`$ | `23,839` | `10,958` | **`-12,842` decls (`-55.27%`)** | Destroyed shared dictionary (`271k -> 90k` `.const` refs) |
| `have` / `calc` Steps | `35,388` / `2,550` | `4,391` / `4` | **`8.06x` / `637.5x` erased** | Replaced by `simp_all` (`16.7x`), `<;>` (`10.9x`), `grind` (`6.0x`) |
| **`lean4export` Kernel DAG** | **`4.49 GB`** | **`5.17 GB`** | **`+680 MB` (`+15.14%` bloat)** | `4.54x` more kernel bytes/LoC; cured **`2.18x`** (`10,423 -> 4,778` DAG) in Lean 4.36 |

---

## 4. *Principia Ex Ignorantia*: First Bounded Peek From Peano Vacuum (`peano_sandbox`)

Starting at line 1 with bare **`prelude`** in Lean 4.36.0 (`PNat.zero`, `PNat.succ`, `PNat.rec`, `MyEq`—zero `Init` imports, zero tactics, zero axioms), we evolved **36 isolated Parallel Universes** under the exact self-delimiting kernel file energy:

```math
E(\mathcal{T}; \Phi_k) = \sum_{c_i \in \mathcal{D}} \left[L^*(r_i+1) + L_{\mathrm{DAG}}(d_i \mid \Sigma_{i-1}) + \Pi_0(r_i)\right] + \sum_{\ell_j \in \mathcal{L}} L_{\mathrm{DAG}}(\psi_j, \pi_j \mid \Sigma_{\mathcal{D},\mathcal{L}_{<j}}) + \lambda_{\mathrm{data}}\sum_{m=1}^M \left[L_{\mathrm{DAG}}(\tilde{\phi}_m \mid \Sigma_{\mathcal{D}}) + L_{\mathrm{proof}}(\phi_m \mid \mathcal{T})\right]
```

with **Robbins–Monro (1951)** stochastic approximation tuning dimensionless log-horizon ratios $`\theta_r = \ln(H_{r+1}/H_r)`$ toward `30%` replica-exchange acceptance during warmup before freezing Detailed Balance:

| Curvature `ν` | Epistemic Law | Droplet Viable Core | Swap Rate (`Pre` → `Post` Robbins) | Mean Final Energy `E` |
|---|---|---|---|---|
| `ν = 0.00` | Exponential `Gibbs` | `100.0%` | `34.7%` → **`23.9%`** | `3,971.38` bits |
| **`ν = 0.50`** | **Self-Dual `TOI` Droplet** | **`5.6%`** (`94.4%` bloat amputated) | `3.3%` → **`14.0%`** (`4.2x` boost) | **`3,866.90` bits (`-104.5` vs. Gibbs)** |
| `ν = 0.90` | Hard Cliff Droplet | `5.1%` | `8.1%` → **`11.7%`** | `3,960.37` bits |

All **`1,485` emitted `prelude` declarations** verified in Lean 4.36.0's C++ kernel in **`2.012 s`** (`0` axioms), revealing spontaneous selection of Peano's 1889 `1`-based semigroup operation `succ_add(x, y) = x + y + 1` once trivial `0 + x = x` wrappers are pruned!
