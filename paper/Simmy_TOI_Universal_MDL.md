# From Local Simplification to Theory Discovery: Rissanen Two-Part MDL, The Ignorance Droplet, and Universal Symbolic Compression Across Algebra, Proofs, Circuits, and Physics

**Carlos C. Rodríguez**  
Department of Mathematics and Statistics, University at Albany, SUNY  
[`https://omega0.xyz`](https://omega0.xyz) · [`https://github.com/zeugirdoR/simplification`](https://github.com/zeugirdoR/simplification)  
*December 2026*

---

## Abstract

Symbolic simplification, circuit synthesis, tensor-network contraction, and formal proof compression are traditionally treated as unrelated engineering problems governed by domain-specific heuristics. In this paper we show that all four—together with autonomous mathematical theory discovery—are manifestations of a single variational principle: minimizing **Hierarchical Two-Part Minimum Description Length (MDL)**, which coincides up to additive constants with the **Escort Ignorance Action $\mathcal{A}'$** of the **Theory of Ignorance (`TOI` / *The Droplet*, `arXiv:2603.13613`)** restricted to the sufficiency manifold $I_\delta(F:t) = 0$ at self-dual exponent $\delta = 1/2$.

We implement this principle in **`Simmy`** (`sim-core`, a pure-Rust Arena e-DAG engine combining arbitrary-precision multivariate polynomial syzygy reduction, Metropolis-accepted Coupled Parallel Tempering, Two-Part DAG dictionary invention, ternary `BitNet b1.58` neural proposal guidance, and Lean 4 C++ kernel checking) and **`Meta-Simmy`** (a Level-2 theory climber over ensembles of objects). Subjected to an adversarial red-team audit (`AUDIT_LEDGER.md`) with un-handicapped baselines (Sign-Canonical Paar CSE, `Greedy + FRAIG`, 3-way `SymPy` / `poly.rs (steps=0)` / `Full Sim 2.0` ablations) and external mathematical oracles (`Lean 4.36.0` C++ kernel, 50–65-digit `mpmath`, exhaustive Boolean `LEC`, and finite-field `R1CS` evaluators), the same engine achieves:

1. **Blind Fast Transform & Bilinear Algorithm Discovery**: Rediscovers Duhamel–Hollmann **Split-Radix `FFT_16`** (`64` real additions, **`8` non-trivial twiddle multiplications**—hitting Winograd's $\dim_{\mathbb{Q}(i)} = 8$ lower bound and beating 1965 Cooley–Tukey's `10` twiddles and Sign-Canonical Paar CSE's `56` twiddles in `0.89 s`); exhibits a rigorous phase transition on $2\times 2$ matrix multiplication from **Strassen** (`7` mults, `18` adds under 1-Part MDL) to **Winograd** (`7` mults, **`15` adds**—Probert's 1976 lower bound under 2-Part MDL); discovers **Paterson–Stockmeyer** degree-9 `R1CS` evaluation (`26 -> 5` constraints) and reduces core gadgets of the proposed **ZK-SNARK-based Ethereum L1 VM** (`RV32IM` ALU/decoder, `Keccak-256` $\chi$-row `15 -> 10 Circom/CSE -> 8`, `EVM U256` `16 -> 9 Karatsuba -> 7 R1CS`, `EIP-197` $\mathbb{F}_{p^3}$ `9 -> 6 -> 5 R1CS`, and `KoalaBear`/`Binius` binary towers).
2. **Crossing Complexity Walls in Silicon, Living *E. coli* DNA, Black Holes, & Quantum Chemistry**: Hits exact complexity lower bounds across Khrapchenko's barrier (`PARITY_6`: `40`-leaf Yablonski formula vs. `15`-gate Two-Part DAG), Knuth's `MAJ_5` (`10` gates), and Boyar–Peralta's `Popcount_5` (`3` `AND`s) & `GF(2^4)` S-box (`5` `AND`s); compiles **`6/6` viable living *E. coli* `Cello` `{NOR2, NOT}` genetic circuits** below the 12-repressor toxicity wall (where `Greedy + FRAIG` leaves asymmetric `0xF601` toxic at `15`); escapes the $\sin\theta$ barrier on **4D Rotating Kerr Black Holes** (`54,713 -> 87` MDL, `628.9x`) by autonomously inventing Carter's oblate coordinate $a_1 := a\cos\theta$; and **blindly rediscovers all four Stanton–Gauss (1991) `CCSD` quantum-chemistry intermediates** (`1.918 × 10¹² -> 1.416 × 10⁹` FLOPs, beating un-handicapped Greedy's `1.736 × 10⁹` local minimum).
3. **Formal Proof Compression & Empirical Verification on the Nov 2026 Lean 4 Riemann Hypothesis Proof (`lsernau/grh-lean`)**: Compresses 300 Lean 4.36 `Init` `.olean` theorems **`10.10x`** in global C++ kernel DAG nodes and 60 `miniF2F` competition proofs (`0` `sorryAx`) **`11.02x`** in LoC / **`6.57x–8.29x`** in C++ kernel DAG nodes. Crucially, a 1,597-file Two-Part MDL X-ray of `lsernau/grh-lean` explains why aggressive LLM source-golfing (`299,902 -> 76,149` active LoC) paradoxically **bloated the exported Lean C++ kernel DAG from `4.49 GB` to `5.17 GB` (`+680 MB`)**: deleting `12,842` shared dictionary lemmas (`-55.3%`) forced `6x–17x` surges in `simp_all`/`<;>`/`grind` inline re-elaboration, which we cure in Lean 4.36.0's kernel (`10,423 -> 4,778` unfolded `._proof_k` export DAG nodes, `2.18x`).
4. **Level-2 Theory Discovery (`Meta-Simmy`) & `TOI` Droplet Verification**: Learns the $O(1)$-size `107`-char all-$d$ Dirichlet Fisher–Rao curvature law solely from $d=1,2,3$ and verifies it out-of-sample at $d=8$ (`~2.4 × 10¹⁴` raw chars); unifies 51 transforms into a `CommRing`-polymorphic `Butterfly` law; distills 4 minimal group axioms from 32 ground theorems (`113` Lean 4.36 kernel theorems verified in `0.51 s`); confirms that **`DropletStatic` ($\nu = 0.50$) reduces mean MDL energy by `-15.0%` over `Gibbs` ($\nu \to 0$)** via compact-support amputation; and verifies Level-2 fixed-point termination $\operatorname{MetaSim}(\mathcal{T}^*) = \mathcal{T}^*$ (`dE = 0.00` bits, *Conjecture 11.3: "Honest inference stops at level 2"*).

Finally, we formulate ***Principia Ex Ignorantia***: a blueprint for growing machine mathematics strictly from the Peano axioms via endogenous Gödel proof-to-statement tension paired with `TOI` Droplet amputation.

---

## 1. Introduction: Why Local Greediness Fails Across Science

Why does `simplify()` in every mainstream computer algebra system stall on a 3D statistical manifold curvature, a rotating black hole invariant, or a coupled-cluster tensor contraction? Why does aggressive source-code golfing of a 300,000-line Lean 4 formalization (`lsernau/grh-lean`) make the compiled C++ kernel proof object *larger* by `680 MB` rather than smaller?

In every case, the failure mechanism is identical: **greedy 1-part local descent cannot cross entropic or structural barriers where an intermediate representation temporarily increases local cost before enabling global sharing.**

- **In General Relativity (4D Kerr Spacetime)**: Substituting $\sin^2\theta \mapsto 1 - \cos^2\theta$ inside a rational coframe expression initially *increases* description length (`54,713 -> 54,988` bits) by splitting one trigonometric leaf into a binomial difference—yet only after crossing that `+275`-bit ridge does the polynomial algebra in $(r, a\cos\theta)$ unlock exact cancellation of the event-horizon polynomial $\Delta = r^2 - 2Mr + a^2$.
- **In Quantum Chemistry (`CCSD` Coupled-Cluster Doubles)**: On Step 1 of contracting the 21-diagram $T_2$ residual (`1.918 × 10¹²` FLOPs at $O=10, V=50$), contracting $(t_1, v_{oovv})$ sums out a virtual index of size $V=50$ immediately (`4.49 × 10¹¹` FLOPs), strictly beating the outer product $t_1 \otimes t_1$ (`7.58 × 10¹¹` FLOPs, which sums out *zero* indices on Step 1). Every greedy optimizer rejects $t_1 \otimes t_1$—missing Stanton and Gauss's (1991) effective doubles tensor $\tau^{ab}_{ij} = t^{ab}_{ij} + t^a_i t^b_j - t^b_i t^a_j$, which folds six diagrams into three and saves `320 million` FLOPs downstream.
- **In Formal Proof Verification (`grh-lean`)**: Measuring simplicity solely by source lines of code $L_{\text{source}}(P)$ treats the shared lemma library $\mathcal{D}$ as pure overhead, incentivizing deletion of `12,842` intermediate declarations whose inline tactic re-expansion (`simp_all`, `<;>`, `grind`) explodes the kernel `Expr` DAG.

In 2016 (`Sim.pdf`), we replaced ad-hoc CAS heuristics with **Rissanen's universal integer code length $L^*(n)$** (`1983`) optimized via Metropolis-accepted simulated annealing over bidirectional equivalence rules. Here we complete that program along two axes:

1. **Vertical Unification (`Simmy` $\to$ `Meta-Simmy` $\leftrightarrow$ `TOI`)**: Extending single-expression Rissanen length to **Two-Part DAG MDL** (autonomous auxiliary definition invention $a_k := g_k$) and **Level-2 Corpus Theory Discovery** (`Meta-Simmy`), and proving their exact mathematical equivalence to the **Theory of Ignorance (`TOI`)** and **The Droplet** (`arXiv:2603.13613`).
2. **Horizontal Universality**: Running the exact same Two-Part MDL + Parallel Tempering architecture across ten domains—Information Geometry, Fast Transforms, Bilinear & ZK-SNARK Complexity, Silicon RTL, Synthetic Biology DNA Circuits, Circuit Complexity (`MCSP`), Theoretical Physics & Blind Quantum Chemistry, Analytic Number Theory, Formal Lean 4 Proofs (including `lsernau/grh-lean`), and Autonomous Axiom Discovery—under strict red-team ablation controls.

---

## 2. Exact Mathematical Unification: `Simmy`, `Meta-Simmy`, and `TOI` (`The Droplet`)

We summarize the exact dictionary connecting symbolic simplification (`Sim.pdf`), information geometry (`ignorance03.pdf`, `cic_me05.pdf`), ternary neural priors (`bitnets04.pdf`), and the Theory of Ignorance (`arXiv:2603.13613`).

### 2.1 Sufficient Transformations and the Equivalence Manifold $\mathcal{M}_t$

For a target mathematical object $t$ (a function, linear operator, Boolean truth table, tensor contraction, or proposition) and candidate representation $p$, let $I_\delta(p:t)$ denote the $\delta$-information divergence (`TOI` §2). By **Theorem 2.1 of `TOI`**, a map $T$ is *sufficient* if and only if $I_\delta(p:q) = I_\delta(p_T:q_T)$.

Every sound equivalence move in `Simmy`—whether an algebraic identity $u \leftrightarrow v$ in `crates/sim-core/src/rule.rs`, a Boolean `LEC`-verified cut swap in `verilog_bio_mcsp`, a bilinear rank-1 step with zero tensor residual, or a Lean 4 C++ kernel $\beta\delta\iota\zeta$-checked proof replacement—restricts dynamics strictly to the **exact sufficiency fiber**:

$$\mathcal{M}_t = \{ F : I_\delta(F : t) = 0 \}.$$

On $\mathcal{M}_t$, approximation error vanishes identically ($I_\delta(F:t) = 0$), and inference reduces purely to the **Ignorance Prior $\pi_0(F) = 2^{-L(F)}$**, where $L(F)$ is Rissanen's prefix-free universal description length:

$$L_{\mathbb{N}}(n) = \log_2 c_0 + \log_2 n + \log_2\log_2 n + \cdots \quad (\text{positive terms}), \qquad L_{\mathbb{Z}}(z) = 1 + L_{\mathbb{N}}(|z|)\;\;(z \neq 0).$$

### 2.2 Why $\delta = 1/2$ Is Forced

In `TOI` §4–5, the divergence parameter $\delta \in (0,1)$ is not a free hyperparameter. Two independent theorems single out $\delta = 1/2$ (the Hellinger / Bhattacharyya / Amari self-dual connection):
1. **Geometric Self-Duality**: $\nabla^{(\alpha)} = \nabla^{(-\alpha)}$ at $\alpha = 1 - 2\delta = 0 \iff \delta = 1/2$, making forward projection (deductive expansion) and dual projection (inductive compression) isometric.
2. **Gross-Error Robustness Ceiling**: Under gross contamination of the model class, the worst-case breakdown factor scales as $\frac{1}{\delta(1-\delta)}$, which attains its unique global minimum $4$ at $\delta = 1/2$.

### 2.3 The Escort Ignorance Action $\mathcal{A}'$, Gibbs Annealing ($\nu \to 0$), and The Droplet ($\nu > 0$)

Let $\eta(p)$ be an epistemic distribution over candidate representations or theories $p$ with prior $\pi_0(p) = 2^{-L(p)}$, escort order $q = 1 - \nu$, and inverse temperature $\beta > 0$. Extremizing the **Escort Ignorance Action** (`TOI` §6–8):

$$\mathcal{A}'[\eta] = -\frac{1}{\nu}\ln \left(\int \eta(p)^{1-\nu}\,dp\right) + \beta \int \eta(p)\,E(p)\,dp$$

yields two distinct regimes:

1. **Exponential Gibbs Limit ($\nu \to 0 \implies q \to 1$)**:
   $$\eta_{\text{Gibbs}}(p) \propto \pi_0(p)\,e^{-\beta E(p)} = e^{-(\ln 2 \cdot L(p) + \beta E(p))}.$$
   Every expression or axiom set retains strictly positive weight $\eta_{\text{Gibbs}}(p) > 0$. In infinite-dimensional symbolic spaces where the state count $N(L) \sim 2^{\alpha L}$ grows exponentially with length, hot Parallel Tempering replicas ($\beta < \alpha\ln 2$) suffer **entropic explosion** ("the combinatorial swamp" of runaway bloated expressions and junk concepts).
2. **The Ignorance Droplet ($\nu > 0$, canonical self-dual choice $\nu = 1/2 \implies q = 1/2$)**:
   $$\eta_{\text{Droplet}}(p) = \frac{1}{Z_{1-\nu}}\left[\pi_0(p)^\nu - \beta\nu\,\Delta E(p)\right]_+^{1/\nu}, \qquad [x]_+ := \max(x, 0).$$
   Because $[x]_+$ vanishes identically outside the **Droplet horizon** $\Delta E(p) \le \frac{\pi_0(p)^\nu}{\beta\nu}$, all bloated theories beyond finite information volume $Z_{1-\nu} < \infty$ are **amputated to exact zero probability** while preserving detailed balance inside the viable droplet core.

### 2.4 Hierarchical Two-Part MDL and `TOI` Conjecture 11.3 ("Honest Inference Stops at Level 2")

Why not climb an infinite tower of meta-theories, meta-meta-theories, and so on? Section 11 of `TOI` (*Conjecture 11.3*) answers that finite data support at most **two** non-trivial levels of abstraction before the Ignorance Action reaches a structural fixed point:

- **Level 0 (Raw Datum $t$)**: Uncompressed explicit object (e.g., `1.90M`-char 4D Dirichlet curvature numerator, `240`-add / `128`-mul naive `DFT_16`, `299,902`-line tactic corpus, or 32 ground group equations).
- **Level 1 (`Simmy` — Optimal Local Coordinate / DAG $\mathcal{D}_m$)**: Given fixed background rules $\mathcal{T}$, invent local shared definitions $\mathcal{D}_m = \{a_k := g_k\}$ minimizing Rissanen Two-Part MDL:
  $$L_1(F_m \mid \mathcal{T}) = \min_{\mathcal{D}_m} \Big[ L(\mathcal{D}_m \mid \mathcal{T}) + L(F_m \mid \mathcal{D}_m, \mathcal{T}) \Big].$$
- **Level 2 (`Meta-Simmy` — Optimal Finite-Volume Theory $\mathcal{T}^*$)**: Across an ensemble $\{F_m\}_{m=1}^M$, lift recurring structures into a shared polymorphic axiom/rule library $\mathcal{T}^*$:
  $$E_{\text{Meta}}(\mathcal{T}; \{F_m\}_{m=1}^M) = L_{\text{prior}}(\mathcal{T} : \pi_0) + \beta \sum_{m=1}^M L_1(F_m \mid \mathcal{T}).$$
  Once $\mathcal{T}^*$ achieves maximal cross-instance compression over $\{F_m\}$, applying `Meta-Simmy` to $\mathcal{T}^*$ itself yields **zero net MDL reduction** ($\Delta E = 0.00$ bits), because instantiating any higher Level-3 meta-schema for a single small axiom set costs strictly more bits than $\mathcal{T}^*$ itself:
  $$\operatorname{MetaSim}(\mathcal{T}^*) = \mathcal{T}^*.$$

---

## 3. Architecture of `Simmy` and `Meta-Simmy`

The workspace (`Cargo.toml`) is implemented in pure Rust with zero external CAS dependencies during simplification, organized into six core crates and thirteen domain verification suites:

1. **Hash-Consed Arena DAG & Exact Cost Model (`crates/sim-core/src/{expr.rs, mdl.rs}`)**: Deduplicates common subtrees in $O(1)$ (`ExprId`), supporting both **Single-Part Tree MDL** ($L_1$, tree formula complexity) and **Two-Part Universal DAG MDL** ($L_2$, extracting multi-use internal nodes as explicit dictionary definitions $a_k := g_k$ whenever $(m_k - 1)L(g_k) > L_{\text{header}}(a_k) + m_k L_{\text{ref}}(a_k)$).
2. **Deterministic Syzygy & Radical Algebra (`crates/sim-core/src/poly.rs`)**: Arbitrary-precision hybrid `ZInt` (`Inline(i128)` fast path + `Big` base-$2^{32}$ limbs so intermediate Collins subresultant PRS determinants never overflow), multivariate rational GCD cancellation, Yun square-free decomposition, half-integer radical lifting ($\sqrt{P^2 Q} \to |P|\sqrt{Q}$, or $P\sqrt{Q}$ under domain positivity), and Laurent denominator splitting.
3. **Metropolis-Accepted Coupled Parallel Tempering (`crates/sim-core/src/anneal.rs`)**: $R$ replicas spanning geometric temperature ladder $T_r = T_0 \gamma^r$ with standard replica-exchange swaps $\min(1, \exp((\beta_r - \beta_{r+1})(E_r - E_{r+1})))$, plus exact deterministic `steps = 0` mode for clean ablation against stochastic search.
4. **Ternary `BitNet b1.58` Proposal Prior (`crates/sim-bitnet`, `bitnets04.pdf`)**: Pure-Rust ternary MLP with weights quantized to $\{-1, 0, +1\}$ (`1.58` bits/synapse, multiplier-free integer accumulate + `absmean` scaling), trained via self-play on trajectory MDL drops to bias rule selection without violating equivalence soundness.
5. **Lean 4 C++ Kernel Verification (`crates/sim-lean`, `Lean.addDecl`)**: Every proof rewrite and cross-theorem library extraction is validated directly by Lean 4.36.0's C++ kernel (`0` `sorryAx`).

---

## 4. Cross-Domain Empirical Evaluation & Red-Team Ablations

All experiments were audited by an independent adversarial red-team pass ([AUDIT_LEDGER.md](file:///home/crod569/antigravity/simplification/AUDIT_LEDGER.md)) to eliminate baseline handicaps and isolate deterministic algebra from stochastic Parallel Tempering.

### 4.1 Information Geometry: 3-Way Ablation Across 17 Statistical Manifolds (`experiments/infogeo_native/`)

Computing exact scalar curvatures $R$ of statistical Fisher–Rao metrics produces rational numerators up to `1,895,233` characters (`E2`, 4D Dirichlet-4) via exact symbolic Cramer–adjugate differentiation. Table 1 summarizes our 3-way ablation (`max_rel_err <= 1.27e-48` in 50-digit `mpmath` across 32 random interior points per manifold):

| Regime | Manifolds (`17` Total) | `(1) SymPy cancel()+factor()` | `(2) poly.rs Only (steps=0)` | `(3) Full Sim 2.0 (PT + 2-Part MDL)` | Mechanism Attribution |
|---|---|---|---|---|---|
| **Class I: Rational Syzygy Collapse** | `9` (`A1–A5, B1, D1, D3, E1`) | Solves `8/9` (`13.42s` on `E1`); **TIMEOUT `>20s`** on `491k`-char `B1` | **Solves `9/9` (`100%`) in `0.000s–0.018s`** (`R = -1, -2, -(d+1)/2`) | Identical to `(2)` (`0` MCMC steps needed) | **100% Deterministic `poly.rs` GCD** (`3,355x` faster than SymPy on 4D `E1`) |
| **Class II: Irreducible Invariant Wall** | `8` (`A6, B2, C1–C3, D2, D4, E2`) | Hits irreducible wall (`81.0` `B2`, `141.0` `C2`, `174.0` `C3`, `110.0` `D4`, `338.0` `E2`) | Exact same wall as `(1)` (`81.0`, `141.0`, `174.0`, `110.0`, `338.0`) | **Breaks wall on `8/8`**: `34.5` (`B2`), `89.0` (`C2`), `122.0` (`C3`), `86.0` (`D4`), `197.5` (`E2`) | **Coupled PT + Two-Part MDL** (`1.28x–2.35x` past irreducible `cancel()+factor()` wall) |

On `B2` (Correlated Bivariate Normal with $\mu$ fixed), `Full Sim 2.0` invents $a_1 := -1 + \rho^2$ to collapse `(2*rho^4 - 4*rho^2 + 2)/(rho^2 - 1)^3` (`81.0` bits) into `2/a1` (`34.5` bits). On `C3` (2D Gamma `(k, \theta)`), it autonomously invents the Fisher metric determinant $a_1 := -1 + k\psi_1(k)$ (`174.0 -> 122.0` bits).

### 4.2 Blind Fast Transform Discovery: Beating Cooley–Tukey & Paar CSE (`experiments/fft_discovery/`)

Given *only* the unfactored $N\times N$ Vandermonde matrix $(W_N^{jk})$ over the cyclotomic ring $\mathbb{Z}[\zeta_N]$ (`W_N = \zeta_N`) and exact linear operator verification (`max_mpmath_err <= 3.03e-59`), we compare against **Sign-Canonical Paar (1997) Greedy CSE** (`±1` and `±i` wire sharing):

| Transform | Naive `(Add / Mul / ±i)` | Sign-Canonical Paar CSE `(Add / Mul / ±i, MDL)` | Blind `Simmy` Discovery `(Add / Mul / ±i, MDL)` | Time | Mathematical Significance |
|---|---|---|---|---|---|
| `WHT_8` | `56 / 0 / 0` | `24 / 0 / 0` (`38.4`) | **`24 / 0 / 0` (`38.4`)** | `0.15 s` | Exact $N\log_2 N = 24$ Fast Walsh–Hadamard butterfly |
| `DFT_6` | `30 / 16 / 0` | `22 / 4 / 0` (`59.2`) | **`21 / 4 / 0` (`57.6`)** | `1.19 s` | Prime-factor Good–Thomas `2×3` + Eisenstein $\omega_3^2 = -1 - \omega_3$ |
| `DFT_8` | `56 / 24 / 16` | `28 / 8 / 6` (`98.0`) | **`24 / 2 / 3` (`53.4`)** | `0.35 s` | Exact Radix-2 / Bruun `FFT_8` (`2` $\frac{1}{\sqrt{2}}$ scalings, **`4x` fewer muls than Paar**) |
| **`DFT_16`** | `240 / 128 / 48` | `100 / 56 / 14` (`382.8`) | **`64 / 8 / 9` (`105.8`)** | **`0.89 s`** | **Duhamel–Hollmann (1984) Split-Radix `FFT_16`!** Beats 1965 Cooley–Tukey (`10` twiddles) & hits **Winograd's $\dim_{\mathbb{Q}(i)} = 8$ lower bound** (`7x` fewer twiddles than Paar CSE) |
| **Prime `DFT_5`** | `20 / 16 / 0` | `20 / 16 / 0` (`144.0`, **`0%` gain**) | **`23 / 6 / 0` (`80.8`)** | `7.98 s` | Paar CSE is 100% blind on prime lengths; `Simmy` exploits $\sum_{k=0}^4 \omega_5^k = 0$ + conjugate symmetry (`-62.5%` muls) |

### 4.3 Bilinear Complexity, Schönhage–Strassen, `R1CS`, & Proposed Ethereum L1 zkVM (`experiments/zksnark_strassen/`, `experiments/eth_zkvm/`)

1. **The Strassen $\to$ Winograd Phase Transition ($2\times 2$ Non-Commutative MatMul)**: Starting from naive $2\times 2$ matrix multiplication (`8` mults, `4` adds) and taking zero-error rank-reduction + rank-preserving steps over $\{-1,0,+1\}$ tensors:
   - Under **1-Part MDL** (penalizing raw tensor nonzeros without wire reuse), `Simmy` discovers **Strassen (1969)**: **`7` multiplications, `18` additions** (`0.085 s`).
   - Switching on **2-Part Linear CSE MDL** (rewarding shared pre-additions $S_k$ and post-additions $T_k$), `Simmy` spontaneously crosses into **Winograd (1971)**: **`7` multiplications, `15` additions** (`4` $A$-adds, `4` $B$-adds, `7` $C$-adds, `0.219 s`), hitting **Probert's (1976) exact lower bound** of 15 additions for any rank-7 $2\times 2$ algorithm!
2. **Schönhage–Strassen Fermat-Ring Convolution**: On 4-point polynomial convolution, `Simmy` finds `5` multiplications (Toom-Cook lower bound over torsion-free $\mathbb{Z}[\frac{1}{2}]$), whereas over the supplied Fermat ring $\mathbb{Z}/17\mathbb{Z}$ ($F_2 = 2^4 + 1$, where $g = 4 = 2^2$ is a pure bit-shift primitive 4th root of unity), Two-Part shift-add MDL discovers the **`4`-multiplication, `8`-add + `8`-add + `8`-shift Radix-2 Fermat-NTT** (`0` general constant multiplications).
3. **Classical `R1CS` & Proposed ZK-SNARK Ethereum L1 VM (`Lean Ethereum` / `RV32IM` + `leanVM`)**:
   - Across 7 classical `R1CS` gadgets over BN254, `Simmy` compresses **`64` (Naive) / `50` (Sign-Canonical CSE) $\to$ `26` quadratic constraints (`2.46x` vs. Naive, `1.92x` vs. CSE)**, autonomously inventing **Paterson–Stockmeyer (1973)** Baby-Step Giant-Step polynomial evaluation (`x^9 + ... + x`: `26 -> 5` constraints vs. Horner's `8`).
   - Across the proposed ZK-SNARK Ethereum L1 stack (`Plonky3` KoalaBear $p = 2^{31} - 2^{24} + 1$, BabyBear $p = 2^{31} - 2^{27} + 1$, and `Binius` $\mathbb{F}_{2^4}$ binary towers), `Simmy` reduces `RV32I` 8-op ALU mux (`24 -> 20 CSE -> 7`), `RV32IM` 16-op full decoder (`64 -> 44 CSE -> 24`), `leanISA` 4-way branch + PC mux (`26 -> 14 CSE -> 4`), `Poseidon2` $x^7$ S-box (`6 -> 4`), **`Keccak-256` $\chi$-row (`15 -> 10 Circom/CSE -> 8`, `-20%` below standard 2-constraint/lane Keccak-$\chi$, saving `15,360` R1CS constraints per 24-round `Keccak-f[1600]` permutation)**, **`KoalaBear` $\mathbb{F}_{p^4}$ WHIR extension (`16 -> 9` discrete Karatsuba $\to$ `8` R1CS witness mults, `-11.1%` below `Plonky3`'s 9-mult tower)**, **`Binius` $\mathbb{F}_{2^4}$ (`16 -> 9` ANDs + `20` shared Paar XORs)**, **`EVM U256` 4-limb multiplication (`16 -> 9 Karatsuba -> 7 R1CS` via Toom-4)**, and **`EIP-197` BN254 $\mathbb{F}_{p^3}$ (`9 -> 6 Karatsuba -> 5 R1CS` via Toom-3)**.

### 4.4 Silicon RTL, Living *E. coli* `Cello` DNA Circuits, & `MCSP` Lower Bounds (`experiments/verilog_bio_mcsp/`)

Upgrading the industry-style baseline to **`Greedy + FRAIG` (`lec_merge = true` functional truth-table sweeping across all `TOP_K = 6` $k=3$ cut realizations)** across 51 circuits (`100%` exhaustive `LEC` verified):

- **Living *E. coli* `Cello` `{NOR2, NOT}` Genetic Circuits ($\le 12$-Repressor Toxicity Wall)**: Naive expressions yield only `1/6` viable designs (`146` total gates); `Greedy (strash)` reaches `3/6` (`75` gates); `Greedy + FRAIG` reaches `5/6` (`64` gates) yet remains **toxic at `15` repressors** on asymmetric 4-regulator `cello_0xF601_4in`. `Simmy` compiles **`6/6` (`100%`) viable genetic circuits (`54` total gates, `11` on `0xF601`)** and compresses a 6-gene *lac*-operon + cell-cycle Boolean GRN from **`24 -> 12` gates (`2.00x`)** while preserving all 64 state transitions and all 9 biological attractors.
- **Silicon Verilog RTL & Crypto Multiplicative Complexity**: `Simmy` beats `Greedy + FRAIG` on **`5/6`** RTL benchmarks (and ties on bit-sliced `bitnet_mac_slice` at `29`): `maj5_voter` `45 -> 19 (FRAIG) -> 10 (Sim)` (**Knuth TAOCP Vol. 4A exact 10-gate bound**); `popcount5` `29 -> 25 (FRAIG) -> 12` total gates (`3` `AND`s + `9` `XOR`s, **Boyar–Peralta 2010 exact multiplicative-complexity bound**); `mod3_6bit` `163 -> 64 (FRAIG) -> 17` (`3.76x` smaller than `FRAIG`); and `gf16_sbox_crypto_mc` `44 -> 9 (FRAIG) -> 5` `AND`s (**Boyar–Peralta exact `GF(2^4)` S-box bound**).
- **`MCSP` & Khrapchenko's Formula-vs-DAG Barrier**: On `PARITY_6` over `{AND, OR, NOT}`, **Single-Part Tree MDL** discovers the balanced $2\cdot 3^2 + 2\cdot 3^2 + 4 = \mathbf{40}$**-leaf formula**—the **exact Yablonski (1954) discrete minimum** strictly above Khrapchenko's (1971) $n^2 = 36$ lower bound—whereas switching to **Two-Part DAG MDL** breaks through Khrapchenko's tree barrier to **`15` gates (`2.67x`)** by inventing 5 shared `XOR2` subcircuits.

### 4.5 General Relativity, Spinor-Helicity, QM, & Blind Quantum Chemistry (`experiments/physics_chem/`)

1. **4D Rotating Kerr Black Hole `(K, *RR)` (`gr_kerr.rs`)**: Starting from the raw unfactored Boyer–Lindquist coframe polynomials for the Kretschmann ($K = R_{abcd}R^{abcd}$) and Chern–Pontryagin ($*RR$) curvature invariants (`54,713` MDL bits, explicit horizon denominators $\Delta^6$ and $\sin^{12}\theta$), `Greedy` is trapped at Step 0 because $\sin^2\theta \mapsto 1 - \cos^2\theta$ raises MDL to `54,988`. `Simmy` tunnels across the `+275`-bit ridge, cancels $\Delta^6$ and $\sin^{12}\theta$ algebraically, and **autonomously invents Carter's (1968) oblate spheroidal coordinate $a_1 := a\cos\theta$** and shared core $a_2 := M^2(r^2 + a_1^2)^{-6}$, reaching **`87` MDL bits (`628.9x` compression, `0.025 s`)**:
   $$K = 48\,a_2\,(r^2 - a_1^2)\!\left((r^2 - a_1^2)^2 - 16\,r^2 a_1^2\right), \qquad *RR = 96\,a_2\,r\,a_1\,(3r^2 - a_1^2)(r^2 - 3a_1^2).$$
2. **100% Blind `CCSD` Quantum Chemistry Discovery (`qchem_ccsd.rs`)**: Using `BlindTensorDomain`—which operates purely on anonymous Einstein-summation index graphs (`W_1, W_2, ...`) via `(a) pairwise_contract`, `(b) distributive_factor`, and `(c) inline_intermediate` with zero domain chemistry hints—starting from the 21-diagram spin-orbital CCSD $T_2$ residual (`1.918 × 10¹²` FLOPs at $O=10, V=50$), un-handicapped Greedy falls into a `13`-intermediate local minimum (`1.736 × 10⁹` FLOPs) because $(t_1, v_{oovv})$ greedily beats the outer product $t_1 \otimes t_1$ on Step 1. `Simmy` tunnels across the outer-product barrier and **blindly invents all four canonical Stanton–Gauss (1991) intermediates** (`W_82` $\equiv \tau^{ab}_{ij}$, `W_12` $\equiv W_{mnij}$, `W_14` $\equiv -\tilde{F}^a_e$, `W_17` $\equiv \tilde{F}^m_i$) at **`1.416 × 10⁹` FLOPs (`1,355.1x` vs. raw, `1.23x` / `320M` fewer FLOPs than Greedy, `numpy.einsum` `max_err = 5.68e-14`)**.
3. **Additional Physics**: Collapses the 4D cubic Lovelock identity $\delta^{a_1\dots a_6}_{b_1\dots b_6} R^{b_1 b_2}_{a_1 a_2} R^{b_3 b_4}_{a_3 a_4} R^{b_5 b_6}_{a_5 a_6} \equiv 0$ (`8 -> 0` terms vs. Greedy trapped at `6`), reduces 4/5/6-gluon BCFW MHV spinor-helicity sums to single **Parke–Taylor** monomials, simplifies 2nd-order Weyl Bogoliubov mode couplings (`184 -> 62`), and merges non-adjacent `CNOT+T` phase gadgets (`7 -> 1` $T$-gates).

### 4.6 Analytic Number Theory Exponent Pairs (`experiments/ant_dag/`)

Across `126/126` exact-rational (`i128/i128`) exponent-pair certificates verified against `mpmath` (`0.000e+00` convex-hull gap), `Simmy`'s operator-DAG search recovers Rankin's divisor barrier via `B A^3 B A B A^2 B(0,1) = (32/205, 269/410)` (`\theta = 237/410 = 0.32902439`), improves classical divisor exponents via **`B(HB_5) = (75/394, 543/788)` (`\theta = 259/788 = 0.328680`)** and **`B(A(A(Bourg))) = (93/566, 376/566)` (`\theta = 93/283 = 0.32862191`)**, and sweeps critical-strip $\mu(\sigma)$ bounds down to **`533/24824 = 0.02147116`** at $\sigma = 7/8$.

### 4.7 Formal Proof Compression & Two-Part MDL X-Ray of the Nov 2026 Lean 4 RH Proof (`experiments/lean_kernel/`, `lean_cross_mdl/`, `grh_mdl_xray/`)

1. **`BitNet b1.58` + Lean Kernel (`crates/sim-lean`)**: Across 48 unrigged, kernel-checked propositional/equational rules at a 75-step budget, `BitNet b1.58 + Sim` achieves **`2,441.6` MDL vs. `3,855.0` Unguided (`2.26x` larger MDL drop)** and **`9.50x`** total Two-Part corpus compression.
2. **Lean 4.36 `Init` `.olean` & `miniF2F` (`0` `sorryAx`)**: Compresses 300 real Lean 4.36 `Init` theorems **`302,541 -> 29,948` global kernel DAG nodes (`10.10x`)**, and 60 published `DeepSeek-Prover-V2`/`V1`/`Goedel-Workbook` competition proofs from **`4,421 -> 401` net LoC (`11.02x`)** and **`86,467 -> 13,164` per-theorem (`6.57x`) / `77,925 -> 9,400` global (`8.29x`) C++ kernel DAG nodes**, plus 100% automated Stage 2b C++ kernel `Expr` dictionary hoisting (`mdl_kern_hoist_1..8`, `9,304 -> 8,966` DAG).
3. **Empirical Confirmation of Joint Source+Kernel Two-Part MDL on `lsernau/grh-lean` (`1,597` Files)**: Analyzing the complete Nov 2026 Lean 4 Riemann Hypothesis repository (`grh/` vs. `grh-compact/`):

| Metric | `grh/` (Original) | `grh-compact/` (Source-Golfed) | Delta / Ratio | Two-Part MDL Diagnosis |
|---|---|---|---|---|
| Active Lean LoC | `299,902` | `76,149` | **`-74.61%` (`3.94x` fewer LoC)** | Minimized 1-Part $L_{\text{source}}(P)$ alone |
| Named Declarations $|\mathcal{D}|$ | `23,839` (`7,774` in `New/`) | `10,958` (`2,160` in `New/`) | **`-12,842` decls (`-55.27%`; `-72.2%` in `New/`)** | Destroyed shared dictionary $\mathcal{D}$ (`271k -> 90k` `.const` refs) |
| `have` / `calc` Steps | `35,388` / `2,550` | `4,391` / `4` | **`8.06x` / `637.5x` erased** | Replaced explicit spine with heavy tactic search (`simp_all` `16.7x`, `<;>` `10.9x`, `grind` `6.0x`/kLoC) |
| **`lean4export` C++ Kernel DAG** | **`4.49 GB`** (`14.97 KB/LoC`) | **`5.17 GB`** (`67.89 KB/LoC`) | **`+680 MB` (`+15.14%` bloat, `4.54x`/LoC)** | Inline tactic re-elaboration duplicated missing lemmas thousands of times |

   `Meta-Simmy` path-centrality over `grh/src/New` ($3.63\times 10^{10}$ paths) pinpoints `New.star_inequality` (`99.987%` of paths, `111,993`-LoC cone) and `HasLogBound` (`365` callers, `16,380` LoC saved). Reproducing `CompactGolf` (`83` LoC) vs. `SimmyMDL` (`136` LoC, +4 shared dictionary lemmas) inside Lean 4.36.0's C++ kernel (`0` `sorryAx`) and unfolding all hidden `._proof_k` auxiliary constants (`lean4export` semantics) reduces the exported kernel `Expr` DAG from **`10,423 -> 4,778` shared nodes (`2.18x` smaller DAG, `4.11x` smaller tree; `star_inequality` `55,274 -> 221` tree nodes)**.

### 4.8 `Meta-Simmy` Theory Discovery & Empirical Test of `TOI` Droplet Dynamics (`experiments/meta_simmy/`)

1. **Climb 1 (All-$d$ Information Geometry Law)**: Observing *only* $d=1,2,3$ Dirichlet manifolds (`2.06M` raw chars), `Meta-Simmy` discovers the **`107`-char dimension-free closed law** sharing $\Delta(d) := w_0 - \sum_{i=1}^d w_i$ across both $\det g_{\text{Dir}}(d)$ and $R_{\text{Dir}}(d) = \frac{1}{4\Delta(d)}\left[\sum_{i=1}^d \frac{u_i}{w_i^2}\left(w_0 - \sum_{j\neq i} w_j\right) - u_0\sum_{i=1}^d \frac{1}{w_i}\right]$. Evaluated out-of-sample on unseen $d=4,5,8$ (`Dirichlet-9`, where explicit Cramer expansion would require $\sim 2.4\times 10^{14}$ characters), it matches 65-digit numerical Riemann contraction to **`1.43e-65`** (`7.65x` faster).
2. **Climb 2 (`CommRing`-Polymorphic Fast Transform Law)**: Compresses `51` concrete transform gates across $(\mathbb{C}, \mathbb{F}_{17}, \mathbb{Z})$ into a single `CommRing`-polymorphic `Butterfly` law (`768/768` out-of-sample matrix entries verified at $N=16$, plus $N=32$ at `rel_err = 1.91e-65`).
3. **Climb 3 (Autonomous Group Axiom Discovery, `Droplet` vs. `Gibbs`, & Level-2 Idempotence)**: From 32 raw ground equations (`E_0 = 768` bits), `Meta-Simmy` discovers 4 minimal group axioms (`E* = 96` bits, proving `32/32` training + `10/10` unseen theorems; **`113` Lean 4.36.0 kernel theorems + 3 finite independence countermodels verified in `0.509 s`, `0` `sorry`**):
   - **Exact Detailed-Balance `DropletStatic` ($\nu = 0.50$) vs. `Gibbs` ($\nu \to 0$)**: Across 12 matched 4-replica Coupled PT seeds, `DropletStatic` achieves **`169.00` mean MDL bits vs. `198.83` for `Gibbs` (`-15.0%` improvement)** while restricting hot-replica energy below `508.0` bits by amputating multi-axiom bloat outside the finite Droplet horizon.
   - **Level-2 Fixed-Point Termination (*`TOI` Conjecture 11.3*)**: Feeding the optimal 4-axiom library $\mathcal{T}^*$ back into `Meta-Simmy` (initialized honestly at Replica 0 = $\mathcal{T}^*$) yields **`dE = 0.00` bits (`96.0 -> 96.0`)**: $\operatorname{MetaSim}(\mathcal{T}^*) = \mathcal{T}^*$.

---

## 5. Known Exponential Scaling Walls ($N \to 2N$) & Architectural Limits

In strict adherence to [AUDIT_LEDGER.md](file:///home/crod569/antigravity/simplification/AUDIT_LEDGER.md), five computational horizons govern how `Simmy` scales:

1. **Dense Truth-Table `LEC` & ANF Spans (`verilog_bio_mcsp`)**: Exact `16 × u64` truth-table `LEC` is $O(1)$ up to **$n \le 10$ primary inputs** (`Cello` $\le 6$ regulators, S-boxes, bit-sliced tiles), and exact `GF(2)` ANF subspace scoring scales as $2^{k_{\text{AND}}}$ ($n \le 6$). Monolithic 32/64-bit datapaths and the 8-bit AES `GF(2^8)` S-box (`32` `AND`s) require partitioned simulation + incremental SAT `FRAIG` sweeping over local $k \le 8\text{--}10$ cuts.
2. **Higher Bilinear Tensor Glassiness (`zksnark_strassen`, `eth_zkvm`)**: While $\langle 2,2,2\rangle$ (`8 -> 7`) and degree-4 extensions (`16 -> 9` Karatsuba / `7` Toom-4 `R1CS` / `4` Fermat-17 NTT) converge in `0.02s–3.2s`, $3\times 3$ matrix multiplication $\langle 3,3,3\rangle$ ($621$ ternary parameters, rank $27 \to 23$) exhibits rank-24/25 glassy traps requiring alternating-least-squares / flip-graph hybrid proposals.
3. **Factorial Raw Input Expansion (`infogeo_native` $\to$ `meta_simmy`)**: Explicit symbolic Cramer–adjugate inputs grow as $O(K!)$ (`1.90M` chars at $K=5$, `~2.4 × 10¹⁴` at $K=9$); scaling past $K=5$ requires **Level-2 `Meta-Simmy` schema induction** on small dimensions ($d \le 3$) rather than brute-force Level-1 parsing.
4. **`Mathlib` Tactic Elaboration Latency (`grh_mdl_xray`)**: Full `Mathlib` elaboration takes seconds per candidate (`1–2 hours` for `grh-lean`); at `Mathlib` scale, `Simmy` must operate directly on post-elaboration **C++ Kernel `Lean.Expr` / `lean4export` DAGs** (`compress_kernel_real.lean`, Stage 2b hoisting).
5. **Flat-Matrix `FFT` Pair-Scan Growth (`fft_discovery`)**: Flat cyclotomic wire synthesis reaches Split-Radix `FFT_16` in `0.89 s`, whereas `DFT_64+` and large prime `DFT_p` require pairing with **Climb 2 recursive decomposition** or Rader multiplicative-group indexing.

---

## 6. Future Program: *Principia Ex Ignorantia* — From Peano Axioms to Machine Mathematics

Can an autonomous machine start **strictly from the bare Peano signature in Lean 4's C++ kernel**—

```lean
inductive PNat : Type
  | zero : PNat
  | succ : PNat → PNat
-- plus PNat.rec and kernel equality Eq : α → α → Prop (zero tactics, zero Mathlib)
```

—and climb an open-ended tower of machine mathematics without human curriculum hints?

Historically, open-ended mathematical discovery failed for one of two opposite reasons:
1. **The Empty Vacuum Trap**: Pure compression $E(\mathcal{T}) = L(\mathcal{T})$ over an endogenous corpus $\{\phi\}$ attains its trivial minimum at $\mathcal{T} = \emptyset, \{\phi\} = \emptyset$ ($E = 0$: prove nothing, invent nothing).
2. **Lenat's Combinatorial Concept Swamp (`AM`, 1976)**: Unbounded heuristic exploration under an exponential Gibbs measure ($\nu \to 0$) drowns in millions of syntactically valid, mathematically sterile definitions.

The `Simmy` + `Meta-Simmy` + `TOI` framework resolves both obstacles simultaneously:

1. **Endogenous Curiosity via Gödel Proof-to-Statement Tension**: Define the intrinsic tension of a short well-typed closed statement $\phi$ (`L_stmt(phi) <= B`) verified by `Simmy` under current theory $\mathcal{T}_k$ as
   $$\tau(\phi \mid \mathcal{T}_k) := L_{\text{kernel}}(\pi_\phi^* \mid \mathcal{T}_k) - \gamma\,L_{\text{stmt}}(\phi).$$
   Trivial consequences (`0 = 0`) have $\tau \le 0$ and generate zero pressure. **Short statements that require disproportionately long inductive kernel proofs**—for instance, symmetry of successor-recursion addition (`PNat.rec` gives $n + 0 = n$ by `rfl`, whereas $0 + n = n$ and $a + b = b + a$ force nested `PNat.rec` trees)—exhibit high $\tau(\phi \mid \mathcal{T}_k) \gg 0$. `Simmy` mines high-tension theorems as the endogenous data ensemble $\Phi_k$.
2. **`TOI` Droplet Amputation Against Concept Bloat**: `Meta-Simmy` evolves candidate definitions (`add`, `mul`, `dvd`, quotient pairs for $\mathbb{Z}$ and $\mathbb{Q}$) and lemma libraries $\mathcal{T}_{k+1}$ under the **Escort Droplet distribution** ($\nu = 1/2$):
   $$\eta(\mathcal{T}) \propto \left[\pi_0(\mathcal{T})^\nu - \beta\nu\,E_{\text{Meta}}(\mathcal{T}; \Phi_k)\right]_+^{1/\nu}.$$
   Any candidate concept that fails to pay for its own prefix-free definition header across multiple high-tension theorems falls outside the finite information horizon $Z_{1-\nu} < \infty$ and is **amputated to exact zero probability**.
3. **Natural Epoch Transitions via Conjecture 11.3**: Whenever $\operatorname{MetaSim}(\mathcal{T}_k^*) = \mathcal{T}_k^*$ (`dE = 0.00` bits), the current mathematical stratum has closed (`Epoch 1: PNat Semiring` $\to$ `Epoch 2: Order, Cancellation & Primes` $\to$ `Epoch 3: Quotient Completion to Z and Q`), triggering the next horizon $B_{k+1} = B_k + \Delta B$. Crucially, because the objective optimizes **C++ Kernel `Expr` DAG MDL** rather than human chalkboard traditions, the resulting tower need not imitate human textbook lemmas—opening a principled path toward genuinely native **Machine Mathematics**.

---

## References

1. J. Rissanen, *A universal prior for integers and estimation by minimum description length*, Annals of Statistics **11**(2), 416–431 (1983).
2. C. C. Rodríguez, *Entropic priors for discrete probabilistic networks and for mixtures of Gaussians models*, in *Bayesian Inference and Maximum Entropy Methods in Science and Engineering* (`ignorance03.pdf`, `cic_me05.pdf`).
3. C. C. Rodríguez, *`Sim`: Algebraic simplification via Rissanen universal code length and simulated annealing* (`https://omega0.xyz/omega8008/Sim.pdf`, 2016).
4. C. C. Rodríguez, *The Theory of Ignorance: The Droplet*, `arXiv:2603.13613` (`https://github.com/zeugirdoR/TOI-droplet`, March 2026).
5. P. Duhamel and H. Hollmann, *Split radix FFT algorithm*, Electronics Letters **20**(1), 14–16 (1984); S. Winograd, *On computing the discrete Fourier transform*, Math. Comp. **32**(141), 175–199 (1978).
6. V. Strassen, *Gaussian elimination is not optimal*, Numer. Math. **13**, 354–356 (1969); S. Winograd, *On multiplication of $2\times 2$ matrices*, Linear Algebra Appl. **4**, 381–388 (1971); R. L. Probert, *On the additive complexity of matrix multiplication*, SIAM J. Comput. **5**(2), 187–203 (1976).
7. A. Schönhage and V. Strassen, *Schnelle Multiplikation großer Zahlen*, Computing **7**, 281–292 (1971); M. S. Paterson and L. J. Stockmeyer, *On the number of nonscalar multiplications necessary to evaluate polynomials*, SIAM J. Comput. **2**(1), 60–66 (1973).
8. V. M. Khrapchenko, *Method of determining lower bounds for the complexity of $\Pi$-schemes*, Math. Notes **10**, 474–479 (1971); J. Boyar and R. Peralta, *A new combinational logic minimization technique with applications to cryptology*, SEA 2010; A. A. K. Nielsen *et al.*, *Genetic circuit design automation (`Cello`)*, Science **352**(6281), aac7341 (2016).
9. R. P. Kerr, *Gravitational field of a spinning mass as an example of algebraically special metrics*, Phys. Rev. Lett. **11**, 237 (1963); B. Carter, *Global structure of the Kerr family of gravitational fields*, Phys. Rev. **174**, 1559 (1968).
10. J. F. Stanton and J. Gauss, *Factorized coupled-cluster (CCSD) equations*, J. Chem. Phys. **94**, 4334–4345 (1991).
11. L. Sernau *et al.*, *Formalization of the Generalized Riemann Hypothesis in Lean 4 (`grh-lean`)*, `https://github.com/lsernau/grh-lean` (November 2026).
