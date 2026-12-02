# `Simmy` & `Meta-Simmy` — Universal Rissanen MDL and the Theory of Ignorance (`TOI`)

> **One Equation Across Eleven Worlds**: How Rissanen's Universal Two-Part Minimum Description Length and *The Ignorance Droplet* ([`arXiv:2603.13613`](https://arxiv.org/abs/2603.13613)) blindly discover **Split-Radix `FFT_16`**, **Winograd Matrix Multiplication**, **Lean Ethereum zkVM Circuits**, **Non-Toxic *E. coli* DNA Logic**, **Carter's Kerr Black Hole Coordinate**, **Stanton–Gauss Quantum Chemistry Intermediates**, **C++ Kernel Cures for the Lean 4 Riemann Hypothesis Proof**, **Level-2 Mathematical Theories**, and **Native Peano Arithmetic in Pure Vacuum**.

**Author**: [Carlos C. Rodríguez](https://omega0.xyz) (`@zeugirdoR`, Department of Mathematics and Statistics, University at Albany, SUNY)  
**📄 Read the Paper (PDF)**: [**`paper.pdf`**](paper.pdf) · ([`paper/Simmy_TOI_Universal_MDL.pdf`](paper/Simmy_TOI_Universal_MDL.pdf) · [LaTeX Source `.tex`](paper/Simmy_TOI_Universal_MDL.tex) · [Markdown Mirror `.md`](paper/Simmy_TOI_Universal_MDL.md))  
**Companion Theory**: [`zeugirdoR/TOI-droplet`](https://github.com/zeugirdoR/TOI-droplet) (*The Theory of Ignorance: The Droplet*, `arXiv:2603.13613`) · Original 2016 `Sim` Paper: [`omega0.xyz/omega8008/Sim.pdf`](https://omega0.xyz/omega8008/Sim.pdf)  
**Interactive & Audit Docs**: [Jupyter Showcase (`notebooks/Simmy_TOI_Universal_Showcase.ipynb`)](notebooks/Simmy_TOI_Universal_Showcase.ipynb) · [Hostile Referee #2 Red-Team Audit (`AUDIT_LEDGER.md`)](AUDIT_LEDGER.md)

---

## 🎯 Two Concrete Poster Results ("Nobody Can Argue With Exact Math")

Before diving into the theory, here are two concrete, machine-verified results produced by the **exact same** pure-Rust Two-Part MDL + Coupled Parallel Tempering architecture—with zero domain-specific algorithm templates and every output checked by external mathematical oracles (`50–65`-digit `mpmath`, `SymPy`, `Lean 4.36.0` C++ kernel, `numpy.einsum`, and exhaustive Boolean `LEC`):

### Poster #1: Blind Discovery of Optimal Fast Algorithms & Live Ethereum L1 zkVM Reductions
1. **Blind Discovery of Duhamel–Hollmann Split-Radix `FFT_16` (`0.89 s`)** ([`experiments/fft_discovery/`](experiments/fft_discovery/RESULTS.md)):  
   Handed **nothing** except the raw $`16 \times 16`$ Vandermonde matrix $`(W_{16}^{jk})`$ (`240` complex additions, `128` multiplications) and exact cyclotomic ring laws—and benchmarked against an un-handicapped **Sign-Canonical Paar (1997) Greedy CSE** baseline (`100` adds, `56` twiddles)—`Simmy` spontaneously synthesizes a **`64`-addition, `8`-twiddle-multiplication, `9`-quarter-turn circuit** (`max_err = 3.03e-59`). That **beats 1965 Radix-2 Cooley–Tukey (`10` twiddles)**, cuts Paar CSE twiddles **`7x` (`56 -> 8`)**, and hits **Winograd's exact algebraic lower bound** $`\dim_{\mathbb{Q}(i)}\mathbb{Q}(\zeta_{16}) = 8`$.
2. **The Strassen → Winograd Phase Transition (`0.22 s`)** ([`experiments/zksnark_strassen/`](experiments/zksnark_strassen/RESULTS.md)):  
   Handed naive $`2 \times 2`$ non-commutative matrix multiplication (`8` mults), **1-Part MDL** discovers **Strassen (`7` mults, `18` adds)**; turning on **2-Part Linear-CSE MDL** triggers an exact phase transition to **Winograd (1971) (`7` mults, `15` adds)**—hitting **Probert's (1976) proven 15-addition lower bound**. Over the Fermat ring $`\mathbb{Z}/17\mathbb{Z}`$ ($`F_2 = 2^4 + 1`$), it discovers **Schönhage–Strassen's `4`-multiplication, `8/8/8` pure bit-shift Radix-2 Fermat-NTT**.
3. **Shrinking Proposed ZK-SNARK Ethereum L1 VM Circuits (`RV32IM` / `leanVM` / `Plonky3` / `Binius`)** ([`experiments/eth_zkvm/`](experiments/eth_zkvm/RESULTS.md)):  
   - **`Keccak-256` χ-row**: `15` (Naive) → `10` (textbook `Circom` / Sign-Canonical CSE, 2 constraints/lane) → **`8` `R1CS` constraints (`-20.0%` below textbook `Keccak-χ`, saving `15,360` constraints per 24-round `Keccak-f[1600]` permutation!)** via asymmetric cross-lane quadratic sharing.
   - **Beating `Plonky3` & Karatsuba in `R1CS` Witness Regime**: `KoalaBear` $`\mathbb{F}_{p^4}`$ WHIR extension **`16 -> 9` (Plonky3 Karatsuba) → `8` `R1CS` witness multiplications (`-11.1%`)**; `EVM U256` 4-limb multiplication **`16 -> 9` (Karatsuba) → `7` `R1CS` mults (`-22.2%`, Toom-4)**; `EIP-197` BN254 $`\mathbb{F}_{p^3}`$ **`9 -> 6 -> 5` `R1CS` mults (Toom-3)**; `Binius` $`\mathbb{F}_{2^4}`$ **`16 -> 9` `AND`s + `20` shared XORs**; plus `RV32I` ALU mux (`24 -> 20 CSE -> 7`), `RV32IM` 16-op decoder (`64 -> 44 CSE -> 24`), `leanISA` branch+PC mux (`26 -> 14 CSE -> 4`), and **Paterson–Stockmeyer** (`26 -> 5`).

### Poster #2: Crossing Complexity Walls in Living DNA, Silicon, Black Holes, Quantum Chemistry, & the Lean 4 RH Proof
1. **Saving Living *E. coli* Cells from Repressor Toxicity + Hitting Exact Circuit Complexity Lower Bounds** ([`experiments/verilog_bio_mcsp/`](experiments/verilog_bio_mcsp/RESULTS.md)):  
   In MIT/BU's `Cello` (`Science` 2016), genetic `{NOR2, NOT}` circuits exceeding **12 TetR-family repressors** kill the host bacterium via metabolic burden. Naive expressions yield `1/6` viable circuits; un-handicapped **`Greedy + FRAIG`** reaches `5/6` (`15` repressors—lethal—on asymmetric 4-sensor `0xF601`); **`Simmy` compiles `6/6` (`100%`) viable living DNA circuits (`11` repressors on `0xF601`)** and halves a 6-gene *lac*-cell-cycle GRN (`24 -> 12` gates, preserving all 64 transitions & 9 attractors). On silicon & `MCSP`, it hits **Knuth's `MAJ_5` (`10` gates)**, **Boyar–Peralta's `Popcount_5` (`3` `AND`s) & `GF(2^4)` S-box (`5` `AND`s)**, and **Yablonski/Khrapchenko's `PARITY_6` barrier** (`40`-leaf formula vs. `15`-gate Two-Part DAG).
2. **4D Rotating Kerr Black Holes & 100% Blind `CCSD` Quantum Chemistry** ([`experiments/physics_chem/`](experiments/physics_chem/RESULTS.md)):  
   - **Kerr `(K, *RR)`**: Tunnels across the `+275`-bit $`\sin\theta`$ barrier (`54,713 -> 54,988`), cancels the event-horizon polynomial $`\Delta = r^2 - 2Mr + a^2`$, and **autonomously invents Brandon Carter's (1968) oblate coordinate** $`a_1 := a\cos\theta`$ (`54,713 -> 87` MDL bits, **`628.9x`**).
   - **100% Blind `CCSD` Tensor Discovery**: Operating purely on anonymous index contractions with zero chemistry hints (`O=10, V=50`), un-handicapped Greedy gets trapped at `1.736B` FLOPs (`13` intermediates), whereas **`Simmy` blindly invents all four canonical Stanton–Gauss (1991) intermediates** ($`\tau`$, $`W_{mnij}`$, $`-\tilde{F}_{vv}`$, $`\tilde{F}_{oo}`$) at **`1.416B` FLOPs (`1,355x` vs. raw `1.918T`, saving `320M` FLOPs over Greedy)**.
3. **Solving the Nov 2026 Lean 4 Riemann Hypothesis (`lsernau/grh-lean`) `4.49 GB -> 5.17 GB` Kernel Bloat Paradox** ([`experiments/grh_mdl_xray/`](experiments/grh_mdl_xray/RESULTS.md)):  
   Across all `1,597` `.lean` files of `lsernau/grh-lean`, aggressive LLM source-golfing (`299,902 -> 76,149` active LoC, `3.94x` smaller text) deleted **`12,842` shared helper declarations (`-55.3%`)** and surged `simp_all`/`<;>`/`grind` `6x–17x`, **bloating the exported C++ kernel proof DAG from `4.49 GB` to `5.17 GB` (`+680 MB`, `4.54x` more kernel bytes/LoC)**! Reproducing `CompactGolf` vs. `SimmyMDL` (+4 shared dictionary lemmas) in Lean 4.36.0's C++ kernel (`0` `sorryAx`) shrinks the unfolded `._proof_k` export DAG **`2.18x` (`10,423 -> 4,778` nodes)** (`4.11x` smaller tree).

---

## 🧠 Why Everything Here Is Secretly One Equation (`TOI` ↔ `Simmy` ↔ `Meta-Simmy`)

Why should the same code simplify black hole curvatures, design living bacterial DNA, compress Lean 4 proofs, and discover fast Fourier transforms?

Because in the **Theory of Ignorance (`TOI` / *The Droplet*, [`arXiv:2603.13613`](https://arxiv.org/abs/2603.13613))**, every sound rewrite—an algebraic identity $`u \leftrightarrow v`$, a Boolean `LEC` cut swap, a zero-residual rank-1 tensor step, or a Lean kernel $`\beta\delta\iota\zeta`$ reduction—is a **sufficient transformation** restricting search to the exact zero-divergence manifold $`\mathcal{M}_t = \{F : I_\delta(F:t) = 0\}`$ at the unique self-dual, gross-error-optimal exponent $`\delta = 1/2`$.

Extremizing the **Escort Ignorance Action** $`\mathcal{A}'`$ with Rissanen universal prior $`\pi_0(\mathcal{T}) = 2^{-L(\mathcal{T})}`$ and escort parameter $`q = 1 - \nu`$ yields **The Ignorance Droplet**:

```math
\eta_{\mathrm{Droplet}}(\mathcal{T}) = \frac{1}{Z_{1-\nu}}\left[\pi_0(\mathcal{T})^\nu - \beta\nu\,E_{\mathrm{MDL}}(\mathcal{T})\right]_+^{1/\nu}, \qquad E_{\mathrm{MDL}}(\mathcal{T}; \{F_m\}) = L(\mathcal{T}) + \lambda_{\mathrm{data}}\sum_{m=1}^M L(F_m \mid \mathcal{T})
```

- **When `ν → 0` (`Gibbs` Annealing)**: $`\eta(\mathcal{T}) \propto \pi_0(\mathcal{T}) e^{-\beta E(\mathcal{T})}`$ has infinite support—hot Parallel Tempering replicas drown in bloated expressions and junk axioms.
- **When `ν > 0` (`The Droplet`, canonical `ν = 1/2`)**: $`[x]_+ = \max(x,0)`$ enforces a **sharp finite information horizon** ($`H_r = (\beta_r\nu)^{-1}`$ bits, $`Z_{1-\nu} < \infty`$), **amputating bloated expressions and sterile concepts to exact zero probability** (`-15.0%` lower mean MDL energy than `Gibbs` in our controlled 48-trial ablation!).
- **Conjecture 11.3 of `TOI` (*"Honest inference stops at level 2"*)**:
  - **Level 0**: Raw mathematical object $`t`$.
  - **Level 1 (`Simmy`)**: Optimal local coordinates / shared DAG wires $`\mathcal{D}_m = \{a_k := g_k\}`$.
  - **Level 2 (`Meta-Simmy`)**: Optimal finite-volume polymorphic theory $`\mathcal{T}^*`$ across an ensemble $`\{F_m\}`$ (the symbolic counterpart of **Herb Robbins's 1956 Empirical Bayes**), terminating cleanly at the exact fixed point $`\operatorname{MetaSim}(\mathcal{T}^*) = \mathcal{T}^*`$ (`dE = 0.00` bits).

---

## 🗺️ Plain-English Chalkboard Tour: Why Each Piece Is Cool

If you only know classical calculus and linear algebra, here is what every module in this repository actually does in plain English:

1. **Trees vs. Two-Part DAGs (`crates/sim-core`)**:  
   Standard `SymPy`/`Mathematica` treat formulas as *trees*: if $`\sqrt{r^2 + a^2\cos^2\theta}`$ appears 12 times, you pay its full cost 12 times. **Two-Part MDL** lets `Simmy` invent a short name on the blackboard (`a1 := a*cos(theta)`) *if and only if* the bits saved across all uses strictly beat the bits needed to state the definition!
2. **`BitNet b1.58` Ternary Neural Guidance (`crates/sim-bitnet`, `bitnets04.pdf`)**:  
   Instead of giant 16-bit floating-point GPUs, `Simmy`'s neural policy uses **ternary synapses** $`\{-1, 0, +1\}`$ (`log2(3) = 1.58` bits/weight—pure integer additions and subtractions, zero multiplications!). Even if `BitNet` suggests a bad move, the symbolic/kernel verifier never allows a false identity; across 48 real Lean rules, `BitNet b1.58` doubles the MDL compression gain per step (`2.26x`).
3. **Information Geometry (`experiments/infogeo_native/`)**:  
   Every probability family (Gaussians, Gamma, Dirichlet) forms a curved surface whose distance is statistical distinguishability (the Fisher–Rao metric). Computing its Riemann scalar curvature $`R`$ explodes into millions of characters (`1.90M` chars on 4D Dirichlet-4)—before collapsing to constants like $`R = -1`$ or clean polygamma invariants!
4. **Analytic Number Theory (`experiments/ant_dag/`)**:  
   Bounding $`\zeta(1/2 + it)`$ boils down to non-commuting fractional-linear maps $`A`$ (Weyl differencing) and $`B`$ (Poisson/stationary-phase inversion) on 2D "exponent pairs" $`(k, l)`$, which `Simmy` searches in exact `i128/i128` arithmetic (`126/126` verified certificates).
5. **Lean 4 C++ Kernel & the Riemann Hypothesis X-Ray (`experiments/lean_kernel/`, `lean_cross_mdl/`, `grh_mdl_xray/`)**:  
   Human tactics (`simp_all`, `aesop`, `grind`) are just macros that compile down to a tiny, rock-solid C++ functional AST (`Lean.Expr`). Golfing source lines by deleting helper lemmas forces Lean to re-prove them inline thousands of times—explaining `grh-lean`'s `4.49 GB -> 5.17 GB` bloat and showing how Two-Part MDL fixes both human readability and kernel verification size!
6. **From Silicon Chips to Living *E. coli* DNA (`experiments/verilog_bio_mcsp/`)**:  
   The *exact same* logic synthesizer optimizes silicon `AND/XOR` gates and biological `NOR/NOT` repressor proteins binding to bacterial DNA promoters—keeping living cells under the 12-repressor toxicity cliff.
7. **ZK-SNARKs, `Lean Ethereum`, & Schönhage–Strassen (`experiments/zksnark_strassen/`, `experiments/eth_zkvm/`)**:  
   In zero-knowledge proofs, **additions are essentially free**, while every multiplication costs cryptographic prover work. Minimizing Two-Part multiplicative MDL automatically rediscovers Karatsuba, Winograd, Toom-Cook, Paterson–Stockmeyer, `Keccak-χ` cross-lane sharing, and Schönhage–Strassen's Fermat-prime bit-shift `NTT` ($`\mathbb{Z}/17\mathbb{Z}`$, where $`4 = 2^2`$ is a pure bit-shift 4th root of unity!).
8. **`Meta-Simmy`: Climbing From Formulas to Laws (`experiments/meta_simmy/`)**:  
   Watching `Simmy` simplify 1D, 2D, and 3D Dirichlet manifolds, `Meta-Simmy` induces the single `107`-character formula for **any dimension** $`d`$—and evaluates 8D `Dirichlet-9` (`~2.4 × 10¹⁴` raw characters!) to 65 decimal places in milliseconds.

---

## 📊 Master Empirical Scorecard & Honest Referee #2 Ablations

Every shortcut caught during development was excised and documented in [**`AUDIT_LEDGER.md`**](AUDIT_LEDGER.md). All baselines are un-handicapped (`SymPy cancel()+factor()`, `poly.rs (steps=0)`, Sign-Canonical Paar CSE, `Greedy + FRAIG`, `Plonky3` Karatsuba):

| Domain & Suite | Benchmark / Scale | Un-Handicapped Baseline | `Simmy` / `Meta-Simmy` Result | External Oracle |
|---|---|---|---|---|
| **InfoGeo (Class I Syzygy)** [`infogeo_native`](experiments/infogeo_native/RESULTS.md) | `9` constant-`R` manifolds (up to `491k` chars) | `SymPy cancel()+factor()`: `8/9` (**TIMEOUT `>20s`** on `B1`; `13.4s` on `E1`) | **`poly.rs (steps=0)` solves `9/9` in `0.000s–0.018s`** (`3,355x` faster on `E1`) | `50`-digit `mpmath` (`<= 1.27e-48`) |
| **InfoGeo (Class II Wall)** [`infogeo_native`](experiments/infogeo_native/RESULTS.md) | `8` irreducible manifolds (up to `1.90M` chars `E2`) | Both `SymPy` & `poly.rs (steps=0)` stall (`81, 141, 174, 110, 338` bits) | **Coupled PT + 2-Part MDL breaks `8/8`** (`34.5, 89, 122, 86, 197.5` bits) | `50`-digit `mpmath` (`<= 1.27e-48`) |
| **Blind Fast Transforms** [`fft_discovery`](experiments/fft_discovery/RESULTS.md) | `DFT_16`, `DFT_8`, Prime `DFT_5`, `WHT_8` | Sign-Canonical Paar CSE: `DFT_16` `100/56/14`; `DFT_5` `20/16/0` (`0%` gain) | **Split-Radix `FFT_16` `64/8/9` (`0.89s`, Winograd bound)**; `DFT_5` `23/6/0` (`-62.5%` muls) | `60`-digit `mpmath` (`<= 3.03e-59`) |
| **Bilinear & Convolution** [`zksnark_strassen`](experiments/zksnark_strassen/RESULTS.md) | `2 × 2` MatMul; 4-pt Conv over $`\mathbb{Z}[1/2]`$ & $`\mathbb{Z}/17\mathbb{Z}`$ | Naive `8` mults; Strassen `7` mults / `18` adds (1-Part MDL) | **Winograd `7` mults / `15` adds** (Probert bound); **`4`-mul `8/8/8` Fermat-17 shift NTT** | Exact `SymPy` polynomial identity |
| **Proposed Ethereum zkVM** [`eth_zkvm`](experiments/eth_zkvm/RESULTS.md) | `15` `RV32IM` / `leanISA` / `Keccak` / `KoalaBear` / `Binius` / `U256` gadgets | Sign-Canonical CSE (`Keccak-χ` `10`, `MUX8` `20`, `DEC16` `44`); `Plonky3` `Fp4` `9` | **`Keccak-χ` `8` (`-15,360`/perm)**; `Fp4` **`8` R1CS**; `U256` **`7` R1CS**; `MUX8` **`7`**; `BR4` **`4`** | `SymPy` + exhaustive `GF(2^4)` / `R1CS` |
| **Living *E. coli* `Cello` DNA** [`verilog_bio_mcsp`](experiments/verilog_bio_mcsp/RESULTS.md) | `6` `{NOR2, NOT}` sensors (`<= 12` toxicity) + 6-gene GRN | `Greedy + FRAIG`: `5/6` viable (`0xF601` toxic at `15` repressors) | **`6/6` (`100%`) viable (`11` on `0xF601`)** + `24 -> 12` GRN (`9/9` attractors) | Exhaustive truth-table `LEC` |
| **Verilog RTL & `MCSP`** [`verilog_bio_mcsp`](experiments/verilog_bio_mcsp/RESULTS.md) | `MAJ_5`, `Popcount_5`, `Mod3_6`, `GF(2^4)`, `PARITY_6` | `Greedy + FRAIG`: `19`, `25` (`6` ANDs), `64`, `9` ANDs | **`10` (Knuth)**, **`12` / `3` ANDs (B–P)**, **`17`**, **`5` ANDs (B–P)**; `PARITY_6` **`40` tree → `15` DAG** | Exhaustive `LEC` + Yosys Verilog |
| **GR & Blind `CCSD` Chem** [`physics_chem`](experiments/physics_chem/RESULTS.md) | 4D Kerr `(K, *RR)`; 21-diagram `CCSD` (`O=10, V=50`) | Greedy trapped at `54,988` (Kerr) & `1.736B` FLOPs (`CCSD`) | **Kerr `87` bits (`628.9x`)**, $`a\cos\theta`$; **Blind Stanton–Gauss `1.416B` FLOPs (`-320M`)** | `SymPy` + `numpy.einsum` (`5.7e-14`) |
| **Analytic Number Theory** [`ant_dag`](experiments/ant_dag/) | `126` Weyl / van der Corput / Bourgain exponent pairs | Rankin `(32/205, 269/410)` (`0.329024`) | **`B(A(A(Bourg))) -> 93/283 = 0.328622`**; $`\mu(7/8) \le 533/24824`$ | Exact `i128/i128` + `mpmath` (`0.0` gap) |
| **Lean 4 Kernel & `miniF2F`** [`lean_cross_mdl`](experiments/lean_cross_mdl/RESULTS.md) | `300` `Init` `.olean` thms + `60` `miniF2F` LLM proofs | Raw `4,421` LoC / `86,467` per-thm DAG (`77,925` global DAG) | **`Init` `10.10x` global DAG**; **`miniF2F` `401` LoC (`11.02x`), `13,164` (`6.57x`) / `9,400` (`8.29x`) DAG** | `Lean 4.36.0` C++ Kernel (`0` `sorryAx`) |
| **Nov 2026 Lean 4 RH X-Ray** [`grh_mdl_xray`](experiments/grh_mdl_xray/RESULTS.md) | `lsernau/grh-lean` (`1,597` files: `grh` vs `grh-compact`) | `grh-compact` (`76k` LoC) bloated `lean4export` `4.49 -> 5.17 GB` (`+680 MB`) | Diagnosed `-12,842` deleted lemmas & `99.987%` `star_inequality` bottleneck; **`2.18x` kernel DAG cure** | `Lean 4.36.0` C++ Kernel (`0` `sorryAx`) |
| **`Meta-Simmy` & `TOI`** [`meta_simmy`](experiments/meta_simmy/RESULTS.md) | All-`d` Dirichlet (`d <= 8`); Polymorphic `FFT`; Group Axioms | `Gibbs (nu->0)` mean `198.83` bits (`408` hot AST nodes) | **`107`-char all-`d` law (`1.4e-65` at `d=8`)**; **`DropletStatic` `-15.0%` vs `Gibbs`**; **`dE = 0.00` fixed point** | `113` `Lean 4.36.0` thms (`0.51s`, `0` `sorry`) |
| **Peano Vacuum Multiverse** [`peano_sandbox`](experiments/peano_sandbox/RESULTS.md) | `36` Parallel Universes in pure `prelude` (`1,485` decls) | `Gibbs (nu=0)` `3,971.4` bits; Cliff (`nu=0.9`) `3,960.4` bits | **Self-Dual `TOI` (`nu=0.50`) + Robbins–Monro: `3,866.9` bits (`-104.5`)**; invents Peano's 1889 `x+y+1` | `Lean 4.36.0` `prelude` (`0` imports, `0` axioms) |

> [!IMPORTANT]
> **Known Scaling Horizons (`N → 2N`)**: Dense truth-table `LEC` (`n <= 10` inputs), ANF multiplicative-complexity spans (`n <= 6`), $`\langle 3,3,3\rangle`$ 621-parameter tensor glassiness, factorial $`O(K!)`$ raw Cramer inputs (solved via `Meta-Simmy` Climb 1), and `Mathlib` tactic elaboration latency (solved via post-elaboration C++ Kernel `Expr` DAGs) are documented with complete transparency in [**`AUDIT_LEDGER.md` §3**](AUDIT_LEDGER.md).

---

## 🏛️ *Principia Ex Ignorantia*: First Bounded Peek From Peano Vacuum ([`experiments/peano_sandbox/`](experiments/peano_sandbox/RESULTS.md))

Can an evolutionary process for mathematical ideas start **strictly from the bare Peano signature in Lean 4's `prelude` vacuum**—`PNat.zero`, `PNat.succ`, `PNat.rec`, and `MyEq`, with **zero `Init` imports, zero tactics, and zero axioms**—and grow native **Machine Mathematics**?

Pure compression alone collapses to the empty vacuum $`L(\emptyset) = 0`$ (prove nothing, invent nothing), while heuristic exploration drowns in Lenat's (1976) `AM` combinatorial swamp. Our bounded 36-universe pilot ([`experiments/peano_sandbox/`](experiments/peano_sandbox/RESULTS.md), [`paper.pdf` §6](paper.pdf)) resolves both via three coupled mechanisms:

1. **Endogenous Mathematical Curiosity (Gödel Proof-to-Statement Tension)**:  
   Among short well-typed closed statements $`\phi`$ ($`L_{\mathrm{stmt}}(\phi) \le B_k`$), `Simmy` mines theorems with high proof-to-statement tension:

```math
\tau(\phi \mid \mathcal{T}_k) := L_{\mathrm{kernel}}(\pi_\phi^* \mid \mathcal{T}_k) - \gamma\,L_{\mathrm{stmt}}(\phi) \gg 0
```

2. **`TOI` Droplet Compact-Support Amputation (`ν = 1/2`) + Robbins–Monro (`1951`) Horizon Adaptation**:  
   Idea ecosystems $`\mathcal{T} = (\mathcal{D}, \mathcal{L})`$ evolve under the exact self-delimiting kernel file length $`E(\mathcal{T}; \Phi_k)`$ with **Herbert Robbins & Sutton Monro's (1951) stochastic approximation** adapting dimensionless log-horizon ratios $`\theta_r = \ln(H_{r+1}/H_r)`$ toward `30%` replica-exchange acceptance during warmup before locking stationary Detailed Balance:

```math
w_r(E) = \left[1 - \frac{E(\mathcal{T}; \Phi_k) - E_{\mathrm{floor}}}{H_r}\right]_+^{1/\nu}, \qquad H_r := \frac{1}{\beta_r \nu}
```

3. **What Emerged Across 36 Parallel Universes (`1,485` `prelude` Declarations Verified in `2.01 s`, `0` Axioms)**:  
   - **Canonical `TOI` Droplet (`ν = 0.50`) Wins**: Amputated `94.4%` of bloated theory space (`5.6%` viable core), quadrupled replica swap tunneling (`3.3% -> 14.0%`) under Robbins–Monro, and beat both `Gibbs` (`ν = 0.00`) and `Cliff` (`ν = 0.90`) by **`-104.5` bits** (`3,866.90` vs `3,971.38` bits).
   - **Spontaneous Rediscovery of Peano's 1889 `1`-Based Semigroup**: Once trivial `0 + x = x` wrappers are pruned by observational subterm-irreducibility, `15/36` universes (`11/12` Bourbaki universes) reject textbook `x + y` in favor of **`succ_add(x, y) = x + y + 1`**, which absorbs both `p_rec` and `PNat.succ` into a single binary kernel node—isomorphic to $`(\mathbb{N}_{\ge 1}, +)`$ of Peano's original 1889 *Arithmetices Principia*!

---

## 📂 Repository Structure & One-Command Reproducibility

```text
simplification/
├── paper.pdf              # Compiled 10-page publication-grade LaTeX manuscript (PDF)
├── paper/                 # LaTeX source (.tex), compiled PDF, and GitHub Markdown mirror (.md)
├── crates/
│   ├── sim-core/          # Arena e-DAG, Rissanen 1-Part & 2-Part MDL, poly.rs GCD/Yun, Coupled PT
│   ├── sim-domains/       # Algebra, trigonometry, radical lifting, and number-theory rule sets
│   ├── sim-bitnet/        # Pure-Rust ternary {-1, 0, +1} BitNet b1.58 neural proposal policy
│   ├── sim-lean/          # Lean proof DAG rewriter + BitNet self-play trainer (48 real rules)
│   ├── sim-ffi/           # C-ABI shared library (libsim_ffi.so) backing Python/Jupyter/SageMath
│   └── sim-cli/           # Command-line Rissanen MDL simplifier
├── python/sim_rs/         # Zero-dependency ctypes Python/Jupyter/Sage bindings with LaTeX rendering
├── notebooks/             # Live-executed Jupyter showcase (Simmy_TOI_Universal_Showcase.ipynb)
├── reference/             # Original Sim.pdf (2016), sim.sage, ga.sage, my2circs.ipynb
├── AUDIT_LEDGER.md        # Adversarial Referee #2 Red-Team Audit, fixes, ablations & scaling walls
└── experiments/
    ├── infogeo_native/    # 17 manifolds: 3-way SymPy vs poly.rs (steps=0) vs Full Sim 2.0 ablation
    ├── fft_discovery/     # Blind Split-Radix FFT_16, FFT_8, Prime DFT_5, WHT_8 vs Paar CSE
    ├── zksnark_strassen/  # R1CS gadgets, Strassen -> 15-add Winograd, Schonhage-Strassen Fermat-17
    ├── eth_zkvm/          # Proposed Lean Ethereum L1 zkVM (RV32IM, Keccak-chi, KoalaBear, Binius, U256)
    ├── verilog_bio_mcsp/  # Living E. coli Cello DNA (6/6 viable), Verilog RTL, MCSP Khrapchenko
    ├── physics_chem/      # 4D Kerr BH (Carter a*cos(theta)), Lovelock, Gluon MHV, QM, Blind CCSD
    ├── ant_dag/           # 126 exact-rational Weyl/van der Corput/Bourgain exponent-pair certificates
    ├── lean_kernel/       # 300 Lean 4.36 Init .olean C++ kernel Expr DAG compressor (10.10x)
    ├── lean_cross_mdl/    # 60 verified miniF2F competition proofs (0 sorryAx, 11.02x LoC, 8.29x DAG)
    ├── grh_mdl_xray/      # Two-Part MDL X-Ray & Lean 4.36 kernel cure on Nov 2026 lsernau/grh-lean
    ├── meta_simmy/        # 4-Rung Theory Climber: All-d Dirichlet, Polymorphic FFT, Group Axioms & TOI
    └── peano_sandbox/     # Principia Ex Ignorantia: 36 Parallel Peano Universes in pure prelude vacuum
```

### Quick Start (Rust + Python + External Verifiers)

```bash
# 1. Build and test the core Rust workspace + Python FFI library
cargo test --release --workspace
cargo build --release -p sim-ffi

# 2. Use Simmy directly from Python / Jupyter / SageMath
PYTHONPATH=python python3 -c '
from sim_rs import Sim
print(Sim("sqrt((a^3 - b^3)/(a - b) + a*b)", positive=["a", "b"]))
'

# 3. Run independent external verification oracles (mpmath / SymPy / numpy / Lean 4.36.0)
python3 experiments/fft_discovery/verify_fft.py
python3 experiments/zksnark_strassen/verify_zk_strassen.py
python3 experiments/eth_zkvm/verify_eth_zkvm.py
python3 experiments/verilog_bio_mcsp/verify_circuits.py
python3 experiments/physics_chem/verify_physics_chem.py
python3 experiments/ant_dag/verify_results.py
python3 experiments/meta_simmy/verify_meta_simmy.py
python3 experiments/peano_sandbox/spectrometer.py
lean experiments/lean_cross_mdl/verified_minif2f_library.lean
lean experiments/grh_mdl_xray/verify_grh_pilot.lean
```

---

## 📜 Citation

```bibtex
@misc{rodriguez2026simmy,
  author       = {Rodr{\'\i}guez, Carlos C.},
  title        = {From Local Simplification to Theory Discovery: Rissanen Two-Part {MDL},
                  The Ignorance Droplet, and Universal Symbolic Compression Across
                  Algebra, Proofs, Circuits, and Physics},
  year         = {2026},
  howpublished = {\url{https://github.com/zeugirdoR/simplification}},
  note         = {Companion to \emph{The Theory of Ignorance: The Droplet}, arXiv:2603.13613}
}
```
