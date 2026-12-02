# `Sim 2.0` + Rissanen Two-Part MDL: Physical-Science Benchmarks

Standalone Rust benchmark suite (`experiments/physics_chem/src/`) and independent Python numerical/symbolic verifier (`experiments/physics_chem/verify_physics_chem.py`) evaluating Coupled Parallel Tempering (`Sim`) and Rissanen Two-Part Minimum Description Length ($L(D) + L(F \mid D)$) across four physical-science domains featuring non-convex `1 <-> 2` uphill rewrite barriers.

- **Rust Benchmark Runtime**: `17.46 s` (single-process release build, 6-replica Parallel Tempering, zero warnings/errors)
- **Independent Python Verifier Runtime**: `1.59 s` (`sympy`, 50-decimal-digit `mpmath`, and `numpy.einsum`)
- **Verification Status**: `15 / 15` benchmarks verified (`all_passed = true` in `results.json`)

---

## 1. General Relativity (`GR` — 4D Tensor Identities & Black-Hole Curvature Invariants)

### (1A) Abstract 4D Index-Contraction Simplification (`src/gr_tensors.rs`)

Implements exact double-coset **Butler–Portugal** single-term canonicalization over the 8-element dihedral slot group $D_4$ ($R_{abcd} = -R_{bacd} = -R_{abdc} = R_{cdab}$), factor permutations, and first-appearance dummy relabeling, augmented with:
1. Bidirectional **First Algebraic Bianchi Identity**: $R_{abcd} \leftrightarrow -R_{acdb} - R_{adbc}$ (`1 <-> 2` uphill term split and algebraic self-loop fixed point), and
2. First-principles **4D Gauss–Bonnet / Lovelock Dimension Syzygies** generated directly from the 5-index antisymmetric Kronecker delta $\delta^{[a_1}_{b_1} \delta^{a_2}_{b_2} \delta^{a_3}_{b_3} \delta^{a_4}_{b_4} \delta^{a_5]}_{b_5} = 0$ in $D = 4$.

| Benchmark | Raw Terms | Butler–Portugal (Terms / MDL) | Greedy Descent (Terms / MDL) | `Sim` Parallel Tempering (Terms / MDL) | Max Barrier Crossed | Final `Sim` Output | `numpy.einsum` Rel. Error |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- | :---: |
| `gr_1a1_quadratic_cyclic` | 5 | 2 (`56.58`) | 1 (`24.50`) | **1 (`24.50`)** | `0.00` | $\frac{1}{2} R_{abcd} R^{abcd}$ | `2.72e-16` |
| `gr_1a2_4d_lovelock_bianchi_barrier` | 8 | 8 (`273.17`) | 1 (`30.00`) | **1 (`30.00`)** | `52.49` | $R^{ab}{}_{ab} R_{cdef} R^{cdef}$ | `6.01e-16` |
| `gr_1a3_4d_cubic_zero_syzygy` | 8 | 8 (`281.00`) | 6 (`206.17`) | **0 (`1.00`)** | `79.99` | `0` | `3.38e-16` |

- **Barrier Mechanism**: On `gr_1a3_4d_cubic_zero_syzygy` (entangling two 4D 5-delta dimension syzygies with double cyclic First Bianchi splits), Butler–Portugal leaves 8 distinct canonical cubic invariants (`MDL = 281.00`), and deterministic Greedy gets trapped in a 6-term local minimum (`MDL = 206.17`) because reassembling the 4D Lovelock cancellation requires `1 -> 2` uphill Bianchi splits. `Sim` crosses a `+79.99`-bit barrier and proves exact vanishing (`0`), verified on 5 independent random 4D algebraic Riemann tensors.

---

### (1B) 4D Schwarzschild & Rotating Kerr Curvature Invariants (`src/gr_kerr.rs`)

Computes raw unsimplified curvature components directly from first-principles symbolic differentiation ($\partial_r, \partial_\theta$) of the 4D Boyer–Lindquist metric / Cartan orthonormal coframe in `sim_core::Arena` (`0.33 s`, preserving uncancelled horizon denominators $\Delta = r^2 - 2Mr + a^2$ and mixed $\sin\theta, \cos\theta$ terms), then runs `SimEngine` (`sim-core` + `sim-domains` + multivariate polynomial division/factoring + joint Two-Part MDL dictionary invention across $(K, {}^*RR)$).

| Spacetime Invariant | Raw DAG Nodes | Raw Energy | $\sin\theta$-Basis Local Min | 1-Part `Sim` Energy | 2-Part `Sim` MDL Energy | 50-Digit `mpmath` Rel. Error |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Schwarzschild** $K = R_{abcd}R^{abcd}$ | `93` | `792.0` | — | **`9.0`** | `9.0` | `2.47e-51` |
| **Kerr** $(K, \, {}^*R_{abcd}R^{abcd})$ Joint | `(421, 391)` | `54,713.0` | `54,988.0` | `133.0` | **`87.0`** | `1.13e-50` / `7.01e-51` |

- **Schwarzschild Collapse**: Cancels all spurious horizon poles $(r - 2M)^{-k}$ and $\sin^2\theta$ terms down to $K = 48 M^2 r^{-6}$ (`792.0 -> 9.0`).
- **Kerr Autonomous Coordinate Invention (`628.9x` joint compression)**: Escapes the bloated $\sin\theta$ representation into the $\cos\theta$ basis, cancels all spurious $\Delta = r^2 - 2Mr + a^2$ horizon denominators, and **autonomously invents shared physical dictionary variables**:
  - $a_1 := a \cos\theta$ (Carter's spin-angle projection $\chi = a\cos\theta$),
  - $a_2 := M^2 (r^2 + a_1^2)^{-6}$ (shared Weyl radial-spheroidal prefactor $M^2 \Sigma^{-6}$),
  compressing $(K, {}^*RR)$ into:
  $$K = 48 (r^6 - 15 r^4 a_1^2 + 15 r^2 a_1^4 - a_1^6) a_2, \qquad {}^*R_{abcd}R^{abcd} = -96 r a_1 (3 r^4 - 10 r^2 a_1^2 + 3 a_1^4) a_2$$
  verified to `< 1.2e-50` at 50 decimal digits against $48 M^2 / (r - i a\cos\theta)^6$.

---

## 2. Scattering Amplitudes — Spinor-Helicity & The Parke–Taylor Miracle (`src/spinor_helicity.rs`)

Implements exact 2-spinor angle-bracket rational algebra ($\langle i j \rangle = -\langle j i \rangle$, $\langle i i \rangle = 0$) with the bidirectional 3-term cyclic **Schouten Identity**:
$$\langle i j \rangle \langle k l \rangle = \langle i k \rangle \langle j l \rangle - \langle i l \rangle \langle j k \rangle$$
and common-denominator spurious-pole cancellation, with **zero** cyclic-order hints (`active_poles` are sampled uniformly without knowledge of leg adjacency).

We report both **pure recursive QCD eikonal/BCFW channel decompositions** (`provenance = "bcfw_eikonal_channels"`, put over common LCM denominator with spurious non-cyclic poles $\langle 13 \rangle, \langle 24 \rangle, \langle 14 \rangle, \langle 25 \rangle, \langle 35 \rangle, \langle 46 \rangle, \dots$) and a **deterministic Schouten-scrambled stress test** (`provenance = "bcfw_plus_14_deterministic_schouten_splits"`):

| MHV Benchmark (`provenance`) | Raw (`Num` / `Den` / `E`) | `sympy.simplify` (`Num` Terms / Chars) | Exhaustive 1-Step Greedy (`Num` / `Den` / `E`) | `Sim` PT (`Num` / `Den` / `E`) | `Sim` Simplified Amplitude (Parke–Taylor) | 50-Digit Spinor Rel. Error |
| :--- | :---: | :---: | :---: | :---: | :--- | :---: |
| `mhv_4gluon_bcfw_channels` (BCFW) | `3` / `7` (`101.5`) | `3` terms (`103` chars) | `1` / `3` (`23.5`) | **`1` / `3` (`23.5`)** | $-\langle 12 \rangle^3 / (\langle 14 \rangle \langle 23 \rangle \langle 34 \rangle)$ | `1.89e-50` |
| `mhv_5gluon_bcfw_channels` (BCFW) | `5` / `9` (`173.5`) | `5` terms (`186` chars) | `1` / `4` (`28.0`) | **`1` / `4` (`28.0`)** | $-\langle 12 \rangle^3 / (\langle 15 \rangle \langle 23 \rangle \langle 34 \rangle \langle 45 \rangle)$ | `2.16e-50` |
| `mhv_6gluon_bcfw_channels` (BCFW) | `7` / `11` (`256.5`) | `7` terms (`327` chars) | `1` / `5` (`32.5`) | **`1` / `5` (`32.5`)** | $-\langle 12 \rangle^3 / (\langle 16 \rangle \langle 23 \rangle \langle 34 \rangle \langle 45 \rangle \langle 56 \rangle)$ | `8.53e-50` |
| `mhv_6gluon_schouten_scrambled` (Stress) | `14` / `11` (`459.5`) | `14` terms (`608` chars) | `1` / `5` (`32.5`) | **`1` / `5` (`32.5`)** | $-\langle 12 \rangle^3 / (\langle 16 \rangle \langle 23 \rangle \langle 34 \rangle \langle 45 \rangle \langle 56 \rangle)$ | `6.02e-50` |

*(Since $\langle n 1 \rangle = -\langle 1 n \rangle$, $-\langle 1 2 \rangle^3 / (\langle 1 n \rangle \langle 2 3 \rangle \cdots \langle (n-1) n \rangle) \equiv \frac{\langle 1 2 \rangle^4}{\langle 1 2 \rangle \langle 2 3 \rangle \cdots \langle n 1 \rangle}$ identically.)*

- **Honest Comparison**: Standard `sympy.simplify()` / `sympy.cancel()` has no knowledge of the 4D $Gr(2, n)$ Plücker/Schouten relation and leaves all `3, 5, 7, 14` numerator terms and all spurious collinear poles uncancelled. When given the exact 1-step Schouten operator over a single unified common denominator, exhaustive steepest-descent Greedy also unwinds these tree-level MHV numerators to Parke–Taylor (`E = 23.5, 28.0, 32.5`), while `Sim` Parallel Tempering discovers the exact cyclic Parke–Taylor denominator from uniform random pole proposals without any color-ordering hint.

---

## 3. Quantum Mechanics (`QM` — Non-Commutative Bosonic Algebra & `CNOT + T` Compression)

### (3A) Non-Commutative Weyl Algebra (`[a, a^\dagger] = 1`) + Bogoliubov Mode Invention (`src/qm_weyl.rs`)

Implements exact non-commutative bosonic polynomials with bidirectional commutation ($a a^\dagger \leftrightarrow a^\dagger a + 1$), occupation-power folding, and Two-Part MDL linear quasiparticle / Bogoliubov dictionary invention ($d_1 := u a + v a^\dagger + c$, $d_1^\dagger := u a^\dagger + v a + c$ with $u^2 - v^2 \neq 0$).

| Hamiltonian Benchmark | Wick Normal-Ordered (Terms / `E`) | Greedy Local (Terms / `E`) | `Sim` + 2-Part MDL (Terms / `E`) | Barrier Crossed | Discovered Quasiparticle Form | 50-Digit Fock Rel. Error ($N_F=24$) |
| :--- | :---: | :---: | :---: | :---: | :--- | :---: |
| `qm_3a1_displaced_kerr_cubic` | `16` (`244.9`) | `3` (`43.3`) | **`1` (`20.2`)** | `12.2` | $(d_1^\dagger d_1)^3 \;\; [d_1 := a + 3]$ | `2.58e-51` |
| `qm_3a2_bogoliubov_pairing_quadratic` | `6` (`61.4`) | `6` (`60.4`) | **`2` (`34.7`)** | `79.2` | $d_1^\dagger d_1 - 14 \;\; [d_1 := 4a + 3a^\dagger + 5]$ | `1.73e-51` |
| `qm_3a3_interacting_squeezed_quartic` | `15` (`280.7`) | `15` (`278.4`) | **`2` (`38.5`)** | `136.0` | $(d_1^\dagger d_1)^2 - 48 \;\; [d_1 := 5a + 3a^\dagger + 4]$ | `3.29e-51` |

---

### (3B) Fault-Tolerant `CNOT + T` Phase-Gadget Circuit Optimization (`src/qm_circuits.rs`)

Optimizes multi-qubit `{CNOT, T, T^\dagger, S, S^\dagger, Z, H}` circuits under fault-tolerant magic-state distillation MDL loss ($10 \cdot N_T + 1 \cdot N_{\text{CNOT}} + 0.5 \cdot N_{\text{Clifford-1q}}$) using unitary-preserving CNOT bridge rewrites (`2 <-> 3` CNOTs, `+1.0` uphill), ZX parity-phase gadget extraction/fusion (`+2.0` CNOTs uphill), and symmetric $H\text{-CNOT-}H$ ($CZ$) diagonal commutations.

| Circuit Benchmark | Qubits | Raw (`T` / `CNOT` / `E`) | Greedy (`T` / `CNOT` / `E`) | `Sim` PT (`T` / `CNOT` / `E`) | Barrier Crossed | Exact $2^n \times 2^n$ Unitary Frobenius Error |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `qc_3b1_3q_bridge_cz_gadget` | 3 ($8\times 8$) | `4` / `14` (`56.0`) | `4` / `10` (`52.0`) | **`2` / `4` (`25.0`)** | `7.0` | `7.55e-16` |
| `qc_3b2_4q_ising_gadget_staircase` | 4 ($16\times 16$) | `8` / `16` (`99.0`) | `2` / `10` (`33.5`) | **`2` / `4` (`25.5`)** | `4.0` | `2.17e-15` |
| `qc_3b3_5q_fault_tolerant_oracle` | 5 ($32\times 32$) | `10` / `21` (`125.0`) | `2` / `13` (`37.5`) | **`2` / `5` (`26.5`)** | `6.0` | `4.43e-15` |

---

## 4. Quantum Chemistry (`CCSD` Coupled-Cluster Tensor Contraction Intermediate Discovery) (`src/qchem_ccsd.rs`)

Implements a **100% blind, domain-agnostic Einstein Tensor-Network Engine** over occupied ($O = 10$) and virtual ($V = 50$) index spaces with **zero** hardcoded quantum-chemistry intermediates. Both **Unhandicapped Greedy** and **`Sim` Parallel Tempering** operate on the exact same three generic algebraic primitives:
1. **`pairwise_contract`**: contract any 2-factor pair $(F_p, F_q)$ inside a $\ge 3$-factor product into an anonymous intermediate `W_k`, automatically deduplicating/sharing `W_k` across all graph-isomorphic factor pairs in the program;
2. **`distributive_factor`**: factor any shared co-product $C$ across $\ge 2$ diagrams ($\sum_r C \cdot R_r \to C \cdot W_k$ with $W_k := \sum_r R_r$), folding all graph-isomorphic remainder groups across `defs` and `residual`;
3. **`inline_intermediate`**: dissolve an anonymous intermediate `W_k` back into its callers (`1 -> k` uphill expansion).

All states are scored under the exact Quantum-Chemistry Two-Part MDL Loss ($\lambda_{\text{mem}} = 0.008$):
$$L(D, F) = \log_2\!\left(\sum_{\text{contractions}} \text{FLOPs}\right) + \lambda_{\text{mem}} \sum_{W \in D} \log_2(\text{size}(W))$$

| CCSD Benchmark ($O=10, V=50$) | Raw Diagrams | Raw FLOPs (`MDL`) | Unhandicapped Greedy FLOPs (`MDL` / `#Defs`) | `Sim` 2-Part FLOPs (`MDL` / `#Defs`) | Speedup vs. Raw / vs. Greedy | `numpy.einsum` Max Error ($O=10, V=50$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `qchem_4a_ccsd_nonlinear_hh_fock_sector` | 19 | `1,915,155,250,000` (`40.80`) | `186,495,300` (`28.83` / `15` defs) | **`165,612,600` (`27.70` / `4` defs)** | **`11,564.1x` / `1.13x`** | `6.39e-14` |
| `qchem_4b_ccsd_full_t2_residual` | 21 | `1,918,280,250,000` (`40.80`) | `1,735,540,000` (`31.91` / `13` defs) | **`1,415,612,600` (`30.79` / `4` defs)** | **`1,355.1x` / `1.23x`** | `5.68e-14` |

### Why Unhandicapped Greedy Naturally Misses $\tau^{ab}_{ij}$ While `Sim` Rediscovers Stanton–Gauss (1991)
- **Unhandicapped Greedy's Natural Step-1 Trap**: On the raw 21-diagram CCSD residual (`1.918e12` FLOPs), contracting `(t1[bi], v_oovv[jkba]) -> W_1[ijka]` immediately sums out a virtual index ($V = 50$) across multiple $O^4 V^4$ diagrams, yielding a steeper single-step FLOP drop (`4.49e11` FLOPs) than forming the outer product `t1[ai] * t1[bj]` (`7.58e11` FLOPs, which sums out **zero** indices on Step 1!). Once Greedy absorbs `t1` into `v_oovv` (`W_1`), `t1[ai]*t1[bj] + t2[abij]` can no longer be formed; Greedy fragments into **13–15 separate intermediates** (including an $O V^3$ intermediate `W_11[iabc] := t1[di] * v_vvvv[abdc]` in `4b`, paying separate $V^4$ contractions totaling `1.736B` FLOPs, `MDL = 31.91`).
- **`Sim` Parallel Tempering's Blind Rediscovery**: Using `inline_intermediate` uphill moves and warm-replica exploration, `Sim` discovers the delayed-gratification outer-product + distributive path, **autonomously inventing the exact four Stanton–Gauss (1991) intermediates** under anonymous symbols:
  - `W_82[abij] := t1[ai] * t1[bj] + t2[abij]` ($\equiv \tau^{ab}_{ij}$, size $O^2 V^2 = 250{,}000$),
  - `W_12[ijkl] := W_82[abij] * v_oovv[klab] + t1[ai] * v_ooov[klja] + t1[aj] * v_ooov[klia] + v_oooo[klij]` ($\equiv W_{mnij}$, size $O^4 = 10{,}000$),
  - `W_14[ab] := W_82[bcij] * v_oovv[ijac] - f_vv[ba] + t1[ci] * v_ovvv[ibac]` ($\equiv -\tilde{F}^a_e$, size $V^2 = 2{,}500$),
  - `W_17[ij] := W_82[abjk] * v_oovv[ikab] + f_oo[ij] + t1[ak] * v_ooov[ikja]` ($\equiv \tilde{F}^m_i$, size $O^2 = 100$),
  collapsing the entire 21-diagram CCSD $T_2$ residual into the 5-term form:
  $$R^{ab}_{ij} = v^{ab}_{ij} + v^{ab}_{cd} W_{82}{}^{cd}_{ij} + W_{12}{}_{ijkl} W_{82}{}^{ab}_{kl} - W_{14}{}_{ca} t^{cb}_{ij} - W_{17}{}_{ki} t^{ab}_{kj}$$
  saving `320,000,000` FLOPs (`1.23x` faster and `1.12` bits lower MDL than Unhandicapped Greedy, `1,355.1x` faster than raw, `max_err = 5.68e-14` at $(O=10, V=50)$ in `numpy.einsum`).

---

## Reproducing Everything

```bash
cd /home/crod569/antigravity/simplification/experiments/physics_chem
CARGO_HOME=/home/crod569/antigravity/simplification/.toolchain/cargo \
  PATH=/home/crod569/antigravity/simplification/.toolchain/rust/bin:/usr/bin:/bin \
  cargo run --release
python3 verify_physics_chem.py
```
