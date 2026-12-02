# `Sim` Algebraic Circuit, Bilinear Rank & Schönhage–Strassen NTT Compression: Experimental Results

## 1. Overview & Methodology

This directory (`/home/crod569/antigravity/simplification/experiments/zksnark_strassen/`) contains a standalone pure-Rust implementation of a Rissanen Two-Part Minimum Description Length (`L(D) + L(F | D)`) algebraic circuit and bilinear tensor-rank compressor powered by Coupled Parallel Tempering (`SplitMix64` PRNG, zero external crates).

Three mathematical domains are evaluated starting strictly from naive schoolbook / AST specifications with zero hardcoded target identities, CRT decompositions, or FFT/NTT matrices:

1. **Part 1 — ZK-SNARK `R1CS` Quadratic Constraint Minimization over $\mathbb{F}_p$ ($p = 2^{61} - 1$)**:
   - Rank-1 quadratic constraints $(A_r \cdot w) \cdot (B_r \cdot w) = C_r \cdot w \pmod p$ treat additions, subtractions, and constant scalar multiplications as free (`0` constraints), while every non-linear multiplication costs `1` constraint and `1` witness column.
   - **MDL Objective**: $\mathcal{L}_{\text{R1CS}} = 20.0 \cdot N_{\text{constraints}} + 0.05 \cdot \text{nnz}(A, B, C)$.
   - **Moves (`src/r1cs.rs`)**: Distributive factoring, partial/full distributive splitting, binary associativity, 1-step associative-distributive tunneling, general Karatsuba/bilinear completion, and binomial polarization over a hash-consed monic commutative DAG (`R = 12` replicas, $T \in [0.05, 75.0]$).

2. **Part 2 — Bilinear Complexity & Matrix Multiplication (`src/bilinear.rs`)**:
   - Target bilinear forms $F_k(a, b) = \sum_{i,j} T_{ijk} a_i b_j$ are compressed into $R$ products $m_r = (\sum_i u_{ri} a_i)(\sum_j v_{rj} b_j)$ and reconstructions $F_k = \sum_{r=1}^R w_{kr} m_r$ over $\mathbb{Z}$ ($u,v,w \in \{-1,0,+1\}$) and $\mathbb{F}_2$ ($u,v,w \in \{0,1\}$).
   - Evaluates both one-level wire MDL ($\mathcal{L}_{\text{raw}} = 50 R + \|u\|_0 + \|v\|_0 + \|w\|_0 + 1000 \|T - \hat{T}\|_1$) and hierarchical linear-CSE MDL ($\mathcal{L}_{\text{CSE}}$, synthesizing constructive Paar sign-canonical 2-input shared linear subexpressions).

3. **Part 3 — Polynomial Convolution & Fermat-Ring Schönhage–Strassen NTT Discovery (`src/bilinear.rs`)**:
   - Compares 4-point polynomial convolution $C(x) = A(x) B(x) \bmod (x^4 \mp 1)$ over $\mathbb{Q}/\mathbb{Z}[\frac{1}{2}]$ (`CoeffDomain::DyadicQuarterInt`, $u,v \in \{-1,0,+1\}$ and dyadic shift weights $4 w \in \{0, \pm 1, \pm 2, \pm 4\}$) against the **Schönhage–Strassen (1971) Fermat ring** $\mathbb{Z}/F_2\mathbb{Z} = \mathbb{Z}/17\mathbb{Z}$ ($F_2 = 2^4 + 1 = 17$, `CoeffDomain::Fermat17Shift`), restricting all entries of $u, v, w$ to **pure signed powers of 2 (bit-shifts)** $\{0, \pm 1, \pm 2, \pm 4, \pm 8\} \pmod{17}$.
   - General multilinear moves include 1-shared-factor shears, coherent 2D subspace symmetric butterfly rotations, 2-factor shift-collinear merges, rank-1 splits, and conditional Boltzmann Gibbs updates (`R = 16` replicas).

---

## 2. Part 1 Results: ZK-SNARK (`R1CS`) Quadratic Constraint Minimization

All exported `(A, B, C)` sparse constraint systems in `results.json` were verified by `verify_zk_strassen.py` across **100 random field assignments** in $\mathbb{F}_p$ ($p = 2^{61} - 1$) per compiler (`2,100` full R1CS witness solves & constraint checks).

| Gadget | Naïve R1CS (`nnz`) | Greedy CSE (`nnz`) | `Sim` MDL (`nnz`) | Reduction vs. Naïve | Reduction vs. CSE | `Sim` MDL Cost | Runtime (ms) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `poseidon_sbox_x5` ($x^5$) | `4` (`12`) | `4` (`12`) | **`3`** (`9`) | `-25.0%` | `-25.0%` | `60.45` | `378.17` |
| `rescue_sbox_x7` ($x^7$) | `6` (`18`) | `6` (`18`) | **`4`** (`12`) | `-33.3%` | `-33.3%` | `80.60` | `472.33` |
| `mimc_sbox_x11` ($x^{11}$) | `10` (`30`) | `10` (`30`) | **`5`** (`15`) | `-50.0%` | `-50.0%` | `100.75` | `533.66` |
| `elementary_sym_e2_4vars` ($\sum_{i<j} x_i x_j$) | `6` (`23`) | `6` (`23`) | **`3`** (`13`) | `-50.0%` | `-50.0%` | `60.65` | `238.71` |
| `zk_mux4_dot_product` (2-bit 4-way mux) | `8` (`31`) | `8` (`31`) | **`3`** (`16`) | `-62.5%` | `-62.5%` | `60.80` | `514.53` |
| `poly_horner_bivariate` (dense deg-4, 15 terms) | `26` (`92`) | `12` (`50`) | **`5`** (`32`) | `-80.8%` | `-58.3%` | `101.60` | `713.15` |
| `edwards_curve_add_num` ($a = 168700$) | `4` (`14`) | `4` (`14`) | **`3`** (`14`) | `-25.0%` | `-25.0%` | `60.70` | `231.82` |
| **Total (7 Gadgets)** | **`64`** (`220`) | **`50`** (`178`) | **`26`** (`111`) | **`-59.4%`** | **`-48.0%`** | `525.55` | `3082.37` |

Key highlights:
- **`poly_horner_bivariate`**: Collapses `26` naive multiplications (`12` after monomial CSE) down to **`5` R1CS constraints** via quadratic-basis Paterson–Stockmeyer factoring, outperforming univariate-in-$x$ Bivariate Horner (`6` constraints).
- **`elementary_sym_e2_4vars`**: Discovers the 3-constraint balanced tree $x_1 x_2 + x_3 x_4 + (x_1 + x_2)(x_3 + x_4)$ (`13` nonzeros), outperforming Newton's 5-squaring identity.
- **`edwards_curve_add_num`**: Discovers the 3-constraint Karatsuba curve numerator system `(x1*x2 = w0, y1*y2 = 168700*w0 + Ny, (x1 - y1)*(x2 - y2) = 168701*w0 - Nx + Ny)`.

---

## 3. Part 2 Results: Bilinear Complexity & Strassen–Winograd Matrix Multiplication

Every discovered decomposition has exact `residual_L1 = 0` and passes symbolic `sympy.expand` verification over $\mathbb{Z}[a, b]$ and $\mathbb{F}_2[a, b]$.

| Benchmark | Domain / Wire Metric | Rank ($R_0 \to R^*$) | Raw NNZ ($\|u\|_0+\|v\|_0+\|w\|_0$) | CSE Additions ($U / V / W^T$) | Runtime (ms) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `gauss_complex_karatsuba_2` | $\mathbb{Z}$ / Raw NNZ | **`4 -> 3`** ($O(N^{1.58496})$) | `12 -> 13` | `5` (`2 / 1 / 2`) | `16.44` |
| `skew_3x3_lie_cross_prod` ($\mathfrak{so}(3)$ cross prod) | $\mathbb{Z}$ / Raw NNZ | **`6 -> 5`** | `18 -> 24` | `10` (`3 / 2 / 5`) | `80.80` |
| `poly_deg2_mult_3x3` (deg-2 Cauchy product) | $\mathbb{Z}$ / Raw NNZ | **`9 -> 6`** | `27 -> 30` | `13` (`3 / 3 / 7`) | `163.51` |
| `sym_mat2x2_mult` ($2\times 2$ symmetric product) | $\mathbb{Z}$ / Raw NNZ | **`8 -> 6`** | `24 -> 24` | `8` (`2 / 2 / 4`) | `348.14` |
| `strassen_2x2_gf2` ($\langle 2,2,2\rangle$ mod 2) | $\mathbb{F}_2$ / Raw NNZ | **`8 -> 7`** ($O(N^{2.80735})$) | `24 -> 36` | `18` (`5 / 5 / 8`) | `395.33` |
| `strassen_2x2_int_canonical` ($\langle 2,2,2\rangle$) | $\mathbb{Z}$ / Raw NNZ | **`8 -> 7`** ($O(N^{2.80735})$) | `24 ->` **`36`** | `18` (`5 / 5 / 8`) | `1718.90` |
| `strassen_2x2_int_winograd_mdl` ($\langle 2,2,2\rangle$) | $\mathbb{Z}$ / Hierarchical CSE | **`8 -> 7`** ($O(N^{2.80735})$) | `24 -> 42` | **`15`** (`4 / 4 / 7`) | `2119.40` |

- Under one-level wire MDL, `strassen_2x2_int_canonical` reaches the global sparsity minimum of **`36` nonzeros** (`18` additions).
- Under hierarchical linear-CSE MDL, `strassen_2x2_int_winograd_mdl` traverses the unimodular equivalence orbit to **`7` multiplications + `15` additions** (`4` pre-additions on $A$, `4` pre-additions on $B$, `7` post-additions on $M$), matching Winograd (1971) and Probert's (1976) lower bound of 15 additions.

---

## 4. Part 3 Results: Polynomial Convolution & Fermat-Ring Schönhage–Strassen Discovery

Starting strictly from the raw `16`-multiplication schoolbook convolution tensors for $x^4 - 1$ and $x^4 + 1$, `Sim` autonomously discovers both Winograd's 5-multiplication rational/dyadic CRT convolution and Schönhage & Strassen's 4-multiplication Fermat-ring NTT with 8-butterfly Radix-2 transforms:

| Benchmark | Ring / Shift Alphabet | Rank ($R_0 \to R^*$) | Raw NNZ | Butterfly / CSE Ops ($U / V / W^T$) | Runtime (ms) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `cyclic_conv4_int` ($A(x)B(x) \bmod (x^4 - 1)$) | $\mathbb{Z}[\frac{1}{2}]$ ($u,v \in \{0,\pm 1\}$, $4w \in \{0,\pm 1,\pm 2\}$) | **`16 -> 5`** | `48 -> 50` | `25` (`9 / 8 / 8`) | `941.94` |
| `schonhage_strassen_fermat17_conv4` ($\bmod (x^4 - 1, 17)$) | $\mathbb{Z}/17\mathbb{Z}$ ($\{0, \pm 1, \pm 2, \pm 4, \pm 8\}$) | **`16 -> 4`** | `48 -> 48` | **`24`** (**`8 / 8 / 8`**) | `2021.39` |
| `negacyclic_fermat17_conv4` ($\bmod (x^4 + 1, 17)$) | $\mathbb{Z}/17\mathbb{Z}$ ($\{0, \pm 1, \pm 2, \pm 4, \pm 8\}$) | **`16 -> 4`** | `48 -> 48` | **`24`** (**`8 / 8 / 8`**) | `2200.39` |

### Why Over $\mathbb{Q}/\mathbb{Z}[\frac{1}{2}]$ Stops at `5`, While Fermat Ring $\mathbb{Z}/17\mathbb{Z}$ Reaches `4`

1. **4-Point Cyclic Convolution over $\mathbb{Z}[\frac{1}{2}]$ (`cyclic_conv4_int`, `16 -> 5` multiplications)**:
   - Over $\mathbb{Q}$, $x^4 - 1 = (x - 1)(x + 1)(x^2 + 1)$ splits into $k = 3$ irreducible factors because $\sqrt{-1} \notin \mathbb{Q}$. By Winograd's theorem, the minimal bilinear complexity over $\mathbb{Q}$ is $2n - k = 8 - 3 = \mathbf{5}$ multiplications (note also that partial fractions $\frac{1}{x^4-1} = \frac{1/4}{x-1} - \frac{1/4}{x+1} - \frac{1/2}{x^2+1}$ make dyadic bit-shifts $\frac{1}{4}, \frac{1}{2}$ intrinsic to any ternary-$u,v$ rank-5 identity; without dyadic shifts, reducing mod 2 ramifies $x^4 - 1 \equiv (x+1)^4 \pmod 2$ and prevents rank $< 8$).
   - `Sim` autonomously discovers 1 evaluation at $x = -1$ (`m2`), 1 evaluation at $x = +1$ (`m3`), and 3 Karatsuba/Gauss products modulo $x^2 + 1$ (`m1, m4, m5`):
     $$m_1 = (a_0 - a_2)(b_0 - b_1 - b_2 + b_3), \qquad m_2 = (a_0 - a_1 + a_2 - a_3)(b_0 - b_1 + b_2 - b_3),$$
     $$m_3 = (a_0 + a_1 + a_2 + a_3)(b_0 + b_1 + b_2 + b_3), \qquad m_4 = (a_1 - a_3)(b_0 + b_1 - b_2 - b_3), \qquad m_5 = (a_0 + a_1 - a_2 - a_3)(b_0 - b_2),$$
     $$c_0 = \tfrac{1}{4}(m_2 + m_3 - 2 m_4 + 2 m_5), \; c_1 = \tfrac{1}{4}(-2 m_1 - m_2 + m_3 + 2 m_5), \; c_2 = \tfrac{1}{4}(m_2 + m_3 + 2 m_4 - 2 m_5), \; c_3 = \tfrac{1}{4}(2 m_1 - m_2 + m_3 - 2 m_5).$$

2. **Schönhage–Strassen Fermat-Ring Cyclic Convolution (`schonhage_strassen_fermat17_conv4`, `16 -> 4` multiplications + `8/8/8` butterflies)**:
   - Modulo the Fermat number $F_2 = 2^4 + 1 = 17$, $\omega = 4 = 2^2$ satisfies $\omega^2 = 16 \equiv -1 \pmod{17}$, so $x^2 + 1 \equiv (x - 4)(x + 4) \pmod{17}$ splits using pure bit-shifts!
   - `Sim` collapses `16 -> 4` pointwise evaluations at $\{4, -4, 1, -1\}$ and compresses $U, V, W^T$ into **8-addition Radix-2 Cooley–Tukey / Gentleman–Sande butterflies** (`sA1 = a0 - a2, sA2 = a0 + a2, sA3 = a1 - a3, sA4 = a1 + a3`, followed by `sA1 ± 4*sA3` and `sA2 ± sA4`).

3. **Schönhage–Strassen Fermat-Ring Negacyclic Convolution (`negacyclic_fermat17_conv4`, `16 -> 4` multiplications + `8/8/8` butterflies)**:
   - In actual Schönhage–Strassen large-integer multiplication, recursively multiplying integers modulo $2^{2^m} + 1$ requires **negacyclic** convolution modulo $(x^4 + 1, 17)$. Over $\mathbb{Q}$, $x^4 + 1$ is irreducible (requiring $2 \cdot 4 - 1 = 7$ multiplications), whereas modulo $17$, all 4 roots of $x^4 + 1 \equiv 0 \pmod{17}$ are **odd powers of 2**: $\{2^1, 2^3, 2^5, 2^7\} \equiv \{2, 8, -2, -8\} \pmod{17}$!
   - With zero prior root-of-unity or FFT knowledge, `Sim` collapses `16 -> 4` pointwise multiplications and synthesizes the exact **8-butterfly Radix-2 Fermat NTT** (reducing linear transform cost from `12` naive additions per matrix to $N \log_2 N = 8$):
     - **Forward Radix-2 Fermat Butterfly ($A \mapsto \hat{A}$, 8 shift-add ops; identical on $B \mapsto \hat{B}$)**:
       $$s_{A1} = a_0 - 4 a_2, \quad s_{A2} = a_0 + 4 a_2, \quad s_{A3} = a_1 - 4 a_3, \quad s_{A4} = a_1 + 4 a_3,$$
       $$\hat{a}_1 = s_{A1} + 8 s_{A3}, \quad \hat{a}_2 = s_{A2} - 2 s_{A4}, \quad \hat{a}_3 = s_{A1} - 8 s_{A3}, \quad \hat{a}_4 = s_{A2} + 2 s_{A4}.$$
     - **Pointwise Fermat Products (4 mults)**:
       $$m_1 = \hat{a}_1 \hat{b}_1, \quad m_2 = \hat{a}_2 \hat{b}_2, \quad m_3 = \hat{a}_3 \hat{b}_3, \quad m_4 = \hat{a}_4 \hat{b}_4.$$
     - **Inverse Radix-2 Fermat Butterfly ($M \mapsto C \bmod 17$, 8 shift-add ops, using $4^{-1} \equiv -4 \pmod{17}$)**:
       $$s_{C1} = m_1 - m_3, \quad s_{C2} = m_1 + m_3, \quad s_{C3} = m_2 - m_4, \quad s_{C4} = m_2 + m_4,$$
       $$c_0 \equiv -4 s_{C2} - 4 s_{C4}, \quad c_1 \equiv 8 s_{C1} + 2 s_{C3}, \quad c_2 \equiv s_{C2} - s_{C4}, \quad c_3 \equiv -2 s_{C1} - 8 s_{C3} \pmod{17}.$$

---

## 5. Reproducing & Verifying

```bash
cd /home/crod569/antigravity/simplification/experiments/zksnark_strassen
CARGO_HOME=/home/crod569/antigravity/simplification/.toolchain/cargo \
PATH=/home/crod569/antigravity/simplification/.toolchain/rust/bin:/usr/bin:/bin \
cargo run --release

python3 verify_zk_strassen.py
```

Total Rust benchmark wall-clock execution time across all 17 benchmarks (7 R1CS + 7 Bilinear + 3 Convolution/Schönhage–Strassen) is **13.09 s**, with 100% pass across all field, symbolic `sympy`, and mod-17 checks.
