# Lean Ethereum L1 zkEVM (`eth_zkvm`): R1CS & Tower-Field Compression via Two-Part MDL

## 1. Overview & Motivation

Ethereum's proposed ZK-SNARK-based L1 execution layer (*Lean Ethereum* / `EIP-8025` optional L1 execution proofs / `leanVM` and `RISC-V RV32IM` zkVMs such as `SP1`, `OpenVM`, and `Risc0`) shifts protocol bottlenecks from native CPU execution to **algebraic proof witness size and non-linear constraint count** across two mathematical regimes:

1. **Prime-Field AIR / R1CS Execution & WHIR Recursion (`Plonky3` KoalaBear & BabyBear)**:
   - **KoalaBear**: $p_{\text{KB}} = 2^{31} - 2^{24} + 1 = 2130706433$ ($2$-adicity $24$; $\gcd(3, p_{\text{KB}}-1) = 1$ enabling degree-$3$ `Poseidon2`; $3^{(p_{\text{KB}}-1)/2} \equiv -1 \pmod{p_{\text{KB}}}$ so $\mathbb{F}_{p^4} = \mathbb{F}_p[X]/(X^4 - 3)$ is an irreducible quartic extension used in WHIR/FRI/sumcheck recursion).
   - **BabyBear**: $p_{\text{BB}} = 2^{31} - 2^{27} + 1 = 2013265921$ ($2$-adicity $27$; $\gcd(3, p_{\text{BB}}-1) = 3$, requiring degree-$7$ `Poseidon2` S-boxes $x^7$).
2. **Binary Tower Proof Systems (`Binius` / Binary `leanVM`)**:
   - **Wiedemann Binary Tower**: $\mathbb{F}_{2^4} = \mathbb{F}_2[x_0, x_1] / (x_0^2 + x_0 + 1,\; x_1^2 + x_1 x_0 + 1)$, where bitwise `XOR` gates are cheap/linear in commitment schemes while non-linear `AND` gates require multiplication witnesses.

This standalone Rust crate (`experiments/eth_zkvm/`, zero external dependencies) evaluates **`Simmy`** (Coupled Parallel Tempering over Rissanen's Two-Part Minimum Description Length $L(D) + L(F \mid D)$) starting strictly from **unfactored schoolbook tensors and flat minterm polynomials**—with **zero** hardcoded Karatsuba, Toom-Cook, Shannon-mux, or Keccak identities—against:
- **Naive Lowering** (unshared syntax-tree / schoolbook expansion),
- **Unhandicapped Sign-Canonical Greedy CSE** (canonicalizing linear combinations up to $\pm 1$ and commutative operand ordering before deduplicating products), and
- **Hand-Optimized Reference Circuits** (`Plonky3`'s 9-multiplication nested Karatsuba $\mathbb{F}_{p^4}$ tower, standard 10-constraint 5-lane Keccak-$\chi$, 9-mult 4-limb Karatsuba `U256`, and 6-mult `BN254` $\mathbb{F}_{p^3}$ Karatsuba).

---

## 2. Two-Part MDL Objectives & Zero-Prior Guarantees

1. **R1CS Quadratic Constraint MDL (`src/r1cs.rs`)**:
   In rank-1 constraint systems $(A w) \circ (B w) = C w \pmod p$, arbitrary $\mathbb{F}_p$-linear combinations inside $A, B, C$ require **zero** auxiliary witness columns, whereas every non-linear multiplication gate requires **one** R1CS row and **one** witness column:
   $$E_{\text{R1CS}}(D, F) = 20.0 \cdot |D_{\text{mult}}| + 0.05 \cdot \bigl(\text{nnz}(A) + \text{nnz}(B) + \text{nnz}(C)\bigr)$$
   `Sim` searches strictly via **six universal commutative-ring identities**: distributive factoring $A B + A C \to A(B + C)$, distributive splitting, multiplicative associativity $(AB)C \leftrightarrow A(BC)$, nested associative tunneling, bilinear Karatsuba completion $ad + bc = (a+b)(d+c) - ac - bd$, and odd-prime binomial polarization $ab = 2^{-1}((a+b)^2 - a^2 - b^2)$.

2. **Discrete Tower & Limb Two-Part Linear-CSE MDL (`src/bilinear.rs`)**:
   For native field/hardware circuits where coefficient multiplications must remain unit shifts ($\{-1, 0, +1\}$ or $\mathbb{F}_2$):
   $$E_{\text{2-Part}}(U, V, W) = \lambda_{\text{rank}} R + \lambda_{\text{cse}} \bigl(|D_U| + |D_V| + |D_W|\bigr) + \lambda_{\text{raw}} \text{nnz}(U, V, W)$$
   where $|D_U|, |D_V|, |D_W|$ are the exact addition/XOR counts after sign-canonical Common-Subexpression Elimination across the pre-multiplier ($U, V$) and post-multiplier ($W$) linear networks.

3. **Recursive-SNARK R1CS Witness-MDL Subspace/Annihilator Search (`src/bilinear.rs`)**:
   Inside a recursive SNARK verifier over $\mathbb{F}_p$, small integer/rational weights in $U, V, W$ are absorbed for free into the sparse $(A, B, C)$ matrices. Descending target rank $R$ from schoolbook down to $\max(m, n)$ using Dual-Annihilator Ternary Parallel Tempering over $\ker(T_{\text{sym}}) \subset \mathbb{F}_p^{m(m+1)/2}$ coupled with primal Block-Gibbs subspace annealing autonomously transitions from **Karatsuba** (`9` or `6` mults) to **Toom-Cook / Winograd interpolation** (`7`, `8`, or `5` witness mults).

---

## 3. Summary Results

Total release wall-clock runtime across all **15 benchmarks**: **`12.83 s`** (`12,833.12 ms`). Every exported circuit in [`results.json`](file:///home/crod569/antigravity/simplification/experiments/eth_zkvm/results.json) passes [`verify_eth_zkvm.py`](file:///home/crod569/antigravity/simplification/experiments/eth_zkvm/verify_eth_zkvm.py) **100%** (200 randomized $\mathbb{F}_p$ witness/constraint executions per R1CS gadget, exact SymPy polynomial-ring identities, and exhaustive $2^8 = 256$-pair truth-table verification over $\mathbb{F}_{2^4}$).

### 3.1 Suite 1: `RV32IM` / `leanISA` Step-Transition Muxes & L1 Crypto Gadgets

| Benchmark | Prime Field | Naive Constraints (`nnz`) | Unhandicapped CSE (`nnz`) | `Sim` R1CS MDL (`nnz`) | Gain vs. CSE | Time (`ms`) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| `rv32i_alu_mux8` (3-bit, 8-op ALU mux) | KoalaBear | 24 (91) | 20 (75) | **7** (44) | **-65.0%** | 640.2 |
| `rv32im_full_decode16` (4-bit, 16-op `RV32IM`) | KoalaBear | 64 (239) | 44 (163) | **24** (133) | **-45.5%** | 3189.7 |
| `leanisa_branch_cond4` (`BEQ/BNE/BLTU/BGEU` + `pc'`) | KoalaBear | 26 (99) | 14 (57) | **4** (21) | **-71.4%** | 831.7 |
| `poseidon2_koalabear_x3` ($y = x^3$) | KoalaBear | 2 (6) | 2 (6) | **2** (6) | 0.0% (opt) | 23.0 |
| `poseidon2_babybear_x7` ($y = x^7$) | BabyBear | 6 (18) | 6 (18) | **4** (12) | **-33.3%** | 157.0 |
| `keccak_chi_row5` (5-lane L1 Keccak-f $\chi$) | KoalaBear | 15 (65) | 10 (45) | **8** (44) | **-20.0%** | 326.3 |

#### Notable Autonomous Circuit Discoveries (Suite 1)

1. **`leanisa_branch_cond4` (`26 -> 14 -> 4` R1CS constraints, `-71.4%` vs CSE)**:
   Starting from the expanded 26-multiplication flat AIR minterm expression for `BEQ/BNE/BLTU/BGEU` coupled with `pc_next = take * pc_jump + (1 - take) * (pc + 4)`, `Sim` discovers an exact **4-constraint** circuit:
   ```text
   (br) * (pc - pc_jump)             = w0
   (f1) * (z - lt)                   = w1
   (f0) * (z - w1)                   = w2
   (-4*br - w0) * (f0 + z - w1 - 2*w2) = -4 - pc + pc_next
   ```
   Here `z - w1 = (1 - f1)*z + f1*lt` selects between the zero (`z`) and unsigned-less-than (`lt`) flags, `f0 + (z - w1) - 2*w2` synthesizes the arithmetic `XOR` polarity inversion for `BNE`/`BGEU` using a single product `w2`, and `-4*br - w0 = br*(pc_jump - pc - 4)` fuses the branch-enable mask directly with the PC delta.

2. **`keccak_chi_row5` (`15 -> 10 -> 8` R1CS constraints, beating standard 10-constraint Keccak-$\chi$ by `-20.0%`)**:
   For $y_i = a_i \oplus ((\neg a_{i+1}) \wedge a_{i+2})$ ($i \in \mathbb{Z}_5$), standard R1CS gadgets (and Unhandicapped CSE) allocate `5` AND witnesses $p_i = (1 - a_{i+1}) a_{i+2}$ plus `5` XOR witnesses $y_i = a_i + p_i - 2 a_i p_i$ (`10` constraints total). `Sim` discovers **asymmetric cross-lane quadratic sharing** in `8` constraints:
   ```text
   (a1) * (a2)                 = w0
   (a0) * (a2 - w0)            = (1/2)*a0 + (1/2)*a2 + (-1/2)*w0 + (-1/2)*y0
   (a2) * (a3)                 = w1
   (a1) * (a3 - w1)            = (1/2)*a1 + (1/2)*a3 + (-1/2)*w1 + (-1/2)*y1
   (-2*a2 - a3 + 2*w1) * (a4)  = -a2 - a4 + y2
   (a0) * (a4)                 = w2
   (a0 - w2) * (a3)            = (1/2)*a0 + (1/2)*a3 + (-1/2)*w2 + (-1/2)*y3
   (a0 + 2*a4 - 2*w2) * (a1)   = a1 + a4 - y4
   ```
   Instead of materializing all five adjacent products $a_{i+1} a_{i+2}$, `Sim` materializes only **three** (`w0 = a1*a2`, `w1 = a2*a3`, `w2 = a0*a4`) and eliminates `a3*a4` (lane 2) and `a0*a1` (lane 4) by factoring `a4` and `a1` onto the right-hand side of the lane constraint:
   $$(-2 a_2 - a_3 + 2 a_2 a_3) a_4 = -2 a_2 a_4 - a_3 a_4 + 2 a_2 a_3 a_4 = y_2 - a_2 - a_4.$$
   Across a full 24-round Ethereum L1 `Keccak-f[1600]` permutation (`24 * 5 * 64 = 7,680` $\chi$-rows), reducing each 5-lane row from `10` to `8` constraints saves **`15,360` R1CS constraints per Keccak permutation**.

3. **`rv32i_alu_mux8` (`24 -> 20 -> 7` R1CS constraints)**:
   From flat 3-bit minterms (`24` products), Unhandicapped CSE stops at `20` constraints (sharing boolean prefix cubes across adjacent pairs), whereas `Sim` discovers the global-optimum **$2^3 - 1 = 7$-constraint** finite-difference Kronecker mux tree.

---

### 3.2 Suite 2 & Suite 3: Discrete Tower & Limb Bilinear Compression (`Plonky3`, `Binius`, `U256`, `BN254`)

| Benchmark | Domain / Mode | Schoolbook Mults | Reference Karatsuba | `Sim` Mults / ANDs | Naive Adds/XORs | `Sim` CSE Adds/XORs (`U/V/W`) | Time (`ms`) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `fp4_koalabear_tower_mdl` ($\mathbb{F}_p[X]/(X^4-3)$) | $\mathbb{Z}_{\text{ext}}$ (2-Part) | 16 | 9 (`Plonky3`) | **9** | 35 | **25** (`5/5/15`) | 3138.3 |
| `binius_gf2_4_1part_mdl` (Wiedemann $\mathbb{F}_{2^4}$) | $\mathbb{F}_2$ (1-Part) | 16 | 9 (Tower) | **9** | 26 | **21** (`5/5/11`) | 428.7 |
| `binius_gf2_4_2part_xor_mdl` (Wiedemann $\mathbb{F}_{2^4}$) | $\mathbb{F}_2$ (2-Part) | 16 | 9 (Tower) | **9** | 26 | **20** (`5/5/10`) | 1319.5 |
| `evm_u256_4limb_karatsuba_mdl` (4-limb `U256`) | $\mathbb{Z}$ (2-Part) | 16 | 9 | **9** | 32 | **22** (`5/5/12`) | 2051.4 |
| `eip197_bn254_fp2` ($\mathbb{F}_p[u]/(u^2+1)$) | $\mathbb{Z}$ (2-Part) | 4 | 3 | **3** | 5 | **5** (`2/1/2`) | 16.5 |
| `eip197_bn254_fp3_karatsuba` ($\mathbb{F}_p[v]/(v^3-2)$) | $\mathbb{Z}_{\text{ext}}$ (2-Part) | 9 | 6 | **6** | 15 | **14** (`3/3/8`) | 233.0 |

- **Autonomous Rediscovery of `Plonky3` Quartic Karatsuba (`fp4_koalabear_tower_mdl`)**: Under unit-shift ternary inputs ($u, v \in \{-1, 0, +1\}$), `Sim` collapses the 16-term $X^4 - 3$ tensor to **9** multiplications with **25** shared additions, matching `Plonky3`'s hand-structured quadratic-over-quadratic tower $\mathbb{F}_p \subset \mathbb{F}_{p^2} \subset \mathbb{F}_{p^4}$ without being given the intermediate subfield $Y = X^2$.
- **Wiedemann Binary Tower $\mathbb{F}_{2^4}$ (`binius_gf2_4_2part_xor_mdl`)**: Given only the raw $4 \times 4 \times 4$ $\mathbb{F}_2$ tensor of $\mathbb{F}_2[x_0, x_1]/(x_0^2 + x_0 + 1, x_1^2 + x_1 x_0 + 1)$, `Sim` compresses `16 -> 9` bitwise `AND`s (`-43.8%`) and reduces the linear `XOR` network from `26` unshared XORs (`21` under 1-Part MDL) down to **`20` shared XOR gates** (`5` pre-XORs on $a$, `5` pre-XORs on $b$, `10` post-XORs on $m$), exhaustively verified on all $256 \times 256$ — i.e. all $2^8 = 256$ — pairs $(a, b) \in \mathbb{F}_{2^4} \times \mathbb{F}_{2^4}$.

---

### 3.3 Suite 2 & Suite 4 (Recursive SNARK Regime): Beating Karatsuba in R1CS Witness Columns

When multiplying extension-field or multi-limb values *inside* an R1CS / Plonkish recursive verifier over KoalaBear, linear combinations with field constants cost zero extra witness columns. Changing **only** the MDL cost model from unit-wire cost to R1CS witness-column cost causes `Sim` to automatically switch from Karatsuba to **Toom-Cook interpolation**, strictly beating hand-written Karatsuba baselines:

| Benchmark (KoalaBear $p = 2^{31} - 2^{24} + 1$) | Schoolbook Mults | Hand-Optimized Karatsuba / `Plonky3` | `Sim` R1CS Witness Mults | Gain vs. Karatsuba | R1CS `nnz` | Time (`ms`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `fp4_koalabear_r1cs_7mult` (WHIR $\mathbb{F}_p[X]/(X^4 - 3)$) | 16 | 9 (`Plonky3` tower) | **8** | **-11.1%** | 77 | 326.2 |
| `evm_u256_4limb_toom4_r1cs` (4-limb `U256` polynomial product) | 16 | 9 (Nested Karatsuba) | **7** | **-22.2%** | 81 | 97.3 |
| `eip197_bn254_fp3_toom3_r1cs` (Cubic $\mathbb{F}_p[v]/(v^3 - 2)$) | 9 | 6 (3-way Karatsuba) | **5** | **-16.7%** | 39 | 46.2 |

- **4-Limb `U256` (`16 -> 9 -> 7` witness mults, `-22.2%` vs Karatsuba in `97.3 ms`)**: Dual-Annihilator Parallel Tempering over $\ker(T_{\text{sym}}) \subset \mathbb{F}_p^{10}$ autonomously discovers exact 7-point Toom-Cook-4 at $\{0, \infty, +1, -1, +2, -2, -1/2\}$:
  ```text
  m1 = (a3) * (b3)
  m2 = (a0) * (b0)
  m3 = (a0 - a1 + a2 - a3) * (b0 - b1 + b2 - b3)
  m4 = (a0 + a1 + a2 + a3) * (b0 + b1 + b2 + b3)
  m5 = (a0 - 2*a1 + 4*a2 - 8*a3) * (b0 - 2*b1 + 4*b2 - 8*b3)
  m6 = (a0 + 2*a1 + 4*a2 + 8*a3) * (b0 + 2*b1 + 4*b2 + 8*b3)
  m7 = (8*a0 - 4*a1 + 2*a2 - a3) * (8*b0 - 4*b1 + 2*b2 - b3)
  ```
- **KoalaBear WHIR Quartic Extension $\mathbb{F}_{p^4}$ (`16 -> 9 -> 8` witness mults, `-11.1%` vs `Plonky3`)**: `Sim` discovers an 8-multiplication hybrid Toom-4 / Karatsuba circuit modulo $X^4 - 3$, saving one witness column and one non-linear constraint on every quartic extension multiplication in recursive verification.
- **Cubic Extension $\mathbb{F}_{p^3}$ (`9 -> 6 -> 5` witness mults, `-16.7%` vs Karatsuba in `46.2 ms`)**: `Sim` discovers the exact 5-point Toom-3 interpolation $\{0, \infty, +1, -1, -2\}$ modulo $v^3 - 2$.

---

## 4. Reproducibility

```bash
cd experiments/eth_zkvm
CARGO_HOME=/home/crod569/antigravity/simplification/.toolchain/cargo \
PATH=/home/crod569/antigravity/simplification/.toolchain/rust/bin:/usr/bin:/bin \
cargo run --release
python3 verify_eth_zkvm.py
```
