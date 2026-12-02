# `Sim` Boolean, Synthesizable Verilog RTL, Living-DNA (`Cello`), & `MCSP` Synthesis Results

**Directory**: `/home/crod569/antigravity/simplification/experiments/verilog_bio_mcsp/`  
**Engine**: Standalone Rust 1.100.1 (`SplitMix64`, zero external crates) implementing Coupled Parallel Tempering (`R = 8` replicas) + Rissanen Two-Part MDL (`L(D) + L(F | D)`) vs. Single-Part Tree Formula MDL (`L(F)`, `fanout = 1`) + dense bit-packed Truth-Table Logical Equivalence Checking (`LEC`), compared head-to-head against both **`Greedy (strash)`** and **un-handicapped `Greedy + FRAIG` (`lec_merge = true`)** (`ABC` `rewrite + fraig` / `resyn2`-style `k = 3` cut rewriting over all `TOP_K = 6` precomputed 256-function `SmallDag` realizations with exact functional truth-table sweeping on every step).  
**Independent Verification**: `python3 verify_circuits.py` — **51 circuits** (**27** synthesizable `.v` files in `verilog_out/`, where `greedy_*.v` is the un-handicapped `Greedy + FRAIG` output, + **24** Cello JSON `{NOR2, NOT}` netlists in `results.json`), **4,384** exhaustive truth-table vector simulations, **0 mismatches**.

---

## 0. Solver Architecture Transparency & $n \le 10$ Dense `LEC` Horizon

To ensure complete methodological transparency across baselines and complexity regimes:

1. **Exact Baseline Parity (`Greedy (strash)` vs. `Greedy + FRAIG` vs. `Sim`)**:
   - **`Greedy (strash)`** (`src/greedy_cut.rs`, `enable_fraig = false`): Iterative `k = 3` cut rewriting (`max_cuts = 14`) with structural hashing (`strash`) and dead-code elimination, accepting strict local energy reductions (`T = 0`).
   - **`Greedy + FRAIG` (`lec_merge = true`)** (`src/greedy_cut.rs`, default `greedy_cut_rewrite` used for `greedy_*.v` and `"greedy"` in `results.json`): Un-handicapped `ABC` `resyn2`/`fraig`-equivalent baseline. Uses the **exact same `lec_merge = true` functional truth-table merging** on initialization and after every cut replacement as `Sim`, and evaluates **all `TOP_K = 6` diverse library realizations** per 3-input cut for up to 24 passes until convergence.
   - **`Sim` (`R = 8` Coupled Parallel Tempering + Two-Part MDL)** (`src/sim_engine.rs`): Uses the exact same `CutLibrary` and `lec_merge = true` sweeping (in `TwoPartDag` mode; disabled in `SinglePartFormula` mode where `fanout = 1` is enforced), driven by a 4-family MCMC proposal distribution plus a specialized `CryptoMC` pre-solver:
     - **`34%` Multi-topology `k = 3` cut resynthesis** (`propose_cut_variant`): samples across `TOP_K = 6` realizations at temperature $T_r$, accepting uphill topological variants that unlock cross-cone sharing.
     - **`26%` Equational algebraic / Boolean rewrites** (`propose_equational_rewrite`): associativity, distributivity, De Morgan push/pull, `NOR` absorption (`nor(a, not(b)) <-> nor(a, nor(a, b))`), Full-Adder Carry-`XOR` bridges (`(a&b)|(c&(a|b)) <-> (a&b)|(c&(a^b))`), and `MUX` expansion.
     - **`24%` Classical Ashenhurst & Curtis functional decomposition** (`propose_chart_decomposition`): inspects conditioned 1-wire Ashenhurst charts ($\le 2$ distinct column functions, $|Z| \in \{0, 1, 2\}$) and disjoint 2-wire Curtis charts ($\le 4$ distinct column functions with random $4! = 24$ 2-bit encodings), plus Shannon cofactor steps.
     - **`16%` Cross-cone `LEC` dictionary wire-sharing & algebraic division** (`propose_dictionary_sharing`, `TwoPartDag` only): 1-gate upstream dictionary lookups and support-reducing `XOR`/`NOR` cofactor division.
     - **Specialized `CryptoMC` `GF(2)` Solver (`anneal_crypto_mc`)**: When `basis == SynthesisBasis::CryptoMC` and $n \le 6$, `run_sim_synthesis` warm-starts half of its replicas using an $R = 8$ Parallel Tempering search directly over nonlinear `AND`-gate dictionaries $g_1, \dots, g_K$, guided by exact 64-bit Möbius ANF nonlinear-subspace distance (`fast_anf_subspace_dist`) + greedy Paar/Boyar–Peralta shared-`XOR` common-subexpression elimination (`materialize_mc_netlist`).

2. **Scope & Scaling Horizon ($n \le 10$ Dense Truth-Table `LEC`)**:
   - Every node's Boolean function is stored as an inline `TruthTable` of `MAX_WORDS = 16` $\times$ `u64` (`1,024` bits, supporting **$n \le 10$ primary inputs**: 1 CPU word for $n \le 6$, 256 bits for $n \le 8$, 1,024 bits for $n = 10$).
   - This makes exact `LEC`, functional `FRAIG` deduplication, Khrapchenko complexity computation, and Ashenhurst/Curtis column-multiplicity checks $O(1)$ bitwise register operations—ideal for `Cello` genetic circuits ($\le 4\text{--}6$ sensors/regulators), cryptographic 4-bit/5-bit S-boxes, threshold/modulo blocks, and bit-sliced MAC tiles.
   - **Scaling Boundary**: Dense truth tables grow as $2^n$ and do **not** scale directly to monolithic **32-bit or 64-bit** datapaths. Extending `Sim` to wide industrial RTL requires replacing global dense `TruthTable` `LEC` and global support charts with (i) partitioned 64-bit random/guided pattern simulation + incremental SAT-based `FRAIG` sweeping (`cec`/`fraig`), and (ii) applying `Sim`'s Ashenhurst/Curtis and PT rewrite moves inside bounded **$k \le 8\text{--}10$-input local window cuts**.

---

## 1. Domain A — Synthetic Biology: Living *E. coli* `Cello` `{NOR2, NOT}` Genetic Circuits & GRN Compression

In `Cello` (Nielsen & Voigt, *Science* 2016), primary inputs are free environmental sensors, while each internal `NOR2` or `NOT` gate requires **1 transcriptional repressor protein**; host metabolic burden and repressor library size impose a strict viability ceiling at **`<= 12` repressors**.

| Benchmark | Sensors / Outputs | Naive `{NOR2, NOT}` | `Greedy (strash)` | **`Greedy + FRAIG`** | **`Sim` (`R=8` + Two-Part MDL)** | `Sim` (`NOR2` / `NOT`, Depth, `\|D\|`) | Viable (`<=12`): `Greedy+FRAIG` vs. `Sim` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `cello_0x69_xnor_parity` (`0x6996`) | 4 in / 1 out | 58 | 28 | **12** | **12** *(tie)* | `12 / 0`, d=6, `\|D\|=5` | YES (12) / **YES (12)** |
| `cello_majority3` (`0xE8`) | 3 in / 1 out | 13 | **6** | **6** | **6** *(tie)* | `4 / 2`, d=4, `\|D\|=0` | YES (6) / **YES (6)** |
| `cello_mux4` (`2-sel, 2-data`) | 4 in / 1 out | 58 | 21 | **8** | **8** *(tie)* | `8 / 0`, d=6, `\|D\|=2` | YES (8) / **YES (8)** |
| **`cello_0xF601_4in`** | 4 in / 1 out | 51 | 24 | 15 *(toxic)* | **11** *(wins!)* | `9 / 2`, d=7, `\|D\|=3` | **NO (15) $\to$ YES (11)** |
| `cello_half_adder_2out` | 2 in / 2 out | 7 | **5** | **5** | **5** *(tie)* | `3 / 2`, d=3, `\|D\|=1` | YES (5) / **YES (5)** |
| `grn_lac_cellcycle` | 6 genes / 64 states | 24 | **12** | **12** | **12** *(tie)* | `7 / 5`, d=6, `\|D\|=3` | YES (12) / **YES (12)** |

### Honest Ablation & Biological Findings (Domain A)
- **What `FRAIG` Solves vs. Where `Sim` Is Essential (`5/6` vs. `6/6` Viable)**:
  - Without functional sweeping, `Greedy (strash)` brings only **3 / 6** circuits under the `<= 12` repressor limit (`28`, `21`, and `24` repressors on the 4-sensor circuits).
  - Un-handicapping `Greedy` with exact `FRAIG` (`lec_merge = true`) rescues `cello_0x69_xnor_parity` (`28 -> 12`) and `cello_mux4` (`21 -> 8`)—bringing **`Greedy + FRAIG` to 5 / 6 viable**—because our balanced binary SOP builder pairs `(in0, in1)` and `(in2, in3)`, which happens to align with the symmetric `(a, b)` / `(c, d)` XNOR and `(s0, s1)` / `(d0, d1)` mux partitions once `FRAIG` merges functionally identical intermediate nodes across minterms!
  - However, on **`cello_0xF601_4in`**—an **asymmetric** 4-sensor Cello regulatory truth table (`(~a&~b&~c&~d) | (a&b) | (a&~b&(c^d))`) whose optimal decomposition requires 2-wire Curtis factoring on `(c, d)` across asymmetric `(a, b)` cofactors—even **`Greedy + FRAIG` stalls at 15 repressors (exceeding `Cello`'s 12-repressor toxicity ceiling)**, whereas **`Sim` compresses it to 11 repressors (`-27%`), achieving 6 / 6 (`100%`) biological viability**.
- **GRN Hairball Compression (`24 -> 12` Repressors, 100% Attractor Preservation)**:
  - Compresses the 24-gate Jacob–Monod *lac*-`CRP` + `G1/S` (`CycE`/`Rb`) 6-gene network by **50%** while preserving **100% of all $2^6 = 64$ state transitions** and **all 9 fixed-point attractors** (`[9, 10, 17, 18, 42, 44, 45, 50, 52]`, basins `[4, 4, 12, 12, 3, 1, 16, 9, 3]`, `0` spurious cycles).

---

## 2. Domain B — Digital Chip Design: Synthesizable Verilog (`.v`) RTL Synthesis

All 18 Domain B Verilog modules (`orig_*.v`, `greedy_*.v` [`Greedy + FRAIG`], `sim_*.v`) are emitted in `verilog_out/` and verified exhaustively by `verify_circuits.py`.

| Benchmark (`verilog_out/*_<id>.v`) | Objective & Basis | I/O | Orig Total (2-in) | `Greedy (strash)` Total (2-in) | **`Greedy + FRAIG` Total (2-in)** | **`Sim` Total (2-in)** | `AND`s (`FRAIG` $\to$ `Sim`) | `Sim` Gate Breakdown |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`gf16_sbox_area`** | Area-MDL `{AND,OR,XOR,NOT}` | 4 $\to$ 4 | 45 (45) | 29 (27) | 27 (26) | **21 (20)** | 8 $\to$ **6** | `6 AND, 5 OR, 9 XOR, 1 NOT` (d=5) |
| **`gf16_sbox_crypto_mc`** | Crypto-MC (`AND=10, XOR/NOT=1`) | 4 $\to$ 4 | 45 (45) | 30 (30) | 29 (29) | **21 (21)** | 9 $\to$ **5** *(min!)* | `5 AND, 16 XOR, 0 NOT` (d=15) |
| **`maj5`** | Area-MDL `{AND,OR,XOR,NOT}` | 5 $\to$ 1 | 29 (29) | 19 (19) | 19 (19) | **10 (10)** *(min!)* | 11 $\to$ **2** | `2 AND, 2 OR, 6 XOR, 0 NOT` (d=5) |
| **`popcount5`** | Area-MDL `{AND,OR,XOR,NOT}` | 5 $\to$ 3 | 42 (42) | 26 (26) | 25 (25) | **12 (12)** *(min!)* | 12 $\to$ **3** *(min!)* | `3 AND, 9 XOR, 0 NOT` (d=5) |
| **`mod3_6bit`** | Area-MDL `{AND,OR,XOR,NOT}` | 6 $\to$ 1 | 126 (125) | 65 (62) | 66 (64) | **20 (17)** | 29 $\to$ **6** | `6 AND, 4 OR, 7 XOR, 3 NOT` (d=9) |
| `bitnet_mac_slice` | Area-MDL `{AND,OR,XOR,NOT,MUX}` | 10 $\to$ 5 | 56 (49) | 37 (37) | **29 (32)** | **29 (33)** *(tie)* | 9 vs. 11 | `11 AND, 1 OR, 13 XOR, 4 MUX, 0 NOT` (d=9 vs. 10) |

### Key Hardware & Algorithmic Boundary Findings (Domain B)
1. **Decisive Wins Over Un-Handicapped `Greedy + FRAIG` on Non-Bit-Sliced / Algebraic Logic (5 of 6 Benchmarks)**:
   - **`maj5` (`19 -> 10` gates, `1.90x` smaller than `Greedy + FRAIG`)**: Starting from the monotone 29-gate SOP (`0` `XOR`s), `Greedy + FRAIG` cannot invent global parity sharing across 5 inputs and stalls at `19` gates. `Sim` introduces 6 `XOR`s to hit **Knuth's exact 10-gate lower bound $B(\text{MAJ}_5) = 10$** (`sim_maj5.v`).
   - **`popcount5` (`25 -> 12` gates, `12 -> 3` `AND`s, `2.08x` smaller than `Greedy + FRAIG`)**: `Sim` discovers two Boyar–Peralta 1-`AND` Full-Adder majority gadgets + Half Adder (`sim_popcount5.v`: `3 AND, 9 XOR`), hitting both exact minimum gate count ($B(S_5) = 12$) and exact minimum `MC = 3`.
   - **`mod3_6bit` (`64 -> 17` two-input gates, `3.76x` smaller than `Greedy + FRAIG`)**: `MOD_3` has zero mergeable minterm pairs in SOP/ANF; `Sim`'s 2-wire Curtis chart decomposition separates $\{x_0, x_2, x_4\}$ and $\{x_1, x_3, x_5\}$ into mod-3 reducers.
   - **`gf16_sbox_crypto_mc` (`9 -> 5` `AND`s, Crypto-MC MDL `110 -> 66`)**: `Greedy + FRAIG` stalls at `9 AND + 20 XOR = 29` gates, whereas `Sim`'s `GF(2)` ANF-subspace Parallel Tempering + Paar-style shared `XOR` synthesis reaches the **proven minimum Multiplicative Complexity of `5 AND` gates** (`5 AND + 16 XOR = 21` gates in `sim_gf16_sbox_crypto_mc.v`, and `5 AND + 15 XOR = 20` gates in `sim_dag_mcsp_gf16_sbox.v`). Under Area-MDL (`gf16_sbox_area`), `Sim` compresses `Greedy + FRAIG` from `26 -> 20` two-input gates at depth `5`.
2. **Exact Boundary on Pre-Sliced Ripple-Carry Datapaths (`bitnet_mac_slice`)**:
   - Because `orig_bitnet_mac_slice.v` (`w(s,nz) * x[3:0] + acc[3:0]`) is already structured as a bit-sliced ripple-carry datapath whose per-bit stages fit inside `k = 3` cuts, adding `FRAIG` improves `Greedy` from `37` down to **`29` total cells (`32` 2-in-eq, `1 NOT`, depth `10`)**, matching `Sim` at **`29` total cells** (`33` 2-in-eq, `0 NOT`, depth `9`, discovering prefix OR-invert negation `x_k ^ (s & (x_0 | ... | x_{k-1}))`).

---

## 3. Domain C — Computational Complexity (`MCSP`: `NC^1` Formula Size vs. `P/poly` Circuit Size)

Using the **exact same `Sim` engine** toggled solely between **Single-Part Tree MDL** (`fanout = 1`, $D = \emptyset$) and **Two-Part DAG MDL** (shared wire dictionary $D$), verified structurally (`max_internal_fanout == 1`) and functionally in `verilog_out/sim_formula_*.v` and `verilog_out/sim_dag_*.v`:

| Benchmark | Basis | Khrapchenko Lower Bound $K(f)$ | Naive Tree Leaves (Bin Gates) | `Sim` Single-Part Formula (`fanout = 1`) | `Sim` Two-Part DAG (`shared D`) | Formula $\to$ DAG Separation |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| **`mcsp_parity6_demorgan`** | De Morgan `{AND,OR,NOT}` | **36.0 leaves** ($n^2 = 6^2$) | 192 leaves (191 bin) | **40 leaves** (**39** bin, 49 ops) | **15 bin gates** (20 total, `\|D\|=4`) | **2.60x** binary gates (breaks $n^2=36$!) |
| **`mcsp_maj5`** | `{AND,OR,XOR,NOT}` | 4.0 (monotone/DM $\ge 9$) | 30 leaves (29 bin) | **18 leaves** (**17** bin, 18 ops) | **10 bin gates** (10 total, `\|D\|=3`) | **1.70x** binary gates |
| **`mcsp_gf16_sbox`** | Crypto `{AND(10),XOR(1),NOT(1)}` | — (4-output) | 49 leaves (45 ops, 22 `AND`) | **32 leaves** (31 ops, **14 `AND`**, MC=157) | **20 gates** (**5 `AND`**, 15 `XOR`, MC=65, `\|D\|=8`) | **2.80x** fewer `AND`s (`2.42x` MC-MDL) |

- **Empirical Verification of Khrapchenko (1971) & Yablonski (1954)**: On `PARITY_6` over `{AND2, OR2, NOT}`, Single-Part Formula `Sim` (`fanout = 1`) compresses 192 DNF leaves to **exactly 40 leaves / 39 binary gates**—matching Yablonski's exact theoretical minimum $2^k(2^k + 3m) = 4(4 + 6) = 40$ while strictly respecting Khrapchenko's $n^2 = 36$ lower bound. Enabling Rissanen's Two-Part dictionary $D$ (`sim_dag_mcsp_parity6_demorgan.v`) invents 4 shared parity subcircuits and drops binary `{AND, OR}` gate count to **15** ($< 36$).

---

## 4. Reproducibility & Verification Commands

```bash
# 1. Build & run standalone Rust release synthesis engine (~15.6s, zero external crates)
cd /home/crod569/antigravity/simplification/experiments/verilog_bio_mcsp
CARGO_HOME=/home/crod569/antigravity/simplification/.toolchain/cargo \
PATH=/home/crod569/antigravity/simplification/.toolchain/rust/bin:/usr/bin:/bin \
cargo run --release

# 2. Run independent Python LEC, Verilog (.v), GRN Attractor & Khrapchenko verifier (<0.2s)
python3 verify_circuits.py
```
