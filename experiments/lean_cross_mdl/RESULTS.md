# Cross-Theorem Rissanen Two-Part MDL & Joint Source+Kernel Proof Compression in Lean 4.36.0

## 1. Overview & Verification Summary

- **Toolchain**: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Unified Standalone Artifact**: `verified_minif2f_library.lean` (`74` total declarations: `14` Cross-Theorem MDL Library `def`/`theorem` declarations + `60` compressed competition theorems; verified in a single standalone pass with **`0` `sorryAx`**)
- **Verification Command**:
  ```bash
  PATH=/home/crod569/antigravity/simplification/.toolchain/lean4/bin:/usr/bin:/bin \
    lean /home/crod569/antigravity/simplification/experiments/lean_cross_mdl/verified_minif2f_library.lean
  # Output: VERIFIED_STANDALONE_OK	decls=74	theorems=60	sorryAx=0
  ```
- **Corpus Composition (`60` real published LLM competition proofs, all verified with `0` `sorryAx` both before and after compression)**:
  - `20` `DeepSeek-Prover-V2` (`miniF2F`) theorems from Experiment 2 (100% overlap for direct longitudinal comparison)
  - `20` out-of-sample `DeepSeek-Prover-V2` (`miniF2F`) theorems (including Pisano-period linear recurrences, `Finset.range`/`Icc`/`filter` sums & products, symbolic Euclidean `Nat.gcd`, Pascal's identity, modular quadratic residues, factorials)
  - `10` out-of-sample `Goedel-Workbook` theorems (`[ZMOD m]` congruences, `Nat.lcm`, `Nat.choose`, exponential inequalities)
  - `10` out-of-sample `DeepSeek-Prover-V1` theorems (discrete competition algebra, combinatorics, rational/divisibility problems)

---

## 2. Joint Source + Kernel MDL Objective

In Experiment 2, source-only proof golfing (`LoC`) left `amc12b_2004_p3` (`25` LoC) untouched even though its `11 × 11` nested `rcases ... <;> simp_all` tactic compiled to **`2,611,806` C++ kernel `Lean.Expr` tree nodes** (`90%` of the 20-theorem kernel tree), and out-of-sample scanning uncovered an even more extreme phenomenon in `mathd_numbertheory_405` (`140` LoC), whose 16-step repeated Fibonacci substitution compiled to **`2,091,061,051,708` (`2.091 × 10¹²`) virtual C++ kernel `Expr` tree nodes** across `8,749` DAG nodes.

We upgraded `Sim` to optimize a **Joint Source + Kernel Description Length** functional:
$$E(\pi) = \text{LoC}(\pi) + \alpha \log_2\!\big(\max(1, \text{KernelTree}(\pi))\big) + \beta \cdot \text{KernelDAG}(\pi), \quad \alpha = 0.5,\; \beta = 0.005$$
paired with general structural proposals (monotone bounded witness reflection, `Nat.gcd_mul_lcm` algebraic forwarding, modular residue reflection, downward `Nat.strongRecOn` functional periodicity, and cross-theorem library synthesis).

---

## 3. Aggregate 60-Theorem Metrics (Original vs. Isolated `Sim` vs. Two-Part MDL)

| Stage / Representation | Source LoC | Source Chars | Per-Theorem Kernel Tree Sum | Per-Theorem Kernel DAG Sum | Global Cross-Theorem Shared Kernel DAG | `sorryAx` |
|---|---:|---:|---:|---:|---:|---:|
| **Original 60 Published LLM Proofs** | `4,421` | `149,563` | `2,091,065,133,711` | `86,467` | `77,925` | `0` |
| **Stage 1: Isolated Joint MDL `Sim`** (no cross-thm library) | `897` (`4.93x`) | `39,540` (`3.78x`) | `2,091,062,073,905` | `35,342` (`2.45x`) | `32,239` (`2.42x`) | `0` |
| **Stage 2a: Proofs Given Library** ($\sum_i L(\pi_i \mid \mathcal{L})$) | `273` (`16.19x`) | `15,169` (`9.86x`) | `121,730` (`1.72×10⁷x`) | `9,304` (`9.29x`) | `6,393` (`12.19x`) | `0` |
| **Stage 2a: Invented MDL Library** ($L(\mathcal{L})$, 4 modules / 14 decls) | `128` | `6,097` | `54,539` | `3,860` | `3,311` | `0` |
| **Stage 2a: Net Two-Part MDL Total** ($L(\mathcal{L}) + \sum_i L(\pi_i \mid \mathcal{L})$) | **`401` (`11.02x`)** | **`21,266` (`7.03x`)** | **`176,269` (`1.19×10⁷x`)** | **`13,164` (`6.57x`)** | **`9,400` (`8.29x`)** | **`0`** |
| **Stage 2b: + Kernel `Expr` Subterm Hoisting** (8 closed kernel defs + 60 thms via `addDecl`) | — | — | `73,630` (thms) / `128,169` (total) | `8,966` (thms+hoist) / `12,826` (total) | — | `0` |

### Methodological Transparency & Red-Team Audit Note
To avoid any conflation between built-in SMT tactics, human-authored reflection schemas, and fully automated kernel mining:
1. **Stage 1 Candidate Portfolio (`compress_isolated_60.py`)**: Uses deterministic candidate evaluation rather than MCMC; `38 / 60` (`63.3%`) published LLM proofs collapse to 1-line built-in Lean 4.36 tactics (`32` `grind`, `6` `rfl`), while `16 / 60` use pattern-dispatched structural tactic templates (bounded range `decide`, `Nat.gcd_mul_lcm` forwarding, `Nat.strongRecOn`).
2. **Stage 2a Polymorphic Reflection Schemas (`MDL_LIBRARY_MODULES`)**: The 4 cross-theorem library modules (`128` LoC, `14` declarations) are **human-authored polymorphic reflection schemas** instantiated across 21 theorems (`>= 2` theorems each) to test Rissanen's Two-Part MDL inequality $L(\mathcal{L}) + \sum_i L(\pi_i \mid \mathcal{L}) < \sum_i L(\pi_i^{\text{iso}})$ in Lean 4.36's C++ kernel.
3. **Stage 2b C++ Kernel `Expr` Hoisting (`mdl_kern_hoist_1..8`)**: **100% automated** closed-subterm DAG mining over compiled `TheoremVal.value` terms (`Lean.addDecl` verified, zero templates).
4. **In-Memory DAG vs. Unfolded Syntactic Tree**: Lean 4 stores `Expr` in RAM as a reference-counted pointer DAG (`86,467 -> 13,164` per-decl DAG = **`6.57x`**; `77,925 -> 9,400` global shared DAG = **`8.29x`**). The `2.091 × 10¹²` figure on `mathd_numbertheory_405` measures the *unfolded syntactic tree path count* through its `8,749`-node Fibonacci DAG diamond (`8,749 -> 798` actual in-memory DAG nodes = **`11.0x`**).

### Ablation: Joint Source+Kernel MDL vs. Pure Source-LoC (`α=0, β=0`)
Even within Stage 1 (holding the candidate pool identical), Pure Source-LoC tie-breaking (`rfl` vs. `grind` vs. `decide` on closed arithmetic goals) yielded `22,917` extra C++ kernel tree nodes compared to Joint Source+Kernel MDL (`2,091,062,096,822` vs. `2,091,062,073,905`), because `rfl` on compound arithmetic expressions embeds unreduced numeral syntax trees inside `Eq.refl`, whereas `grind` emits `Lean.ofReduceBool` (`1` kernel node) and logarithmic Boolean reflection avoids `Fin.decForall`'s $O(B_1 B_2)$ nested typeclass dictionaries.

---

## 4. Resolution of Experiment 2 Outliers & Kernel Explosions

On the exact **20-theorem subset from Experiment 2** (`experiments/lean_llm/results.json`):
- **Source LoC**: `3,127` (Original) $\to$ `257` (Exp 2, `12.17x`) $\to$ **`91`** (New Stage 1, `34.36x`) $\to$ **`89`** (New Stage 2 `Proofs | Library`, **`35.13x`**)
- **C++ Kernel `Expr` Tree**: `2,922,540` (Original) $\to$ `2,661,256` (Exp 2, `1.10x`) $\to$ **`34,576`** (New Stage 1, `84.53x`) $\to$ **`26,007`** (New Stage 2 `Proofs | Library`, **`112.38x`**)

| Outlier / Bottleneck Theorem | Original (LoC / Tree / DAG) | Exp 2 (LoC / Tree) | New Stage 1 Isolated (LoC / Tree / DAG) | New Stage 2 `Proof \| Lib` (LoC / Tree / DAG) | Structural Mechanism |
|---|---|---|---|---|---|
| **`amc12b_2004_p3`** (`2^x * 3^y = 1296 → x+y = 8`) | `25` / **`2,611,806`** / `13,912` | `25` / `2,611,806` (`1.0x`) | `6` / **`4,081`** / `296` (`640.0x` tree) | **`5` / `3,300` / `358`** (**`791.5x`** tree) | Monotone `pow_le_pow_right` bounds + `mdl_bcheck_zero` `[0, 2^k)` reflection |
| **`mathd_numbertheory_100`** (`gcd n 40 = 10, lcm n 40 = 280 → n = 70`) | `34` / `1,994` / `335` | `33` / `1,994` (`1.03x`) | **`4` / `170` / `79`** (**`8.5x`** LoC, **`11.7x`** tree) | **`4` / `170` / `79`** | `Nat.gcd_mul_lcm` algebraic witness forwarding + `grind` |
| **`induction_divisibility_3divnto3m2n`** (`3 ∣ n^3 + 2*n`) | `26` / `19,947` / `554` | `26` / `19,355` (`1.0x`) | `4` / `9,487` / `419` (`6.5x` LoC) | **`3` / `1,699` / `193`** (**`8.7x`** LoC, **`11.7x`** tree) | Horner polynomial modular reflection (`mdl_poly_nat_mod_pred [0,2,0,1]`) |
| **`aime_1984_p7`** (McCarthy-91 functional recurrence) | `1,914` / `168,661` / `18,994` | `115` / `17,775` (`16.6x` LoC) | **`19` / `10,644` / `948`** (**`100.7x`** LoC, **`15.8x`** tree) | **`19` / `10,644` / `948`** | Direct period-2 `Nat.strongRecOn` from `999 - m` (`998 - m % 2`) |
| **`mathd_numbertheory_405`** *(Out-of-sample)* (`t n = t(n-2)+t(n-1)` mod 7) | `140` / **`2,091,061,051,708`** / `8,749` | — | `140` / `2.091×10¹²` / `8,749` | **`9` / `11,579` / `798`** (**`1.81×10⁸x`** tree!) | Top-level equation-compiled `mdl_iter4_periodic` (period 16) |
| **`amc12a_2021_p8`** *(Out-of-sample)* (`d n = d(n-1)+d(n-3)` parity) | `278` / `141,640` / `5,090` | — | `278` / `141,640` / `5,090` | **`6` / `13,038` / `671`** (**`46.3x`** LoC, **`10.9x`** tree) | `mdl_iter4_periodic` order-3 mod-2 Pisano period 7 |
| **`aimeII_2001_p3`** *(Out-of-sample)* (order-4 `Int` recurrence) | `71` / **`662,891`** / `10,115` | — | `71` / `662,891` / `10,115` | **`8` / `2,121` / `342`** (**`312.5x`** tree, **`29.6x`** DAG) | `mdl_iter4_periodic` order-4 over `Int` (period 10) |
| **`mathd_numbertheory_483`** *(Out-of-sample)* (Fibonacci mod 4) | `136` / `26,592` / `1,743` | — | `136` / `26,592` / `1,743` | **`6` / `8,032` / `507`** (**`22.7x`** LoC) | `mdl_iter4_periodic` shifted Fibonacci mod 4 (period 6) |

> **Why Stage 2 Unlocks Order-$r$ Recurrence Compression over Stage 1**: Inside a single theorem's `by` tactic block (Stage 1), local `let` bindings lack Lean's top-level equation-compiler smart unfolding, causing naive tuple `Nat.rec` to duplicate recursive calls ($4^p$ WHNF blowup) or prevent `rfl` reduction. Extracting polymorphic `def mdl_iter4` + `theorem mdl_iter4_periodic` into the Cross-Theorem Library (Stage 2) enables $O(p)$ kernel WHNF reduction (`rfl`) across all 4 recurrence theorems simultaneously.

---

## 5. Invented Cross-Theorem MDL Library Ledger ($\ge 2$ Theorems per Module)

Every module in `verified_minif2f_library.lean` is instantiated by $\ge 2$ distinct theorems in the 60-theorem corpus and strictly reduces Two-Part Kernel MDL ($L_{\text{kern}}(\mathcal{M}) + \sum_{i \in S} L_{\text{kern}}(\pi_i \mid \mathcal{M}) < \sum_{i \in S} L_{\text{kern}}(\pi_i^{\text{iso}})$):

| Library Module | Declarations | Support ($\ge 2$) | Lib Cost (LoC / Tree / DAG) | Subset Isolated (LoC / Tree / DAG) | Subset Given Lib (LoC / Tree / DAG) | Net Two-Part Kernel Tree Ratio |
|---|---|---:|---|---|---|---:|
| **`mdl_lemma_1_bcheck`** | `mdl_bcheck`, `mdl_bcheck_spec`, `mdl_bcheck_zero` | **8 theorems** | `18` / `589` / `213` | `38` / `83,981` / `3,940` | `30` / `22,513` / `2,208` | **`3.64x`** (`83,981 → 23,102`) |
| **`mdl_lemma_2_iter4_periodic`** | `mdl_iter4`, `mdl_iter4_shift`, `mdl_iter4_periodic` | **4 theorems** | `60` / `30,954` / `1,919` | `625` / `2.091×10¹²` / `25,697` | `29` / `34,770` / `2,318` | **`3.18×10⁷x`** (`2.091×10¹² → 65,724`, LoC **`7.02x`**: `625 → 89`) |
| **`mdl_lemma_3_poly_mod`** | `mdl_poly_nat*`, `mdl_poly_int*` (7 decls) | **7 theorems** | `41` / `17,807` / `1,344` | `32` / `79,900` / `3,644` | `25` / `19,213` / `1,850` | **`2.16x`** (`79,900 → 37,020`) |
| **`mdl_lemma_4_bernoulli`** | `mdl_pow_ge_linear` | **2 theorems** | `9` / `5,189` / `384` | `29` / `49,455` / `1,305` | `9` / `6,809` / `378` | **`4.12x`** (`49,455 → 11,998`, LoC **`1.61x`**: `29 → 18`) |

---

## 6. Kernel-Level Cross-Theorem `Lean.Expr` Subterm Hoisting (Stage 2b)

Beyond source-level parametric lemmas, our `CommandElabM` kernel pass inspected all 60 compiled `TheoremVal.value` expressions simultaneously, ranked closed level-param-free `Lean.Expr` subterms (`dagSize >= 8`, appearing in $k \ge 2$ distinct theorems) by exact Two-Part DAG savings $(k - 1)\cdot\text{dagSize} - k$, registered the top **8** shared subterms (`mdl_kern_hoist_1` .. `mdl_kern_hoist_8`, costing `182` total DAG nodes) via `Lean.addDecl`, and re-verified all **60/60** rewritten theorem proof terms through Lean 4.36.0's C++ kernel:
- Notable discovery: `mdl_kern_hoist_7` (`dagSize = 117`, shared across `numbertheory_sqmod4in01d` and `lean_workbook_10429`) automatically hoisted the exact 117-node compiled proof subterm establishing $x^2 \bmod 4 \in \{0, 1\}$, alongside shared typeclass/operator applications (`OfNat`, `HAdd.hAdd`, `HMod.hMod`, `LT.lt` across 11–26 theorems).
- **Additional Kernel Compression on Top of Stage 2a**:
  - Per-theorem Kernel Tree sum: `121,730` $\to$ **`73,630`** (`1.65x` further reduction)
  - Per-theorem Kernel DAG sum (including the `182`-node hoisted dictionary): `9,304` $\to$ `8,784 + 182 =` **`8,966`** (`338` net DAG nodes saved)
