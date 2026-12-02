# Two-Part MDL Structural X-Ray & Live C++ Kernel Pilot on `lsernau/grh-lean`

## Scope & Methodological Transparency

This study executes a two-part empirical evaluation on the `lsernau/grh-lean` repository (`/tmp/grh-lean`), which contains two complete Lean 4 formalizations of Levent Alpöge's proof of the Generalized Riemann Hypothesis:
- **Readable Edition (`grh/`)**: ~300k active lines of code (`4.49 GB` published `lean4export`).
- **Compact Edition (`grh-compact/`)**: ~76k active lines of code (`5.17 GB` published `lean4export`).

To maintain strict scientific clarity (Referee-#2 standard), we explicitly separate:
1. **Part 1 (Full-Corpus Static AST, Lexer, Import-DAG, and Call-Graph X-Ray)**: Exact static analysis across all **1,597** `src/` `.lean` files (**1,601** `.lean` files repo-wide including `Challenge.lean` and `scripts/PrintAxioms.lean`) in `grh/` and `grh-compact/`, which target Lean `v4.28.0` + Mathlib.
2. **Part 2 (Live Execution in Native Rust `sim_rs` & Standalone Lean 4.36.0 C++ Kernel)**:
   - **Part 2a**: Live symbolic cancellation and Two-Part MDL concept extraction using the native Rust engine (`sim_rs.Sim` / `libsim_ffi.so`) on the unsimplified covolume/height/prime-sum expressions of `star_inequality` and `OneSidedBound`.
   - **Part 2b**: Live standalone compilation in `/home/crod569/antigravity/simplification/.toolchain/lean4/bin/lean` (`Lean 4.36.0`, `Init` + `Lean` only, **`0` `sorryAx` verified across all explicit and compiler-generated auxiliary constants**) in [verify_grh_pilot.lean](file:///home/crod569/antigravity/simplification/experiments/grh_mdl_xray/verify_grh_pilot.lean), measuring exact C++ kernel `Lean.Expr` Tree nodes, per-declaration DAG nodes, hidden `._proof_*` auxiliary constants, and full-namespace `lean4export`-faithful Shared DAG nodes.

All scripts and artifacts reside in `/home/crod569/antigravity/simplification/experiments/grh_mdl_xray/`:
- [run_grh_xray.py](file:///home/crod569/antigravity/simplification/experiments/grh_mdl_xray/run_grh_xray.py)
- [verify_grh_pilot.lean](file:///home/crod569/antigravity/simplification/experiments/grh_mdl_xray/verify_grh_pilot.lean)
- [results.json](file:///home/crod569/antigravity/simplification/experiments/grh_mdl_xray/results.json)

---

## Part 1.1 — Exact Full-Corpus Census (`grh/` vs. `grh-compact/`)

Nested block comments (`/- ... -/`, `/-- ... -/`, `/-! ... -/`), line comments (`--`), string literals, and blank lines were lexed across all **1,597** `src/` `.lean` files (**803** in `grh/src/`, **794** in `grh-compact/src/`):

| Metric (`src/` Corpus) | Readable (`grh/`) | Compact (`grh-compact/`) | Ratio (`grh / compact`) |
|---|---:|---:|---:|
| `.lean` files in `src/` (repo-wide) | `803` (`805`) | `794` (`796`) | `1.01x` |
| Total lines | `477,124` | `112,827` | `4.23x` |
| **Active code lines (LoC)** | **`299,902`** | **`76,149`** | **`3.94x`** |
| Doc-comment lines (`/-!`, `/--`) | `105,188` | `18,613` | `5.65x` |
| Regular comment lines (`--`, `/-`) | `27,437` | `268` | `102.38x` |
| Blank lines | `44,597` | `17,797` | `2.51x` |
| **Total declarations** (`0` `sorry`) | **`23,839`** | **`10,958`** | **`2.18x`** |
| Named reusable declarations $\|D\|$ | `23,235` | `10,393` | `2.24x` |
| `Lib/` files / active LoC / decls | `495` / `177,492` / `14,649` | `573` / `51,280` / `8,336` | `3.46x` LoC |
| `New/` files / active LoC / decls | `306` / `122,391` / `9,181` | `219` / `24,850` / `2,613` | `4.93x` LoC |
| `Root` (`Main`, `Statements`) LoC / decls | `19` / `9` | `19` / `9` | `1.00x` |
| Active LoC / decl (mean / median / p95 / max) | `11.88` / `7.0` / `42.0` / `131` | `6.18` / `3.0` / `25.0` / `155` | `1.92x` mean |
| Published `lean4export` kernel size | `4.49 GB` | `5.17 GB` | **`0.87x` (`+680 MB` bloat)** |
| Kernel export per active LoC | `14.97 KB / LoC` | `67.89 KB / LoC` | **`4.54x` denser bloat** |

### Declaration Breakdown by Kind (`src/`)

| Kind | `grh/` | `grh-compact/` | Net Change (`grh` $\to$ `compact`) |
|---|---:|---:|---:|
| `lemma` | `16,684` | `7,086` | `-9,598` (`-57.5%`) |
| `theorem` | `1,543` | `14` | `-1,529` (`-99.1%`) |
| `def` | `3,329` | `2,128` | `-1,201` (`-36.1%`) |
| `abbrev` | `1,045` | `778` | `-267` (`-25.6%`) |
| `instance` | `749` | `701` | `-48` (`-6.4%`) |
| `structure` | `395` | `162` | `-233` (`-59.0%`) |
| `class` | `85` | `86` | `+1` (`+1.2%`) |
| `inductive` | `9` | `3` | `-6` (`-66.7%`) |

---

## Part 1.2 — Empirical Proof of the Source-Golf vs. Kernel-Bloat Paradox

Shrinking active source code **`3.94x`** (`299,902` $\to$ `76,149` LoC) **increased** the serialized C++ kernel proof (`lean4export`) by **`+680 MB` (`+15.14%`, `4.49 GB` $\to$ `5.17 GB`)**, raising exported kernel bytes per active line of source code **`4.54x`** (`14.97 KB/LoC` $\to$ `67.89 KB/LoC`). Both `lakefile.toml` configurations require `maxHeartbeats = 4000000` ($20\times$ default) and `--tstack=400000` (400 MB thread stack), with `set_option synthInstance.maxHeartbeats 200000` overrides in `5` (`grh`) vs. `6` (`grh-compact`) occurrences and `135` vs. `145` `seal` commands.

From a Rissanen Two-Part MDL perspective ($L_{\text{total}} = L(D) + \sum_i L(\pi_i \mid D)$), four quantitative mechanisms explain the kernel explosion in `grh-compact`:

1. **Massive Dictionary Erosion (`-12,842` Named Helper Declarations = `-55.27%` of $\|D\|$; `-72.2%` in `New/`)**:
   - In Lean's C++ kernel (`lean4export`), every named `lemma`/`theorem` in `Lean.Environment` acts as a **1-node `.const` DAG compression checkpoint**: if a lemma of kernel size $S$ is invoked $k$ times, the kernel stores $S$ once plus $k$ constant pointers ($S + k$).
   - `grh-compact` deleted **12,842** named declarations (`23,235` $\to$ `10,393`; in `New/`, `9,068` $\to$ `2,518`), collapsing cross-declaration reuse events beyond first definition from **`271,754`** (`grh`) down to **`90,262`** (`grh-compact`). The eliminated lemmas were not dead code—their proof obligations were **re-proved inline** by heavy search tactics at every downstream use site.
2. **Collapse of Intra-Proof Local Sharing (`have` / `calc` Elimination)**:
   - Explicit intermediate steps dropped sharply in `grh-compact`:
     - `have`: `35,388` (`1.484`/decl, `118.0`/1k LoC) $\to$ `4,391` (`0.401`/decl, `57.7`/1k LoC) — a **`8.06x`** absolute drop.
     - `calc`: `2,550` (`8.50`/1k LoC) $\to$ **`4`** (`0.05`/1k LoC) — a **`637.5x`** absolute drop (`99.84%` eliminated).
     - `obtain`/`rcases`: `12,213` $\to$ `1,783`.
3. **6x–17x Surge in Heavy SMT / Combinator Broadcast Tactics**:
   - Replacing modular `have`/`calc` chains with high-branching search tactics causes Lean's elaborator to emit large congruence-closure, case-split, and resolution proof certificates (stored as hidden `Foo._proof_k` auxiliary constants in `Lean.Environment`):

| Tactic / Construct | `grh/` Count (per 1k LoC) | `grh-compact/` Count (per 1k LoC) | Density Multiplier (`compact / grh`) |
|---|---:|---:|---:|
| `simp_all` | `482` (`1.61`) | `2,042` (`26.82`) | **`16.66x`** |
| `aesop` / `tauto` | `464` (`1.55`) | `1,942` (`25.50`) | **`16.45x`** |
| `repeat` / `all_goals` | `91` (`0.30`) | `343` (`4.50`) | **`15.00x`** |
| `<;>` broadcast combinator | `1,148` (`3.83`) | `3,187` (`41.85`) | **`10.93x`** |
| `grind (splits := ...)` | `5` (`0.02`) | `10` (`0.13`) | **`6.50x`** |
| `grind` (total) | `1,779` (`5.93`) | `2,713` (`35.63`) | **`6.01x`** |
| `grw` / `gcongr` | `2,074` (`6.92`) | `1,571` (`20.63`) | **`2.98x`** |
| `bound` / `positivity` | `1,191` (`3.97`) | `758` (`9.95`) | **`2.51x`** |
| `simp` family (all) | `32,675` (`108.95`) | `19,716` (`258.91`) | **`2.38x`** |
| `@[... grind ...]` attr blocks | `101` | `249` | **`2.47x`** (absolute) |

4. **Implicit Autoparam Call-Site Proof Re-Elaboration (`(e : P := by ...)` Signatures)**:
   - Declarations carrying default tactic synthesis parameters `(h : ... := by ...)` MORE THAN DOUBLED from **`86`** in `grh/` to **`185`** in `grh-compact/` (referenced across `3,423` caller declarations). For example, in `grh-compact/src/New/Data/Magnitudes.lean`, `le_of_hasLogBound` carries `(e : l < l' := by clear_aux_decl; clear * - D; (repeat clear ‹_›); grind (splits := 99) [D.scale])`, forcing Lean to re-run `grind (splits := 99)` and embed a fresh `._proof_k` certificate at every implicit call site rather than pointing to named scale lemmas (`x_pow_le_x₁`, `logB_pow_le_x`, etc.).

---

## Part 1.3 — Exact Reachability & Dead-Code Compression from the 5 Main Theorems

Starting from the 5 root theorems in `src/Main.lean` (`riemannHypothesis`, `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`, `LFunction_eq_zero_re`, `LFunction_eq_zero_re_of_isPrimitive`), we built both the **Module Import DAG** and the **Import-Scoped, Chained-Projection-Resolved Declaration Reference Graph**:

| Reachability Level | `grh/` (`23,839` decls) | `grh-compact/` (`10,958` decls) |
|---|---:|---:|
| Module Import DAG: reachable `src/` files | `803 / 803` (`0` unreachable files) | `794 / 794` (`0` unreachable files) |
| **Tier 1 (Direct Syntactic Call/Projection Reachability)** | `22,411` reachable / **`1,428` unreachable** | `9,885` reachable / **`1,073` unreachable** |
| Tier 1 unreachable active LoC | `14,660+` LoC (incl. automation lemmas) | `4,800+` LoC (incl. automation lemmas) |
| **Tier 2 (Conservative Automation-Preserving Reachability)** | `23,439` reachable / **`400` provably dead** | `10,902` reachable / **`56` provably dead** |
| **Tier 2 zero-cost dead-code savings (active LoC)** | **`3,807` active LoC** (`4,316` total lines) | **`127` active LoC** (`140` total lines) |

- **Empirical Confirmation of `grh/README.md`**: `grh/README.md` notes: *"Several hundred of the more than 20,000 declarations are not used by the five theorems: they state results for their own sake, or serve automation."* Our static graph independently separates those exact two populations: **1,028** declarations (`1,428 - 400`) are unreferenced by name because they serve typeclass/tactic automation (`instance`, `@[simp]`, `@[grind]`, `@[ext]`, `@[fun_prop]`, `@[norm_cast]`, etc.), while exactly **400 declarations (`3,807` active LoC)** carry no automation or instance attributes and are never referenced anywhere in the transitive cone of `Main.lean` (including standalone exposition results in `src/New/Appendix/` and unused API lemmas in `Lib/` and `New/`). In `grh-compact/`, most standalone dead lemmas were already stripped, leaving only **56** provably dead declarations (`127` active LoC).

---

## Part 1.4 — `Meta-Simmy` Two-Part MDL Concept Bottleneck Ranking (`grh/src/New`, 306 Files)

Across the **9,181** declarations in `grh/src/New` (`122,391` active LoC across `Spanning` [`39,368` LoC], `Congruences` [`22,283` LoC], `UpperBound` [`21,744` LoC], `Determinant` [`13,759` LoC], `OneLift` [`10,681` LoC], `Derivatives` [`7,669` LoC], `Reduction` [`3,527` LoC], `Appendix` [`3,328` LoC], and `Main.lean` [`32` LoC]), **8,746** declarations lie on the directed proof spine feeding `New.grh` / `New.Main` ($10^{10.56} \approx 3.63 \times 10^{10}$ distinct leaf-to-`Main` dependency paths).

Scoring every spine node by encapsulated upstream `New` proof mass ($M_{\text{in}}(v)$ in active LoC), exact leaf-to-`Main` path-betweenness share ($\text{PathShare}(v)$), cross-pillar interface degree, and Two-Part MDL reuse leverage surfaces the **15 Structural Bottleneck Theorems & Definitions** that form the human-comprehensible skeleton of the proof:

| Rank | Declaration (`grh/src/New`) | Kind | Pillar | Upstream Cone (`New` Decls / Active LoC) | Direct Callers (`New`) | Spine Path Share | Architectural Role in the Proof |
|---:|---|---|---|---:|---:|---:|---|
| 1 | `New.grh` | `theorem` | `Reduction` | `8,743` / `113,390` | root (`Main`) | `100.00%` | Non-vanishing of $L(s,\chi)$ in $\operatorname{Re} s > 1/2$ |
| 2 | `New.eventually_primeRemainder_le_rpow` | `theorem` | `Reduction` | `8,737` / `113,241` | `1` | `99.9998%` | One-sided prime remainder bound $R_{q_0}(y) \le y^{-1/2+\varepsilon}$ |
| 3 | **`New.star_inequality`** | `theorem` | `Reduction` | `8,651` / `111,993` | `1` (`22` x-pillar in) | **`99.987%`** | **Master $(\star)$ inequality** ($m \cdot \text{rem} \le f a \log^5 b$) cancelling `mainAmount` |
| 4 | **`New.Data.integral_forms_long`** | `theorem` | `Determinant` | `6,845` / `88,540` | `1` (`27` x-pillar in) | **`72.24%`** | **Theorem C**: covolume lower bound from global height & Selmer twists |
| 5 | **`New.Data.enough_forms`** | `theorem` | `Reduction` | `4,977` / `60,834` | `1` | `7.61%` | **Theorem B**: translates of $\mathfrak{p}$ fill $(1 - 4/b^2)\dim(\text{target})$ |
| 6 | **`New.Data.heightLe_liftDeterminant_ratio`** | `lemma` | `OneLift` | `4,569` / `57,277` | `1` (`33` x-pillar in) | **`67.52%`** | **OneLift gateway**: each theta lift gains $\dim \cdot k \cdot \mathsf{U}$ over trivial twist |
| 7 | **`New.Data.isSpread_goodPoincare`** | `theorem` | `Spanning` | `3,218` / `40,999` | `1` (`13` x-pillar in) | `2.10%` | **Spanning gateway**: second-moment Bessel/floor energy spread bound |
| 8 | **`New.Data.span_short_integralRamified_eq_top`** | `theorem` | `Reduction` | `3,438` / `38,667` | `1` (`16` x-pillar in) | `8.35%` | **Theorem A(a)**: short integral ramified forms span the source |
| 9 | **`New.Data.indexLe_normalizedPoincare`** | `theorem` | `Reduction` | `3,332` / `37,195` | `1` | `10.66%` | **Theorem A(b)**: $l$-adic lattice index bound for normalized Poincaré map |
| 10 | **`New.exists_isRegularFamily`** | `lemma` | `Congruences` | `2,723` / `34,655` | `1` (`21` x-pillar in) | `0.37%` | **Congruences gateway** (`exists_isFitFamily`): $\ell$-adic Selmer twist existence |
| 11 | **`New.Data.poincare`** (with `besselForm`) | `def` | `Spanning` | `1,503` / `16,889` | `8` (`36` spine desc) | `6.37%` | Core Poincaré series map from source forms to $Y_0$ |
| 12 | **`New.Data.seesaw_identity`** | `theorem` | `UpperBound` | `1,011` / `8,987` | `2` (`14` x-pillar in) | **`10.69%`** | **Seesaw gateway**: duality pairing composite lifts against Hecke/Siegel-Weil |
| 13 | **`New.Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`** | `theorem` | `Derivatives` | `564` / `5,115` | `1` (`15` x-pillar in) | `0.01%` | **Derivatives gateway**: Schur-jet series divisibility & prime-sum sharpness |
| 14 | **`New.Exchange.exchange_identity`** | `theorem` | `Determinant` | `203` / `4,212` | `2` (`82` spine desc) | `0.01%` | **Exchange identity**: local integral orbital matching for partner forms |
| 15 | **`New.Data` & `New.Data.HasLogBound`** | `structure`/`class` | `Reduction` | `111` / `846` | **`365`** / `31` | **`81.44%`** / `74.63%` | **Rissanen Dictionary Core**: admissible scale record ($16,380$ direct LoC saved) & monomial comparison class |

---

## Part 2a — Live Native Rust `sim_rs.Sim` Execution on `star_inequality` & `OneSidedBound`

Executing native Rust `sim_rs.Sim` (`3,000` steps, `8` parallel replicas) on the unsimplified symbolic cancellation expressions from `MainInequality.lean`, `New/Main.lean`, and `OneSidedBound.lean`:

1. **Readable `star_inequality` Covolume Gap** (`grh/src/New/Reduction/MainInequality.lean:87-157`):
   - **Input** (`E = 58.0`, `184` chars):
     `((n * (mainAmount - m * rem + f * a * logB^4) + (dim - n) * (mainAmount + f * a * logB^4) + 2 * dim * (10 * log1p2b2 * f * a * logB^3)) - dim * (mainAmount - 3 * f * a * logB^4)) / dim`
   - **`sim_rs` Output** (`E = 19.0`, **`3.05x` AST energy compression**, `24.1 ms`):
     `f*a*4*logB^3*(logB + log1p2b2*5) - n*m*rem/dim`
   - Autonomously cancels `n * mainAmount + (dim - n) * mainAmount - dim * mainAmount = 0`, cancels `n * f * a * logB^4`, divides out `dim`, and factors out `4 * f * a * logB^3` (`4 * errorUnit`).
2. **Compact `star_inequality` Covolume Gap** (`grh-compact/src/New/Main.lean:121-145`):
   - **Input** (`E = 49.0`, `175` chars):
     `(d * (mainHeight - m * rem + logB * f * a * logB^3) + (4 / b^2 * d) * (b^2 * x^99) + 2 * (5 * d * log1pb2 * f * a * logB^3) - d * (mainHeight - 3 * logB * f * a * logB^3)) / d`
   - **`sim_rs` Output** (`E = 23.0`, **`2.13x` AST energy compression**, `23.8 ms`):
     `-m*rem + 4*x^99 + 2*f*a*logB^3*(2*logB + 5*log1pb2)`
   - Autonomously cancels `d * mainHeight`, `b^2 / b^2`, and `/ d`, isolating `-m * rem` against `4 * x^99 + 2 * budget * (2 * logB + 5 * log1pb2)`.
3. **One-Sided Prime Remainder Window Cancellation** (`grh-compact/src/New/Main.lean:161-165`):
   - **Input** (`E = 25.0`, `124` chars):
     `(m * (a * thick * R_N0_x - (a * thick * R_N0_x1 - a * tops * R_1_x1))) / m / a / thick + (R_N0_x1 - (tops / thick) * R_1_x1)`
   - **`sim_rs` Output** (`E = 1.0`, **`25.0x` AST energy compression**, `0.29 ms`):
     `R_N0_x`
4. **Multi-Stage Coupled Budget Functional (`two_part_mdl=True`)**:
   - On `log(1 + f * a * logB^3) + exp(-m * rem / (1 + f * a * logB^3)) + sqrt(4 + (f * a * logB^3)^2) + 10 * log1pb2 * (f * a * logB^3) / (2 + f * a * logB^3)`, `two_part_mdl=True` reduces MDL energy further than standard simplification (`56.0 -> 49.5` vs `53.0`) by inventing the shared budget dictionary variable `a1 := 1 + f*a*logB^3` (`log(a1) + exp(-m*rem/a1) + ...`).

---

## Part 2b — Live Lean 4.36.0 C++ Kernel Verification (`0` `sorryAx`)

In [verify_grh_pilot.lean](file:///home/crod569/antigravity/simplification/experiments/grh_mdl_xray/verify_grh_pilot.lean), we formalized and verified standalone in Lean 4.36.0 (`0` `sorryAx`):

### A. Reproducing & Curing the `grh-compact` Kernel-Bloat Paradox in Lean 4.36.0's C++ Kernel

Crucial measurement insight: heavy Lean 4 tactics (`grind`, `simp_all`) abstract their synthesized proof certificates into **hidden auxiliary constants** (`Namespace.thm._proof_1`, `._proof_2`, ...) inside `Lean.Environment`. While `thm.value` looks small on the surface (containing only `.const thm._proof_1`), **`lean4export` serializes the entire `Environment` including every `._proof_k` constant**. Our `#eval` inspector (`measureNamespaceSuite`) traverses and unfolds **all** namespace-local auxiliary constants in `Lean.Environment` while verifying `Meta.isDefEq` type-identity across all 10 target theorems (`thm1_scale_logB_logX` through `thm10_primitive_pair_on_line`, covering `HasLogBound` scales, `star_inequality`, `primeRemainder_scaled_le`, `zeros_on_line`, and `zeta_zeros_on_line`):

| Metric (10 Identical Target Theorems, `0` `sorryAx`) | `CompactGolf` (`grh-compact` Style) | `SimmyMDL` (Two-Part MDL + 4 Helper Lemmas) | Ratio / Effect |
|---|---:|---:|---|
| Active source code lines (LoC) | **`83` LoC** (`4,695` chars) | `136` LoC (`6,811` chars) | `CompactGolf` is **`1.64x` shorter** in source |
| Explicit top-level declarations | `11` (`1` autoparam + `10` thms) | `14` (**`4` MDL dictionary lemmas** + `10` thms) | `+3` explicit dictionary lemmas in `SimmyMDL` |
| **Hidden `._proof_k` aux constants in `Environment`** | **`43` hidden constants** (`54` total) | **`7` hidden constants** (`21` total) | **`6.14x` more hidden constants** from golfing |
| **Unfolded C++ Kernel `Expr` Tree nodes** | **`350,676`** | **`85,246`** (incl. all 4 MDL lemmas!) | **`4.11x` kernel tree explosion** from golfing |
| **Sum of per-declaration `Expr` DAG nodes** | **`16,472`** | **`6,266`** (incl. all 4 MDL lemmas!) | **`2.63x` per-decl DAG bloat** from golfing |
| **Full-Namespace `lean4export` Shared `Expr` DAG** | **`10,423`** | **`4,778`** (incl. all 4 MDL lemmas!) | **`2.18x` (`+118.1%`) `lean4export` DAG bloat** |

Per-theorem C++ kernel highlights (`CompactGolf` vs. `SimmyMDL`):
- `thm5_star_inequality`: `55,274` tree / `3,084` DAG (`8` hidden `._proof` constants) $\to$ **`221` tree / `74` DAG (`0` hidden constants)** via `mdl_covolume_step` + `mdl_error_dom` (which themselves cost `22,420 + 13,076` tree / `945 + 754` DAG once and are amortized across `thm4`, `thm5`, `thm6`, `thm7`).
- `thm9_zeta_zeros_on_line`: `19,006` tree / `1,598` DAG (`4` hidden constants) $\to$ **`65` tree / `46` DAG (`0` hidden constants)** via `mdl_nontrivial_zero_eq_one`.
- `thm10_primitive_pair_on_line` (`by_cases ... <;> grind` broadcast): `129,184` tree / `2,349` DAG $\to$ **`561` tree / `137` DAG (`230x` smaller tree)**.

### B. Direct `Init`-Compatible Number-Theory & Tower-Scale Ports (`GRHDiscretePorts`)

We also ported and verified **11** self-contained discrete definitions and theorems directly from `grh/src/New/Reduction/` (`OneSidedBound.lean`, `FieldsAndPlaces.lean`, `Sizes.lean`) in pure Lean 4.36.0 `Init` with **`0` `sorryAx`** (`15,948` shared `Expr` DAG nodes total):
- `dvd_two_mul_succ_and_not_dvd_succ` (`OneSidedBound.lean:185-196`, eliminating Mathlib `ZMod (2*q)` casts in favor of pure `Nat` arithmetic: `3,226` DAG nodes),
- `parameters_mod_eight_and_gt_64` (`FieldsAndPlaces.lean:84-88, 136-140`: proving `18480 ∣ q₀ ∧ q₀ ∣ 2*(d+1) ∧ ¬ q₀ ∣ d+1 → d % 8 = 7 ∧ 64 < d ∧ 2*(d+1) = 8*((d+1)/4)` in `5,568` DAG nodes),
- Constructive `natLog3` (`⌊log₃ s⌋`) + `natLog3_spec` (`3,874` DAG nodes), `l₀` (`42` DAG nodes), `towerDeg` (`59` DAG nodes), `mul_lt_l₀` (`27 * s < l₀ s`, `1,292` DAG nodes), `l₀_le_mul` (`l₀ s ≤ 81 * s`, `864` DAG nodes), `towerDeg_eq` (`652` DAG nodes), `m_pow_le_two_pow_l₀` (`Sizes.lean:66-85`, `680` DAG nodes), and `q₁_mul_d_dvd_q₂` (`FieldsAndPlaces.lean:181-186`: `(q₀ * towerDeg s) * d ∣ (q₀ * d) ^ (s + 6)`, `3,063` DAG nodes).
