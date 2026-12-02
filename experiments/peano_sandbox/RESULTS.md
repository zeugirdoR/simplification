# `peano_sandbox` — First Bounded Peek Into *Principia Ex Ignorantia* (36 Parallel Peano Universes in Pure `prelude` Vacuum)

## 1. Strict Containment & Zero-Axiom Verification
- **Absolute `prelude` Vacuum**: Line 1 of [multiverse_vacuum.lean](file:///home/crod569/antigravity/simplification/experiments/peano_sandbox/checkpoints/multiverse_vacuum.lean) is `prelude`—zero `Init` imports, zero `Nat`, zero `Bool`, zero tactics, and zero axioms (`#print axioms u0_thm38` $\implies$ `'u0_thm38' does not depend on any axioms`).
- **Machine-Verified Scale**: **`1,485` pure C++ kernel declarations** across **36 isolated Mathematical Parallel Universes** type-checked by Lean 4.36.0 in **`2.012 s`** (`0` errors, `0` warnings, `0` `sorry`).
- **Separation of Concerns**: [main.rs](file:///home/crod569/antigravity/simplification/experiments/peano_sandbox/src/main.rs) and [kernel.rs](file:///home/crod569/antigravity/simplification/experiments/peano_sandbox/src/kernel.rs) contain **zero** hardcoded arithmetic operators; [spectrometer.py](file:///home/crod569/antigravity/simplification/experiments/peano_sandbox/spectrometer.py) is a strictly read-only post-run observer (`0` feedback edges into Rust).

---

## 2. Three Empirical Surprises From Our First Peek

### Surprise 1: Native Machine Arithmetic Prefers `succ_add(x, y) = x + y + 1` Over Textbook `x + y` (and Synthesizes Bit-Shift `x * 2^y` at `dag = 7`!)
Across two controlled phenomenon regimes:
1. **When zero-padded congruence identities (`f(0 + x) = f(x)`) are left unpruned (`29` phenomena)**: **`36 / 36 (100.0%)`** universes converge on textbook **`add(x, y) = x + y`**.
2. **When trivial atomic subterm wrappers are pruned by Observational Subterm-Irreducibility (`39` genuine multi-step phenomena)**: **`15 / 36 (41.7%)`** universes—including **`11 / 12`** Bourbaki universes—**abandon textbook `x + y` in favor of `c2(x, y) = x + y + 1` (`succ_add`)**!
   - **Why?** Once `0 + x = x` wrappers are removed, positive Peano terms bristle with `PNat.succ(...)`. Naming `c2(x, y) := p_rec y (λ _ acc => succ acc) (succ x)` **absorbs both the recursion AND the `PNat.succ` constructor into a single binary kernel node**—recovering the affine semigroup $(\mathbb{N}, (x,y)\mapsto x+y+1) \cong (\mathbb{N}_{\ge 1}, +)$ of **Peano's original 1889 `1`-based *Arithmetices Principia***!
   - Even before full multiplication (`dag = 8`), blind grammar enumeration synthesizes **binary bit-shift `c10(x, y) = y * 2^x` at `dag = 7`** by feeding the inner `acc + acc` recursor into itself!

### Surprise 2: Canonical Self-Dual `TOI` Droplet ($\nu = 0.50$) + Herb Robbins's Stochastic Approximation (`1951`) Beats Both Gibbs ($\nu = 0$) and Cliff ($\nu = 0.90$)

| Escort Curvature $\nu$ | Regime | Droplet Viable Core | Swap Rate (Pre-Robbins $\to$ Post-Robbins, Target `30%`) | Mean Final Energy $E$ (bits) |
|---|---|---|---|---|
| **$\nu = 0.00$** | Exponential `Gibbs` Gas | `100.0%` (unbounded tail) | `34.7%` $\to$ **`23.9%`** (widened ratios) | `3,971.38` |
| **$\nu = 0.50$** | **Canonical Self-Dual `TOI` Droplet** | **`5.6%`** (`94.4%` bloat amputated!) | `3.3%` $\to$ **`14.0%`** (**`4.2x` boost across phase barrier!**) | **`3,866.90` (`-104.5` bits vs. Gibbs!)** |
| **$\nu = 0.90$** | Hard Microcanonical Cliff | `5.1%` | `8.1%` $\to$ **`11.7%`** | `3,960.37` |

- **Robbins–Monro (1951)** $\theta_r^{(n+1)} = \theta_r^{(n)} + \frac{1.1}{n+2}(a_r^{(n)} - 0.30)$ acted bidirectionally: spreading over-coupled Gibbs replicas (`34.7% -> 23.9%`) while pulling choked `TOI` Droplet replicas together across the nucleation bottleneck (`3.3% -> 14.0%`).

### Surprise 3: Civilization Phase Diagram Across $\lambda_{\text{data}}$ & Automatic Stopping Signals

| Epistemic Coupling $\lambda_{\text{data}}$ | Civilization Archetype | Avg Invented Concepts | Avg Verified Lemmas | Frontier Compressed | Marginal Yield $\rho_k$ |
|---|---|---|---|---|---|
| `0.45` | **Ockham / Nominalist** | `0.17` | `1.75` | `26.8 / 39` (`68.7%`) | `2.48` (fires `SIGNAL_A` when frontier is small) |
| `1.00` | **Pure Rissanen File-Length** | `0.17` | `2.75` | `29.9 / 39` (`76.7%`) | `3.74` |
| `2.20` | **Bourbaki / Structuralist** | **`0.92`** (`c2 = x+y+1`) | **`4.25`** | **`33.7 / 39` (`86.4%`; up to `36/39 = 92.3%` at $\nu=0.50$)** | **`4.12` bits saved / bit invested** |
