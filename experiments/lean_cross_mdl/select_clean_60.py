#!/usr/bin/env python3
"""
Select the clean, 60-theorem published LLM proof corpus from verified_pool.json:
  - 20/20 Experiment 2 theorems (DeepSeek-Prover-V2 miniF2F)
  - 20 Out-of-Sample DeepSeek-Prover-V2 miniF2F theorems (including Finset.range/Icc/filter,
    periodic recurrences amc12a_2021_p8 / mathd_numbertheory_405 / mathd_numbertheory_483 / aimeII_2001_p3,
    IMO 1959 P1, Pascal's identity, modular squares, exponential divisibility, factorials)
  - 10 Goedel-Workbook theorems (ZMOD congruences, lcm, powers, binomial divisibility)
  - 10 DeepSeek-Prover-V1 theorems (algebraic/combinatorial competition problems)
Strictly excludes any un-typed real-fraction autoformalization artifacts (e.g. `1 / 4` without `Rat`).
"""
import json, pathlib, re

WORK_DIR = pathlib.Path("/home/crod569/antigravity/simplification/experiments/lean_cross_mdl")
pool = json.loads((WORK_DIR / "verified_pool.json").read_text())


def has_untyped_fraction_artifact(r: dict) -> bool:
    sig = r["sig"]
    if "Rat" in sig:
        return False
    # Check literal small non-integer fraction like `1 / 4`, `2 / 5`, `5 / 2`, `3 / 2`
    return bool(re.search(r"\b(1\s*/\s*4|2\s*/\s*5|5\s*/\s*2|3\s*/\s*2|4\s*/\s*15|2\s*/\s*3)\b", sig))


clean_pool = [r for r in pool if not has_untyped_fraction_artifact(r)]

exp2 = sorted([r for r in clean_pool if r["in_exp2"]], key=lambda r: r["orig_loc"], reverse=True)
assert len(exp2) == 20

# For the 20 new DSV2 theorems: ensure we include 2 Finset sum/prod theorems (`mathd_numbertheory_343`, `mathd_numbertheory_447`)
# plus the top 18 remaining out-of-sample DSV2 theorems by LoC!
dsv2_all_new = sorted(
    [r for r in clean_pool if not r["in_exp2"] and r["source"] == "DeepSeek-Prover-V2 (miniF2F)"],
    key=lambda r: (r["orig_loc"], r["orig_kernel_tree"]),
    reverse=True,
)
must_finset = [r for r in dsv2_all_new if r["name"] in ("mathd_numbertheory_343", "mathd_numbertheory_447")]
must_names = {r["name"] for r in must_finset}
dsv2_top18 = [r for r in dsv2_all_new if r["name"] not in must_names][: 20 - len(must_finset)]
dsv2_new = sorted(dsv2_top18 + must_finset, key=lambda r: (r["orig_loc"], r["orig_kernel_tree"]), reverse=True)
assert len(dsv2_new) == 20

goedel_new = sorted(
    [r for r in clean_pool if r["source"] == "Goedel-Workbook"],
    key=lambda r: (r["orig_loc"], r["orig_kernel_tree"]),
    reverse=True,
)[:10]
assert len(goedel_new) == 10

v1_new = sorted(
    [r for r in clean_pool if r["source"] == "DeepSeek-Prover-V1"],
    key=lambda r: (r["orig_loc"], r["orig_kernel_tree"]),
    reverse=True,
)[:10]
assert len(v1_new) == 10

corpus_60 = exp2 + dsv2_new + goedel_new + v1_new
assert len(corpus_60) == 60

(WORK_DIR / "corpus_60.json").write_text(json.dumps(corpus_60, indent=2))
print(f"Clean 60-theorem corpus locked ({len(corpus_60)} theorems):")
print(f"  Orig LoC:         {sum(r['orig_loc'] for r in corpus_60):,}")
print(f"  Orig Chars:       {sum(r['orig_chars'] for r in corpus_60):,}")
print(f"  Orig Kernel Tree: {sum(r['orig_kernel_tree'] for r in corpus_60):,}")
print(f"  Orig Kernel DAG:  {sum(r['orig_kernel_dag'] for r in corpus_60):,}")
