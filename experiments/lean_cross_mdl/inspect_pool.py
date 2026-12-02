#!/usr/bin/env python3
import json, pathlib

WORK_DIR = pathlib.Path("/home/crod569/antigravity/simplification/experiments/lean_cross_mdl")
pool = json.loads((WORK_DIR / "verified_pool.json").read_text())
pool.sort(key=lambda r: (r["orig_loc"], r["orig_kernel_tree"]), reverse=True)

print(f"Total verified pool: {len(pool)}")
for i, r in enumerate(pool[:65]):
    exp2_mark = "[EXP2]" if r["in_exp2"] else "      "
    print(f"{i+1:2d}. {exp2_mark} [{r['source']:28s}] {r['name']:36s} | LoC={r['orig_loc']:4d} | Tree={r['orig_kernel_tree']:8d} | DAG={r['orig_kernel_dag']:5d}")

print("\nBy source in full pool:")
from collections import Counter
print(Counter(r["source"] for r in pool))
print("By source in top 60 (keeping all 20 Exp2 + top 40 new):")
exp2 = [r for r in pool if r["in_exp2"]]
non_exp2 = [r for r in pool if not r["in_exp2"]]
# Ensure balanced representation or pure LoC rank? Let's check both!
print("Non-Exp2 by source:", Counter(r["source"] for r in non_exp2))
for src in ["DeepSeek-Prover-V2 (miniF2F)", "Goedel-Workbook", "DeepSeek-Prover-V1"]:
    sub = [r for r in non_exp2 if r["source"] == src]
    print(f"\nTop 15 non-Exp2 from {src}:")
    for r in sub[:15]:
        print(f"  {r['name']:38s} | LoC={r['orig_loc']:4d} | Tree={r['orig_kernel_tree']:8d} | DAG={r['orig_kernel_dag']:5d}")
