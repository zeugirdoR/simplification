#!/usr/bin/env python3
import json, pathlib
WORK_DIR = pathlib.Path("/home/crod569/antigravity/simplification/experiments/lean_cross_mdl")
iso = json.loads((WORK_DIR / "isolated_60_results.json").read_text())
print("Theorems in Stage 1 with iso_loc >= 4 or iso_kernel_tree >= 400:")
for r in sorted(iso, key=lambda x: (x["iso_loc"], x["iso_kernel_tree"]), reverse=True):
    if r["iso_loc"] >= 4 or r["iso_kernel_tree"] >= 400:
        print(f"  {r['name']:36s} | LoC {r['orig_loc']:4d}->{r['iso_loc']:3d} | Tree {r['orig_kernel_tree']:13d}->{r['iso_kernel_tree']:13d} | DAG {r['iso_kernel_dag']:4d} | [{r['iso_strategy']}]")
