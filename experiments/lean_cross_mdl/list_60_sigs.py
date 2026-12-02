#!/usr/bin/env python3
import json, pathlib

WORK_DIR = pathlib.Path("/home/crod569/antigravity/simplification/experiments/lean_cross_mdl")
c60 = json.loads((WORK_DIR / "corpus_60.json").read_text())
for i, r in enumerate(c60):
    sig_one = " ".join(r["sig"].split())
    print(f"{i+1:2d}. [{r['source'][:10]:10s}] {r['name']:36s} (LoC={r['orig_loc']:4d}, Tree={r['orig_kernel_tree']:13d}) | {sig_one[:105]}")
