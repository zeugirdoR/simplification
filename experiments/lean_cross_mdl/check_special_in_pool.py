#!/usr/bin/env python3
import json, pathlib
WORK_DIR = pathlib.Path("/home/crod569/antigravity/simplification/experiments/lean_cross_mdl")
pool = json.loads((WORK_DIR / "verified_pool.json").read_text())
for r in pool:
    if any(k in r["sig"] for k in ["Finset", "∑", "natAbs", "factorial", "choose", "gcd", "lcm", "ModEq", "[MOD", "[ZMOD"]):
        print(f"[{r['source'][:10]:10s}] {r['name']:36s} (LoC={r['orig_loc']:3d}) | {' '.join(r['sig'].split())[:95]}")
