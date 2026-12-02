#!/usr/bin/env python3
import json, pathlib
WORK_DIR = pathlib.Path("/home/crod569/antigravity/simplification/experiments/lean_cross_mdl")
iso = {r["name"]: r for r in json.loads((WORK_DIR / "isolated_60_results.json").read_text())}
for nm in ["numbertheory_notequiv2i2jasqbsqdiv8", "induction_seq_mul2pnp1", "thm_156", "lean_workbook_10329"]:
    print(f"=== {nm} ===")
    print(iso[nm]["iso_code"][:600])
