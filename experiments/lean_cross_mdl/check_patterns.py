#!/usr/bin/env python3
"""
Check exact usage patterns of interval_cases, cases', Finset.range, Finset.Icc, Nat.factorial, Nat.ModEq
across dsv2_minif2f, deepseek_v1, and goedel_workbook.
"""
import glob
import json
import pathlib
import re

ROOT = pathlib.Path("/home/crod569/antigravity/simplification/experiments/lean_llm")

for pat, label in [
    (r"interval_cases[^\n]*", "interval_cases"),
    (r"cases'[^\n]*", "cases'"),
    (r"∑[^\n]*", "sum"),
    (r"Nat\.factorial|!", "factorial"),
    (r"ModEq|\[MOD|\[ZMOD", "ModEq"),
]:
    examples = []
    for p in sorted(glob.glob(str(ROOT / "dsv2_minif2f" / "**" / "*.lean"), recursive=True)):
        txt = pathlib.Path(p).read_text()
        if any(x in txt for x in ["ℝ", "ℂ", "Real.", "Complex."]):
            continue
        for m in re.findall(pat, txt):
            examples.append((pathlib.Path(p).stem, m.strip()))
            break
    print(f"=== {label}: {len(examples)} files ===")
    for st, ex in examples[:10]:
        print(f"  {st:32s}: {ex[:90]}")
