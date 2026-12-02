#!/usr/bin/env python3
import glob, json, pathlib, re

ROOT = pathlib.Path("/home/crod569/antigravity/simplification/experiments/lean_llm")
for p in sorted(glob.glob(str(ROOT / "dsv2_minif2f" / "**" / "*.lean"), recursive=True)):
    txt = pathlib.Path(p).read_text()
    if any(x in txt for x in ["ℝ", "ℂ", "Real.", "Complex."]):
        continue
    if re.search(r"\b(Even|Odd|even_iff|odd_iff)\b", txt):
        lines = [l.strip() for l in txt.splitlines() if re.search(r"\b(Even|Odd|even_iff|odd_iff)\b", l)]
        print(f"DSV2 {pathlib.Path(p).stem}: {lines[:4]}")

for jp in sorted(glob.glob(str(ROOT / "goedel_workbook_*.json"))):
    for item in json.loads(pathlib.Path(jp).read_text()).get("rows", []):
        txt = item["row"].get("full_proof", "")
        if any(x in txt for x in ["ℝ", "ℂ", "Real.", "Complex."]):
            continue
        if re.search(r"\b(Even|Odd|even_iff|odd_iff)\b", txt):
            lines = [l.strip() for l in txt.splitlines() if re.search(r"\b(Even|Odd|even_iff|odd_iff)\b", l)]
            print(f"Goedel {item['row'].get('problem_id')}: {lines[:4]}")
