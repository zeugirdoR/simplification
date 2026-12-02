#!/usr/bin/env python3
"""
Explore available published LLM Lean 4 proofs in experiments/lean_llm/ (READ-ONLY).
"""
import glob
import json
import pathlib
import re
from collections import Counter

ROOT = pathlib.Path("/home/crod569/antigravity/simplification")
LEAN_LLM = ROOT / "experiments" / "lean_llm"
DSV2_DIR = LEAN_LLM / "dsv2_minif2f"


def inspect_sources():
    dsv2_files = sorted(glob.glob(str(DSV2_DIR / "**" / "*.lean"), recursive=True))
    print(f"DeepSeek-Prover-V2 miniF2F files: {len(dsv2_files)}")

    v1_rows = []
    for p in sorted(glob.glob(str(LEAN_LLM / "deepseek_v1_*.json"))):
        d = json.loads(pathlib.Path(p).read_text())
        v1_rows.extend(d.get("rows", []))
    print(f"DeepSeek-Prover-V1 rows: {len(v1_rows)}")
    if v1_rows:
        print("  V1 keys:", list(v1_rows[0]["row"].keys()))

    goedel_rows = []
    for p in sorted(glob.glob(str(LEAN_LLM / "goedel_workbook_*.json"))):
        d = json.loads(pathlib.Path(p).read_text())
        goedel_rows.extend(d.get("rows", []))
    print(f"Goedel-Workbook rows: {len(goedel_rows)}")
    if goedel_rows:
        print("  Goedel keys:", list(goedel_rows[0]["row"].keys()))
        for i in range(min(3, len(goedel_rows))):
            r = goedel_rows[i]["row"]
            for k, v in r.items():
                if isinstance(v, str) and "theorem " in v:
                    print(f"  Goedel[{i}][{k}] snippet:", v[:200].replace("\n", " "))

    # Let's check feature tokens in DSV2, V1, Goedel
    def classify_features(txt: str):
        feats = []
        for tok in [
            "ℝ", "ℂ", "ℚ", "Real.", "Complex.", "Rat.",
            "Finset.range", "Finset.Icc", "Finset.filter", "Finset", "∑", "∏",
            "Nat.Prime", "Nat.factorial", "!", "Nat.gcd", "Nat.lcm", "Nat.ModEq",
            "Int.natAbs", "Nat.digits", "Nat.divisors", "ZMod", "Polynomial",
            "Filter", "Set.", "Equiv", "Matrix", "interval_cases", "cases'", "aesop"
        ]:
            if tok in txt:
                feats.append(tok)
        return feats

    pure_dsv2 = 0
    ext_dsv2 = 0
    feat_counter = Counter()
    dsv2_samples = []
    for f in dsv2_files:
        txt = pathlib.Path(f).read_text()
        idx = txt.find("theorem ")
        if idx == -1:
            continue
        thm = txt[idx:]
        feats = classify_features(thm)
        for ft in feats:
            feat_counter[ft] += 1
        hard_reals = any(x in thm for x in ["ℝ", "ℂ", "Real.", "Complex.", "Filter", "Polynomial", "Matrix", "Set.", "Equiv"])
        if not hard_reals:
            ext_dsv2 += 1
            loc = len([l for l in thm.splitlines() if l.strip() and not l.strip().startswith("--")])
            dsv2_samples.append((loc, pathlib.Path(f).stem, feats))
        if not feats:
            pure_dsv2 += 1

    print(f"DSV2 pure (no special tokens): {pure_dsv2}, non-Real/Complex/Set/Filter: {ext_dsv2}")
    print("DSV2 feature counts:", feat_counter.most_common(25))
    dsv2_samples.sort(reverse=True)
    print("Top 35 DSV2 non-Real/Complex candidates by LoC:")
    for loc, name, feats in dsv2_samples[:35]:
        print(f"  {loc:4d} LoC | {name:35s} | {feats}")

    # Check V1 non-Real/Complex
    v1_cands = []
    for i, item in enumerate(v1_rows):
        r = item["row"]
        thm = r.get("formal_statement", "") + "\n" + r.get("formal_proof", "")
        if "theorem " not in thm:
            continue
        hard_reals = any(x in thm for x in ["ℝ", "ℂ", "Real.", "Complex.", "Filter", "Polynomial", "Matrix", "Set.", "Equiv"])
        if not hard_reals:
            feats = classify_features(thm)
            loc = len([l for l in thm.splitlines() if l.strip() and not l.strip().startswith("--")])
            m = re.search(r"theorem\s+([A-Za-z0-9_']+)", thm)
            nm = m.group(1) if m else f"v1_{i}"
            v1_cands.append((loc, nm, feats))
    print(f"\nV1 non-Real/Complex candidates: {len(v1_cands)}")
    v1_cands.sort(reverse=True)
    for loc, name, feats in v1_cands[:20]:
        print(f"  {loc:4d} LoC | {name:35s} | {feats}")

    # Check Goedel non-Real/Complex
    g_cands = []
    for i, item in enumerate(goedel_rows):
        r = item["row"]
        # Find proof field
        thm = ""
        for k, v in r.items():
            if isinstance(v, str) and "theorem " in v and ":=" in v:
                thm = v
                break
        if not thm:
            continue
        hard_reals = any(x in thm for x in ["ℝ", "ℂ", "Real.", "Complex.", "Filter", "Polynomial", "Matrix", "Set.", "Equiv"])
        if not hard_reals:
            feats = classify_features(thm)
            loc = len([l for l in thm.splitlines() if l.strip() and not l.strip().startswith("--")])
            m = re.search(r"theorem\s+([A-Za-z0-9_']+)", thm)
            nm = m.group(1) if m else f"goedel_{i}"
            g_cands.append((loc, nm, feats))
    print(f"\nGoedel non-Real/Complex candidates: {len(g_cands)}")
    g_cands.sort(reverse=True)
    for loc, name, feats in g_cands[:20]:
        print(f"  {loc:4d} LoC | {name:35s} | {feats}")


if __name__ == "__main__":
    inspect_sources()
