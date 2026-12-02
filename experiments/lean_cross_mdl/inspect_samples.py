#!/usr/bin/env python3
"""
Inspect specific DSV2, V1, and Goedel proofs to see what compatibility prelude definitions
and tactics are needed in Lean 4.36.0 (without Mathlib, 0 sorryAx).
"""
import glob
import json
import pathlib

ROOT = pathlib.Path("/home/crod569/antigravity/simplification")
LEAN_LLM = ROOT / "experiments" / "lean_llm"
DSV2_DIR = LEAN_LLM / "dsv2_minif2f"


def show_dsv2(names):
    files = {pathlib.Path(p).stem: pathlib.Path(p) for p in glob.glob(str(DSV2_DIR / "**" / "*.lean"), recursive=True)}
    for nm in names:
        if nm in files:
            txt = files[nm].read_text()
            idx = txt.find("theorem ")
            thm = txt[idx:] if idx != -1 else txt
            lines = thm.splitlines()
            print(f"=== DSV2: {nm} ({len(lines)} lines) ===")
            for l in lines[:35]:
                print("  " + l)
            if len(lines) > 35:
                print("  ... [last 10 lines] ...")
                for l in lines[-10:]:
                    print("  " + l)


def show_goedel_v1():
    print("\n=== GOEDEL SAMPLES ===")
    for p in sorted(glob.glob(str(LEAN_LLM / "goedel_workbook_*.json"))):
        d = json.loads(pathlib.Path(p).read_text())
        for item in d.get("rows", []):
            r = item["row"]
            thm = r.get("full_proof", "")
            if any(x in thm for x in ["ℝ", "ℂ", "Real.", "Complex.", "Filter", "Polynomial", "Matrix", "Set.", "Equiv"]):
                continue
            idx = thm.find("theorem ")
            if idx != -1:
                sub = thm[idx:]
                lines = [l for l in sub.splitlines() if l.strip()]
                if len(lines) >= 15:
                    print(f"--- Goedel {r.get('problem_id')} ({len(lines)} non-empty lines) ---")
                    for l in sub.splitlines()[:25]:
                        print("  " + l)
    print("\n=== V1 SAMPLES ===")
    shown = 0
    for p in sorted(glob.glob(str(LEAN_LLM / "deepseek_v1_*.json"))):
        d = json.loads(pathlib.Path(p).read_text())
        for item in d.get("rows", []):
            r = item["row"]
            thm = r.get("formal_statement", "") + "\n" + r.get("formal_proof", "")
            if any(x in thm for x in ["ℝ", "ℂ", "Real.", "Complex.", "Filter", "Polynomial", "Matrix", "Set.", "Equiv"]):
                continue
            lines = [l for l in thm.splitlines() if l.strip()]
            if len(lines) >= 7 and shown < 10:
                shown += 1
                print(f"--- V1 {r.get('name')} ({len(lines)} non-empty lines) ---")
                for l in thm.splitlines():
                    print("  " + l)


if __name__ == "__main__":
    show_dsv2([
        "amc12a_2021_p8",
        "mathd_numbertheory_405",
        "mathd_numbertheory_483",
        "mathd_numbertheory_277",
        "mathd_numbertheory_495",
        "mathd_numbertheory_711",
        "amc12b_2002_p7",
        "mathd_numbertheory_296",
        "imo_1981_p6",
        "imo_1992_p1",
    ])
    show_goedel_v1()
