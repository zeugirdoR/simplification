#!/usr/bin/env python3
import glob
import pathlib

ROOT = pathlib.Path("/home/crod569/antigravity/simplification/experiments/lean_llm/dsv2_minif2f")
files = {pathlib.Path(p).stem: pathlib.Path(p) for p in glob.glob(str(ROOT / "**" / "*.lean"), recursive=True)}

for nm in [
    "mathd_numbertheory_127",
    "mathd_numbertheory_237",
    "mathd_numbertheory_3",
    "mathd_numbertheory_353",
    "mathd_numbertheory_447",
    "induction_sumkexp3eqsumksq",
    "induction_11div10tonmn1ton",
    "imo_1964_p1_1",
    "induction_nfactltnexpnm1ngt3",
    "numbertheory_aoddbdiv4asqpbsqmod8eq1",
]:
    if nm in files:
        txt = files[nm].read_text()
        idx = txt.find("theorem ")
        thm = txt[idx:] if idx != -1 else txt
        lines = thm.splitlines()
        print(f"=== {nm} ({len(lines)} lines) ===")
        for l in lines[:28]:
            print("  " + l)
