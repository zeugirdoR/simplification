#!/usr/bin/env python3
import json, os, pathlib, subprocess, tempfile
from compress_isolated_60 import LEAN_BIN, WORK_DIR, propose_gcd_lcm, propose_recurrence_isolated

c60 = {r["name"]: r for r in json.loads((WORK_DIR / "corpus_60.json").read_text())}
for nm in ["aime_1984_p7", "amc12a_2021_p8", "mathd_numbertheory_405", "mathd_numbertheory_483", "aimeII_2001_p3", "imo_1959_p1"]:
    r = c60[nm]
    cands = propose_recurrence_isolated(r["sig"], r["body"]) + propose_gcd_lcm(r["sig"])
    for tg, bd in cands:
        if tg == "two_part_mdl_periodic_induction":
            continue
        ind = "\n".join("  " + l for l in bd.splitlines() if l.strip())
        src = f"import compat_prelude\nset_option maxHeartbeats 450000\n{r['sig']}\n{ind}\n"
        with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
            tf.write(src)
            tp = tf.name
        env = os.environ.copy()
        env["PATH"] = f"{LEAN_BIN.parent}:/usr/bin:/bin"
        env["LEAN_PATH"] = str(WORK_DIR)
        p = subprocess.run([str(LEAN_BIN), tp], capture_output=True, text=True, env=env, timeout=15)
        os.unlink(tp)
        errs = [l for l in p.stdout.splitlines() if "error" in l]
        print(f"=== {nm} [{tg}] exit={p.returncode} ===")
        for e in errs[:3]:
            print("  " + e)
        if not errs and p.returncode != 0:
            print("  " + p.stdout[:300])
