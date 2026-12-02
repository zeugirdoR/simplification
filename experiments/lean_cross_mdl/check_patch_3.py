#!/usr/bin/env python3
import json, os, subprocess, tempfile
from compress_isolated_60 import LEAN_BIN, WORK_DIR
from patch_isolated_outliers import build_fixed_isolated_periodic, propose_extra_general

c60 = {r["name"]: r for r in json.loads((WORK_DIR / "isolated_60_results.json").read_text())}
for nm in ["mathd_numbertheory_405", "induction_seq_mul2pnp1", "numbertheory_notequiv2i2jasqbsqdiv8"]:
    r = c60[nm]
    cands = build_fixed_isolated_periodic(r["sig"]) if "405" in nm else propose_extra_general(r["sig"])
    for tg, bd in cands[:2]:
        ind = "\n".join("  " + l for l in bd.splitlines() if l.strip())
        src = f"import compat_prelude\nset_option maxHeartbeats 450000\n{r['sig']}\n{ind}\n"
        with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
            tf.write(src)
            tp = tf.name
        env = os.environ.copy()
        env["PATH"] = f"{LEAN_BIN.parent}:/usr/bin:/bin"
        env["LEAN_PATH"] = str(WORK_DIR)
        p = subprocess.run([str(LEAN_BIN), tp], capture_output=True, text=True, env=env, timeout=10)
        os.unlink(tp)
        print(f"=== {nm} [{tg}] exit={p.returncode} ===")
        for l in p.stdout.splitlines()[:4]:
            print("  " + l)
