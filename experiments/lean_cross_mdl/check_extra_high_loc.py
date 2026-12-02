#!/usr/bin/env python3
"""
Quickly inspect aimeII_2001_p3 and check if high-LoC DSV2/Goedel proofs that failed before
our `simpa` fix now compile cleanly with precompiled `import compat_prelude`!
"""
import glob, json, os, pathlib, subprocess, tempfile
from scan_60_corpus import LEAN_BIN, LEAN_LLM, WORK_DIR, count_code_lines, extract_theorem_block, sanitize_notation

pool = json.loads((WORK_DIR / "verified_pool.json").read_text())
existing = {r["name"] for r in pool}

# Print aimeII_2001_p3 and mathd_numbertheory_188 and induction_seq_mul2pnp1
for r in pool:
    if r["name"] in ("aimeII_2001_p3", "mathd_numbertheory_188", "induction_seq_mul2pnp1", "induction_12dvd4expnp1p20"):
        print(f"=== IN POOL: {r['name']} (LoC={r['orig_loc']}, Tree={r['orig_kernel_tree']}) ===")
        print(r["sig"])
        for l in r["body"].splitlines()[:15]:
            print("  " + l)

# Check why amc12a_2021_p8, mathd_numbertheory_277, mathd_numbertheory_711, imo_1981_p6, lean_workbook_10730 failed
files = {pathlib.Path(p).stem: pathlib.Path(p) for p in glob.glob(str(LEAN_LLM / "dsv2_minif2f" / "**" / "*.lean"), recursive=True)}
extra_cands = []
for nm in ["amc12a_2021_p8", "mathd_numbertheory_277", "mathd_numbertheory_495", "mathd_numbertheory_711", "imo_1981_p6", "amc12b_2002_p7"]:
    if nm not in existing and nm in files:
        _, sig, body = extract_theorem_block(files[nm].read_text())
        extra_cands.append(("DeepSeek-Prover-V2 (miniF2F)", nm, sanitize_notation(sig), sanitize_notation(body)))

for jpath in sorted(glob.glob(str(LEAN_LLM / "goedel_workbook_*.json"))):
    for item in json.loads(pathlib.Path(jpath).read_text()).get("rows", []):
        txt = item["row"].get("full_proof", "")
        parsed = extract_theorem_block(txt)
        if parsed and parsed[0] in ("lean_workbook_10730", "lean_workbook_10733", "lean_workbook_1006", "lean_workbook_10337") and parsed[0] not in existing:
            extra_cands.append(("Goedel-Workbook", parsed[0], sanitize_notation(parsed[1]), sanitize_notation(parsed[2])))

for src_lbl, nm, sig_s, body_s in extra_cands:
    lean_src = f"import compat_prelude\nset_option maxHeartbeats 1500000\n{sig_s}\n{body_s}\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(lean_src)
        tp = tf.name
    env = os.environ.copy()
    env["PATH"] = f"{LEAN_BIN.parent}:/usr/bin:/bin"
    env["LEAN_PATH"] = str(WORK_DIR)
    try:
        p = subprocess.run([str(LEAN_BIN), tp], capture_output=True, text=True, env=env, timeout=8)
        first_err = next((l for l in p.stdout.splitlines() if "error" in l), "")
        print(f"EXTRA {nm:30s}: exit={p.returncode} | {first_err[:110]}")
    except subprocess.TimeoutExpired:
        print(f"EXTRA {nm:30s}: TIMEOUT")
    finally:
        os.unlink(tp)
