#!/usr/bin/env python3
import glob, json, os, pathlib, subprocess, tempfile
from scan_60_corpus import LEAN_BIN, LEAN_LLM, WORK_DIR, count_code_lines, extract_theorem_block, sanitize_notation

# Verify the 3 missing Exp2 theorems using precompiled `import compat_prelude`
pool = json.loads((WORK_DIR / "verified_pool.json").read_text())
existing = {r["name"] for r in pool}
files = {pathlib.Path(p).stem: pathlib.Path(p) for p in glob.glob(str(LEAN_LLM / "dsv2_minif2f" / "**" / "*.lean"), recursive=True)}

for nm in ["amc12b_2004_p3", "induction_divisibility_3divnto3m2n", "mathd_numbertheory_102"]:
    if nm in existing:
        continue
    txt = files[nm].read_text()
    _, sig, body = extract_theorem_block(txt)
    sig_s = sanitize_notation(sig)
    body_s = sanitize_notation(body)
    src = f"""import compat_prelude
set_option maxHeartbeats 4000000
{sig_s}
{body_s}

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  if let some (.thmInfo tv) := env.find? `{nm} then
    let mRef ← IO.mkRef (Std.HashMap.emptyWithCapacity 128 : Std.HashMap Expr Nat)
    let sRef ← IO.mkRef (Std.HashMap.emptyWithCapacity 128 : Std.HashMap Expr Nat)
    let sorryRef ← IO.mkRef false
    let rec go (c : Expr) : IO Nat := do
      if let .const cnm _ := c then
        if cnm == ``sorryAx then sorryRef.set true
      let m ← mRef.get
      if let some prev := m[c]? then
        mRef.set (m.insert c (prev + 1))
        return (← sRef.get).getD c 1
      mRef.set (m.insert c 1)
      let sz ← match c with
        | .app f a => pure (1 + (← go f) + (← go a))
        | .lam _ t b _ => pure (1 + (← go t) + (← go b))
        | .forallE _ t b _ => pure (1 + (← go t) + (← go b))
        | .letE _ t v b _ => pure (1 + (← go t) + (← go v) + (← go b))
        | .mdata _ b => go b
        | .proj _ _ b => pure (1 + (← go b))
        | _ => pure 1
      sRef.modify (·.insert c sz)
      return sz
    let tr ← go tv.value
    let hasSorry ← sorryRef.get
    let dg := (← mRef.get).size
    if !hasSorry then
      IO.println s!"OK\\t{{tr}}\\t{{dg}}"
"""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(src)
        tp = tf.name
    env = os.environ.copy()
    env["PATH"] = f"{LEAN_BIN.parent}:/usr/bin:/bin"
    env["LEAN_PATH"] = str(WORK_DIR)
    p = subprocess.run([str(LEAN_BIN), tp], capture_output=True, text=True, env=env, timeout=60)
    os.unlink(tp)
    print(f"{nm}: exit={p.returncode}, stdout={p.stdout.strip()}")
    for line in p.stdout.splitlines():
        if line.startswith("OK\t"):
            _, tr_s, dg_s = line.split("\t")
            pool.append({
                "source": "DeepSeek-Prover-V2 (miniF2F)",
                "name": nm,
                "sig": sig_s,
                "body": body_s,
                "orig_loc": count_code_lines(sig_s + "\n" + body_s),
                "orig_chars": len(sig_s + "\n" + body_s),
                "orig_kernel_tree": int(tr_s),
                "orig_kernel_dag": int(dg_s),
                "in_exp2": True,
            })

(WORK_DIR / "verified_pool.json").write_text(json.dumps(pool, indent=2))
print(f"Updated verified_pool.json: {len(pool)} total theorems, {sum(1 for r in pool if r['in_exp2'])}/20 Exp2 theorems.")
