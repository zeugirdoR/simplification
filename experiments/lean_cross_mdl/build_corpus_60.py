#!/usr/bin/env python3
import glob, json, os, pathlib, subprocess, tempfile
from scan_60_corpus import LEAN_BIN, LEAN_LLM, WORK_DIR, count_code_lines, extract_theorem_block, sanitize_notation

pool = json.loads((WORK_DIR / "verified_pool.json").read_text())
existing = {r["name"] for r in pool}
files = {pathlib.Path(p).stem: pathlib.Path(p) for p in glob.glob(str(LEAN_LLM / "dsv2_minif2f" / "**" / "*.lean"), recursive=True)}

for nm in ["amc12a_2021_p8", "mathd_numbertheory_277", "mathd_numbertheory_711"]:
    if nm in existing or nm not in files:
        continue
    txt = files[nm].read_text()
    _, sig, body = extract_theorem_block(txt)
    sig_s = sanitize_notation(sig)
    body_s = sanitize_notation(body)
    src = f"""import compat_prelude
set_option maxHeartbeats 3000000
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
    try:
        p = subprocess.run([str(LEAN_BIN), tp], capture_output=True, text=True, env=env, timeout=25)
        ok_line = next((l for l in p.stdout.splitlines() if l.startswith("OK\t")), None)
        if ok_line:
            _, tr_s, dg_s = ok_line.split("\t")
            loc = count_code_lines(sig_s + "\n" + body_s)
            pool.append({
                "source": "DeepSeek-Prover-V2 (miniF2F)",
                "name": nm,
                "sig": sig_s,
                "body": body_s,
                "orig_loc": loc,
                "orig_chars": len(sig_s + "\n" + body_s),
                "orig_kernel_tree": int(tr_s),
                "orig_kernel_dag": int(dg_s),
                "in_exp2": False,
            })
            print(f"ADDED {nm}: LoC={loc}, Tree={tr_s}, DAG={dg_s}")
        else:
            err = next((l for l in p.stdout.splitlines() if "error" in l), p.stdout[:200])
            print(f"SKIP {nm}: {err}")
    except subprocess.TimeoutExpired:
        print(f"TIMEOUT {nm}")
    finally:
        os.unlink(tp)

# Select our canonical 60-theorem corpus:
# - All 20 theorems from Experiment 2 (100% continuity!)
# - Top 20 out-of-sample DeepSeek-Prover-V2 (miniF2F) theorems by LoC
# - Top 10 out-of-sample Goedel-Workbook theorems by (LoC, KernelTree)
# - Top 10 out-of-sample DeepSeek-Prover-V1 theorems by (LoC, KernelTree)
exp2 = sorted([r for r in pool if r["in_exp2"]], key=lambda r: r["orig_loc"], reverse=True)
dsv2_new = sorted(
    [r for r in pool if not r["in_exp2"] and r["source"] == "DeepSeek-Prover-V2 (miniF2F)"],
    key=lambda r: (r["orig_loc"], r["orig_kernel_tree"]),
    reverse=True,
)[:20]
goedel_new = sorted(
    [r for r in pool if r["source"] == "Goedel-Workbook"],
    key=lambda r: (r["orig_loc"], r["orig_kernel_tree"]),
    reverse=True,
)[:10]
v1_new = sorted(
    [r for r in pool if r["source"] == "DeepSeek-Prover-V1"],
    key=lambda r: (r["orig_loc"], r["orig_kernel_tree"]),
    reverse=True,
)[:10]

corpus_60 = exp2 + dsv2_new + goedel_new + v1_new
assert len(corpus_60) == 60, f"Expected 60, got {len(corpus_60)}"
(WORK_DIR / "verified_pool.json").write_text(json.dumps(pool, indent=2))
(WORK_DIR / "corpus_60.json").write_text(json.dumps(corpus_60, indent=2))
print(f"\nSaved canonical 60-theorem corpus to corpus_60.json!")
print(f"  20 Exp2 DSV2 + 20 Out-of-Sample DSV2 + 10 Goedel-Workbook + 10 DeepSeek-Prover-V1 = {len(corpus_60)}")
print(f"  Total Orig LoC:         {sum(r['orig_loc'] for r in corpus_60):,}")
print(f"  Total Orig Chars:       {sum(r['orig_chars'] for r in corpus_60):,}")
print(f"  Total Orig Kernel Tree: {sum(r['orig_kernel_tree'] for r in corpus_60):,}")
print(f"  Total Orig Kernel DAG:  {sum(r['orig_kernel_dag'] for r in corpus_60):,}")
