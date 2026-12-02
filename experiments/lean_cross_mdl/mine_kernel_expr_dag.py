#!/usr/bin/env python3
"""
Mine compiled C++ kernel `Lean.Expr` subterms simultaneously across all 60 theorems!
Measures:
  1. Sum of per-theorem Kernel Trees & per-theorem Kernel DAGs
  2. Global Cross-Theorem Shared Kernel `Expr` DAG across all 60 theorems simultaneously
  3. Exact closed `Lean.Expr` subterms (size >= 8) shared across >= 2 distinct theorems,
     ranked by Rissanen Two-Part Kernel DAG savings `(k - 1) * size - k`!
"""
import json, os, pathlib, subprocess, tempfile

ROOT = pathlib.Path("/home/crod569/antigravity/simplification")
LEAN_BIN = ROOT / ".toolchain" / "lean4" / "bin" / "lean"
WORK_DIR = ROOT / "experiments" / "lean_cross_mdl"


def analyze_cross_kernel_dag(theorems, code_field: str, label: str):
    lines = [
        "import compat_prelude",
        "set_option linter.unusedVariables false",
        "set_option linter.unusedSimpArgs false",
        "set_option maxHeartbeats 4000000\n",
    ]
    thm_names = []
    for r in theorems:
        lines.append(r[code_field] + "\n")
        thm_names.append(r["name"])

    nm_list_lean = "[" + ", ".join(f"`{nm}" for nm in thm_names) + "]"
    inspector = f"""
open Lean Meta Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let names : List Name := {nm_list_lean}
  let globalSet ← IO.mkRef (Std.HashMap.emptyWithCapacity 4096 : Std.HashMap Expr Nat)
  let thmCountMap ← IO.mkRef (Std.HashMap.emptyWithCapacity 4096 : Std.HashMap Expr Nat)
  let exprDagSize ← IO.mkRef (Std.HashMap.emptyWithCapacity 4096 : Std.HashMap Expr Nat)
  let mut sumTree : Nat := 0
  let mut sumDag : Nat := 0
  let mut sorryCount : Nat := 0

  for nm in names do
    if let some (.thmInfo tv) := env.find? nm then
      let localMap ← IO.mkRef (Std.HashMap.emptyWithCapacity 256 : Std.HashMap Expr Nat)
      let localTree ← IO.mkRef (Std.HashMap.emptyWithCapacity 256 : Std.HashMap Expr Nat)
      let hasSorry ← IO.mkRef false
      let rec go (e : Expr) : IO Nat := do
        if let .const cnm _ := e then
          if cnm == ``sorryAx then hasSorry.set true
        let lm ← localMap.get
        if let some _ := lm[e]? then
          return (← localTree.get).getD e 1
        localMap.set (lm.insert e 1)
        let sz ← match e with
          | .app f a => pure (1 + (← go f) + (← go a))
          | .lam _ t b _ => pure (1 + (← go t) + (← go b))
          | .forallE _ t b _ => pure (1 + (← go t) + (← go b))
          | .letE _ t v b _ => pure (1 + (← go t) + (← go v) + (← go b))
          | .mdata _ b => go b
          | .proj _ _ b => pure (1 + (← go b))
          | _ => pure 1
        localTree.modify (·.insert e sz)
        globalSet.modify (fun gm => gm.insert e (gm.getD e 0 + 1))
        return sz
      let tr ← go tv.value
      if (← hasSorry.get) then sorryCount := sorryCount + 1
      let lmFinal ← localMap.get
      sumTree := sumTree + tr
      sumDag := sumDag + lmFinal.size
      for (subE, _) in lmFinal.toList do
        thmCountMap.modify (fun tm => tm.insert subE (tm.getD subE 0 + 1))

  -- Compute DAG size of candidate shared closed subexpressions (appearing in >= 2 theorems)
  let rec dagSz (e : Expr) : IO Nat := do
    if let some s := (← exprDagSize.get)[e]? then return s
    let vis ← IO.mkRef (Std.HashMap.emptyWithCapacity 32 : Std.HashMap Expr Unit)
    let rec walk (x : Expr) : IO Unit := do
      if (← vis.get).contains x then return ()
      vis.modify (·.insert x ())
      match x with
      | .app f a => walk f; walk a
      | .lam _ t b _ => walk t; walk b
      | .forallE _ t b _ => walk t; walk b
      | .letE _ t v b _ => walk t; walk v; walk b
      | .mdata _ b => walk b
      | .proj _ _ b => walk b
      | _ => pure ()
    walk e
    let s := (← vis.get).size
    exprDagSize.modify (·.insert e s)
    return s

  let gSize := (← globalSet.get).size
  IO.println s!"CROSS_SUMMARY\\t{label}\\tsorry={{sorryCount}}\\tsumTree={{sumTree}}\\tsumDag={{sumDag}}\\tglobalSharedDag={{gSize}}"

  let mut sharedCands : Array (Int × Nat × Nat × String) := #[]
  for (subE, kThms) in (← thmCountMap.get).toList do
    if kThms ≥ 2 && !subE.hasLooseBVars && !subE.isConst && !subE.isSort && !subE.isLit then
      let dsz ← dagSz subE
      if dsz ≥ 6 then
        let savings : Int := (Int.ofNat (kThms - 1)) * (Int.ofNat dsz) - (Int.ofNat kThms)
        if savings > 0 then
          let sStr := (toString subE)
          let preview := if sStr.length > 90 then (sStr.take 90).toString ++ "..." else sStr
          sharedCands := sharedCands.push (savings, kThms, dsz, preview)
  let sorted := sharedCands.qsort (fun a b => a.1 > b.1)
  for idx in [0 : Nat.min 15 sorted.size] do
    let (sav, kt, dsz, prev) := sorted[idx]!
    IO.println s!"SHARED_SUBEXPR\\trank={{idx+1}}\\tsavings={{sav}}\\ttheorems={{kt}}\\tdagSize={{dsz}}\\texpr={{prev}}"
"""
    lines.append(inspector)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write("\n".join(lines))
        tp = tf.name
    env = os.environ.copy()
    env["PATH"] = f"{LEAN_BIN.parent}:/usr/bin:/bin"
    env["LEAN_PATH"] = str(WORK_DIR)
    proc = subprocess.run([str(LEAN_BIN), tp], capture_output=True, text=True, env=env, timeout=120)
    os.unlink(tp)
    for l in proc.stdout.splitlines():
        if l.startswith(("CROSS_SUMMARY", "SHARED_SUBEXPR")):
            print(l)
    if proc.returncode != 0:
        print("ERRORS:", [l for l in proc.stdout.splitlines() if "error" in l][:5])


if __name__ == "__main__":
    iso = json.loads((WORK_DIR / "isolated_60_results.json").read_text())
    analyze_cross_kernel_dag(iso, "iso_code", "Stage1_Isolated_60")
