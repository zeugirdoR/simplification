import Lean

open Lean

/-- Count naive tree nodes vs unique hash-consed DAG nodes in a CIC `Expr`,
    plus simulate Rissanen Two-Part MDL `let`-dictionary compression on repeated compound subterms! -/
partial def analyzeExpr (e : Expr) : IO (Nat × Nat × Nat) := do
  let countsRef ← IO.mkRef (Std.HashMap.emptyWithCapacity 256 : Std.HashMap Expr Nat)
  let sizesRef  ← IO.mkRef (Std.HashMap.emptyWithCapacity 256 : Std.HashMap Expr Nat)

  let rec walk (cur : Expr) : IO Nat := do
    let m ← countsRef.get
    match m[cur]? with
    | some c =>
      countsRef.set (m.insert cur (c + 1))
      let sm ← sizesRef.get
      return sm.getD cur 1
    | none =>
      countsRef.set (m.insert cur 1)
      let sz ← match cur with
        | .app f a =>
          let sf ← walk f
          let sa ← walk a
          pure (1 + sf + sa)
        | .lam _ t b _ =>
          let st ← walk t
          let sb ← walk b
          pure (1 + st + sb)
        | .forallE _ t b _ =>
          let st ← walk t
          let sb ← walk b
          pure (1 + st + sb)
        | .letE _ t v b _ =>
          let st ← walk t
          let sv ← walk v
          let sb ← walk b
          pure (1 + st + sv + sb)
        | .mdata _ b => walk b
        | .proj _ _ b =>
          let sb ← walk b
          pure (1 + sb)
        | _ => pure 1
      sizesRef.modify (fun sm => sm.insert cur sz)
      return sz

  let treeNodes ← walk e
  let counts ← countsRef.get
  let sizes ← sizesRef.get
  let dagNodes := counts.size

  -- Compute Rissanen Two-Part MDL tree cost after factoring closed/bvar-free repeated sub-Exprs `u`
  -- into `let z_k := u` whenever `(occ - 1) * size(u) > 3 + occ`!
  let mut saved : Nat := 0
  for (sub, occ) in counts.toList do
    if occ >= 2 && !sub.hasLooseBVars then
      let sz := sizes.getD sub 1
      if sz >= 4 then
        let gain := (occ - 1) * sz
        let cost := 3 + occ
        if gain > cost then
          -- Account only for non-overlapping top-level gains conservatively (discount by 2 for nesting)
          saved := saved + (gain - cost) / 2

  let mdlLetNodes := if saved < treeNodes then treeNodes - saved else dagNodes
  return (treeNodes, dagNodes, Nat.max dagNodes mdlLetNodes)

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[
    { module := `Init.Data.Nat.Lemmas },
    { module := `Init.Data.Int.Lemmas },
    { module := `Init.Data.List.Lemmas }
  ] {}

  let mut thmCount : Nat := 0
  let mut totalTree : Nat := 0
  let mut totalDag  : Nat := 0
  let mut totalLetMdl : Nat := 0
  let mut bigExamples : Array (Name × Nat × Nat × Nat) := #[]

  for (name, cinfo) in env.constants.map₁.toList do
    if thmCount >= 600 then
      break
    match cinfo with
    | .thmInfo tval =>
      let ns := name.toString
      if ns.startsWith "Nat." || ns.startsWith "Int." || ns.startsWith "List." then
        let (tr, dg, lm) ← analyzeExpr tval.value
        if tr >= 25 then
          thmCount := thmCount + 1
          totalTree := totalTree + tr
          totalDag  := totalDag + dg
          totalLetMdl := totalLetMdl + lm
          if tr >= 800 && bigExamples.size < 8 then
            bigExamples := bigExamples.push (name, tr, dg, lm)
    | _ => pure ()

  IO.println s!"STDLIB_SUMMARY\t{thmCount}\t{totalTree}\t{totalDag}\t{totalLetMdl}"
  for (nm, tr, dg, lm) in bigExamples do
    IO.println s!"EXAMPLE\t{nm}\t{tr}\t{dg}\t{lm}"
