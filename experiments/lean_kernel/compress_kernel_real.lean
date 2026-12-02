import Lean

open Lean Core Meta

partial def treeSize (e : Expr) : Nat :=
  match e with
  | .app f a => 1 + treeSize f + treeSize a
  | .lam _ t b _ => 1 + treeSize t + treeSize b
  | .forallE _ t b _ => 1 + treeSize t + treeSize b
  | .letE _ t v b _ => 1 + treeSize t + treeSize v + treeSize b
  | .mdata _ b => treeSize b
  | .proj _ _ b => 1 + treeSize b
  | _ => 1

partial def collectSubtermCounts (e : Expr) : Std.HashMap Expr Nat :=
  let rec go (c : Expr) (m : Std.HashMap Expr Nat) : Std.HashMap Expr Nat :=
    let m := m.insert c ((m.getD c 0) + 1)
    match c with
    | .app f a => go a (go f m)
    | .lam _ t b _ => go b (go t m)
    | .forallE _ t b _ => go b (go t m)
    | .letE _ t v b _ => go b (go v (go t m))
    | .mdata _ b => go b m
    | .proj _ _ b => go b m
    | _ => m
  go e (Std.HashMap.emptyWithCapacity 256)

partial def replaceClosedFVarExpr (e : Expr) (target : Expr) (fvar : Expr) : Expr :=
  if e == target then
    fvar
  else
    match e with
    | .app f a => .app (replaceClosedFVarExpr f target fvar) (replaceClosedFVarExpr a target fvar)
    | .lam n t b bi => .lam n (replaceClosedFVarExpr t target fvar) (replaceClosedFVarExpr b target fvar) bi
    | .forallE n t b bi => .forallE n (replaceClosedFVarExpr t target fvar) (replaceClosedFVarExpr b target fvar) bi
    | .letE n t v b nd => .letE n (replaceClosedFVarExpr t target fvar) (replaceClosedFVarExpr v target fvar) (replaceClosedFVarExpr b target fvar) nd
    | .mdata md b => .mdata md (replaceClosedFVarExpr b target fvar)
    | .proj tn idx b => .proj tn idx (replaceClosedFVarExpr b target fvar)
    | _ => e

/-- Recursive `withLetDecl` Rissanen Two-Part MDL `letE` compressor inside `MetaM`! -/
partial def mdlLetLoop (fuel : Nat) (body : Expr) : MetaM (Expr × Nat) := do
  if fuel == 0 then
    return (body, 0)
  let counts : Std.HashMap Expr Nat := collectSubtermCounts body
  let mut bestCand : Option (Expr × Expr × Int) := none
  for (sub, occ) in counts.toList do
    if occ >= 2 && !(Expr.hasLooseBVars sub) && !sub.isFVar && !sub.isConst && !sub.isSort && !sub.isLit then
      let sz := treeSize sub
      if sz >= 4 then
        let ty? ← try some <$> inferType sub catch _ => pure none
        if let some ty := ty? then
          if !ty.hasLooseBVars then
            let tySz := treeSize ty
            -- Exact Two-Part MDL change in CIC `treeSize`:
            -- Before: `occ * sz`. After `let z : ty := sub in body[sub := z]`: `1 + tySz + sz + occ * 1`!
            let netGain : Int := (Int.ofNat (occ * sz)) - (Int.ofNat (1 + tySz + sz + occ))
            if netGain >= 4 then
              match bestCand with
              | none => bestCand := some (sub, ty, netGain)
              | some (_, _, bestG) =>
                if netGain > bestG then
                  bestCand := some (sub, ty, netGain)
  match bestCand with
  | none => return (body, 0)
  | some (chosenSub, chosenTy, _) =>
    withLetDecl (`mdl_u) chosenTy chosenSub fun zFVar => do
      let replaced := replaceClosedFVarExpr body chosenSub zFVar
      let (innerCompressed, innerLets) ← mdlLetLoop (fuel - 1) replaced
      let letWrapped ← mkLetFVars #[zFVar] innerCompressed
      if treeSize letWrapped < treeSize body then
        return (letWrapped, innerLets + 1)
      else
        return (body, 0)

def fullCompressAndCheck (idx : Nat) (tval : TheoremVal) : CoreM (Option (Nat × Nat × Nat)) := do
  let ((compExpr, piSaved, numLets), _) ← (do
    lambdaTelescope tval.value fun xs body0 => do
      -- Pass 1: Proof-Irrelevance Deduplication across subterms proving the exact same `Prop`!
      let counts0 : Std.HashMap Expr Nat := collectSubtermCounts body0
      let mut bestProofByProp : Std.HashMap Expr (Expr × Nat) := Std.HashMap.emptyWithCapacity 64
      let mut replacements : Array (Expr × Expr) := #[]
      for (sub, _) in counts0.toList do
        if !(Expr.hasLooseBVars sub) && treeSize sub >= 4 then
          let ty? ← try some <$> inferType sub catch _ => pure none
          if let some ty := ty? then
            if (← try isProp ty catch _ => pure false) then
              let sz := treeSize sub
              match bestProofByProp[ty]? with
              | none => bestProofByProp := bestProofByProp.insert ty (sub, sz)
              | some (prevBest, prevSz) =>
                if sz < prevSz then
                  replacements := replacements.push (prevBest, sub)
                  bestProofByProp := bestProofByProp.insert ty (sub, sz)
                else if sub != prevBest then
                  replacements := replacements.push (sub, prevBest)
      let mut body := body0
      let mut piS := 0
      for (oldS, newS) in replacements do
        let b0 := treeSize body
        let cand := replaceClosedFVarExpr body oldS newS
        if treeSize cand < b0 then
          body := cand
          piS := piS + (b0 - treeSize cand)

      -- Pass 2: Rissanen Two-Part MDL `letE` Dictionary Extraction
      let (letBody, nL) ← mdlLetLoop 24 body
      let finalProof ← mkLambdaFVars xs letBody
      return (finalProof, piS, nL)
  ).run {}

  let compTr := treeSize compExpr
  let origTr := treeSize tval.value
  if compTr < origTr then
    -- STRICT C++ KERNEL VERIFICATION (`Lean.addDecl` invokes Lean 4's C++ Kernel typechecker!)
    let decl := Declaration.thmDecl {
      name := Name.mkSimple s!"_sim_kernel_checked_{idx}"
      levelParams := tval.levelParams
      type := tval.type
      value := compExpr
    }
    addDecl decl
    return some (compTr, piSaved, numLets)
  else
    return none

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[
    { module := `Init.Data.Nat.Lemmas },
    { module := `Init.Data.Int.Lemmas },
    { module := `Init.Data.List.Lemmas }
  ] {}

  let mut tested : Nat := 0
  let mut improvedCount : Nat := 0
  let mut kernelRejected : Nat := 0
  let mut origTreeTotal : Nat := 0
  let mut compTreeTotal : Nat := 0
  let mut origDagTotal  : Nat := 0
  let mut totalLets     : Nat := 0
  let mut totalPiSaved  : Nat := 0
  let mut globalDag : Std.HashMap Expr Nat := Std.HashMap.emptyWithCapacity 16384
  let mut topWins : Array (Name × Nat × Nat × Nat × Nat) := #[]

  let mut curEnv := env
  for (name, cinfo) in env.constants.map₁.toList do
    if tested >= 300 then
      break
    match cinfo with
    | .thmInfo tval =>
      let ns := name.toString
      if ns.startsWith "Nat." || ns.startsWith "Int." || ns.startsWith "List." then
        let origTr := treeSize tval.value
        if origTr >= 60 && origTr <= 10000 then
          tested := tested + 1
          let origCounts : Std.HashMap Expr Nat := collectSubtermCounts tval.value
          let origDg := origCounts.size
          for (sub, c) in origCounts.toList do
            globalDag := globalDag.insert sub ((globalDag.getD sub 0) + c)

          let ctxCore : Core.Context := { fileName := "<kernel_sim>", fileMap := default, maxHeartbeats := 600000 }
          let stCore  : Core.State   := { env := curEnv }
          let res? ← try
            let (out?, st') ← (fullCompressAndCheck tested tval).toIO ctxCore stCore
            curEnv := st'.env
            pure (some out?)
          catch _ =>
            pure none

          match res? with
          | some (some (compTr, piS, nL)) =>
            improvedCount := improvedCount + 1
            origTreeTotal := origTreeTotal + origTr
            compTreeTotal := compTreeTotal + compTr
            origDagTotal  := origDagTotal + origDg
            totalLets     := totalLets + nL
            totalPiSaved  := totalPiSaved + piS
            if origTr >= 600 && topWins.size < 10 && compTr * 10 < origTr * 7 then
              topWins := topWins.push (name, origTr, compTr, origDg, nL)
          | some none =>
            origTreeTotal := origTreeTotal + origTr
            compTreeTotal := compTreeTotal + origTr
            origDagTotal  := origDagTotal + origDg
          | none =>
            kernelRejected := kernelRejected + 1
            origTreeTotal := origTreeTotal + origTr
            compTreeTotal := compTreeTotal + origTr
            origDagTotal  := origDagTotal + origDg
    | _ => pure ()

  IO.println s!"KERNEL_EXP1_SUMMARY\ttested={tested}\timproved={improvedCount}\trejected={kernelRejected}\torig_tree={origTreeTotal}\tlet_pi_compressed_tree={compTreeTotal}\tper_thm_dag={origDagTotal}\tcross_module_global_dag={globalDag.size}\tlets_invented={totalLets}\tpi_saved={totalPiSaved}"
  for (nm, otr, ctr, odg, nl) in topWins do
    IO.println s!"WIN\t{nm}\torig_tree={otr}\tlet_tree={ctr}\tdag={odg}\tlets={nl}"
