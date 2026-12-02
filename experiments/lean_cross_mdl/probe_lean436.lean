import Lean

#check @Nat.gcd
#check @Nat.lcm
#check @Nat.gcd_mul_lcm
#check @Nat.gcd_dvd_left
#check @Nat.gcd_dvd_right
#check @Nat.dvd_iff_mod_eq_zero
#check @Int.dvd_iff_emod_eq_zero
#check @Nat.pow_le_pow_right
#check @Nat.pow_le_pow_left
#check @Nat.one_le_pow
#check @Nat.le_of_dvd
#check @Int.natAbs
#check @Rat

-- Test Fin forall decidability and kernel size!
theorem test_amc12b_2004_p3 (x y : Nat) (h₀ : 2 ^ x * 3 ^ y = 1296) : x + y = 8 := by
  have hx : x < 11 := by
    refine Classical.byContradiction (fun h => ?_)
    have h1 : 2 ^ 11 ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 1 ≤ 3 ^ y := Nat.one_le_pow y 3 (by decide)
    have h3 : 2 ^ 11 * 1 ≤ 2 ^ x * 3 ^ y := Nat.mul_le_mul h1 h2
    omega
  have hy : y < 7 := by
    refine Classical.byContradiction (fun h => ?_)
    have h1 : 1 ≤ 2 ^ x := Nat.one_le_pow x 2 (by decide)
    have h2 : 3 ^ 7 ≤ 3 ^ y := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 1 * 3 ^ 7 ≤ 2 ^ x * 3 ^ y := Nat.mul_le_mul h1 h2
    omega
  have hfin : ∀ a : Fin 11, ∀ b : Fin 7, 2 ^ a.val * 3 ^ b.val = 1296 → a.val + b.val = 8 := by decide
  exact hfin ⟨x, hx⟩ ⟨y, hy⟩ h₀

theorem test_mathd_100 (n : Nat) (h₀ : 0 < n) (h₁ : Nat.gcd n 40 = 10)
    (h₂ : Nat.lcm n 40 = 280) : n = 70 := by
  have h3 := Nat.gcd_mul_lcm n 40
  rw [h₁, h₂] at h3
  omega

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  for nm in [`test_amc12b_2004_p3, `test_mathd_100] do
    if let some (.thmInfo tv) := env.find? nm then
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
      IO.println s!"{nm}: sorry={hasSorry}, tree={tr}, dag={dg}"
