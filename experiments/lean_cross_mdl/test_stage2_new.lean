import compat_prelude

set_option linter.unusedVariables false

def mdl_bcheck (p : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => p lo
  | k + 1, lo => mdl_bcheck p k lo && mdl_bcheck p k (lo + 2 ^ k)

theorem mdl_bcheck_spec (p : Nat → Bool) :
    ∀ k lo, mdl_bcheck p k lo = true → ∀ x, lo ≤ x → x < lo + 2 ^ k → p x = true
  | 0, lo, h, x, hlo, hhi => by
    have hx : x = lo := Nat.le_antisymm (Nat.lt_succ_iff.mp hhi) hlo
    exact hx ▸ h
  | k + 1, lo, h, x, hlo, hhi => by
    rw [mdl_bcheck, Bool.and_eq_true] at h
    by_cases hmid : x < lo + 2 ^ k
    · exact mdl_bcheck_spec p k lo h.1 x hlo hmid
    · refine mdl_bcheck_spec p k (lo + 2 ^ k) h.2 x (Nat.le_of_not_lt hmid) ?_
      rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc] at hhi
      exact hhi

def mdl_poly_nat : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, x => c + x * mdl_poly_nat cs x

theorem mdl_poly_nat_mod (cs : List Nat) (x m : Nat) :
    mdl_poly_nat cs x % m = mdl_poly_nat cs (x % m) % m := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    dsimp [mdl_poly_nat]
    rw [Nat.add_mod, Nat.mul_mod, ih]
    conv => rhs; rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

theorem mdl_poly_nat_mod_pred (cs : List Nat) (m k : Nat) (hm : 0 < m) (hkm : m ≤ 2 ^ k)
    (q : Nat → Nat → Bool)
    (hchk : mdl_bcheck (fun r => q r (mdl_poly_nat cs r % m)) k 0 = true)
    (n v : Nat) (hv : v = mdl_poly_nat cs n) : q (n % m) (v % m) = true := by
  rw [hv, mdl_poly_nat_mod]
  have hlt : n % m < 2 ^ k := Nat.lt_of_lt_of_le (Nat.mod_lt n hm) hkm
  exact mdl_bcheck_spec _ k 0 hchk (n % m) (Nat.zero_le _) (by rw [Nat.zero_add]; exact hlt)

theorem test_aime1984 (f : Int → Int) (h₀ : ∀ n, 1000 ≤ n → f n = n - 3)
    (h₁ : ∀ n, n < 1000 → f n = f (f (n + 5))) : f 84 = 997 := by
  have hper : ∀ m : Nat, f (999 - (m : Int)) = 998 - ((m % 2 : Nat) : Int) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases hm : m < 5
      · rcases m with _ | _ | _ | _ | _ | _
        · have a := h₁ 999 (by omega); have b := h₀ 1004 (by omega); have c := h₀ 1001 (by omega); grind
        · have a := h₁ 998 (by omega); have b := h₀ 1003 (by omega); have c := h₀ 1000 (by omega); grind
        · have i0 := ih 0 (by omega); have a := h₁ 997 (by omega); have b := h₀ 1002 (by omega); grind
        · have i1 := ih 1 (by omega); have a := h₁ 996 (by omega); have b := h₀ 1001 (by omega); grind
        · have i2 := ih 2 (by omega); have a := h₁ 995 (by omega); have b := h₀ 1000 (by omega); grind
        · omega
      · have hr := h₁ (999 - (m : Int)) (by omega)
        have i5 := ih (m - 5) (by omega)
        by_cases hp : m % 2 = 0
        · have i2 := ih 2 (by omega); grind
        · have i1 := ih 1 (by omega); grind
  have hf := hper 915; grind

theorem test_wb_10329 : ∀ n : Nat, 2 ∣ n.choose 2 → 4 ∣ n * (n - 1) → n ≡ 0 [ZMOD 4] ∨ n ≡ 1 [ZMOD 4] := by
  intro n _h0 h1
  rcases n with _ | k
  · left; rfl
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_sub_cancel] at h1
    have hb := of_decide_eq_true (mdl_poly_nat_mod_pred [0, 1, 1] 4 2 (Nat.zero_lt_succ _) (Nat.le_refl _)
      (fun r v => decide (v = 0 → r = 0 ∨ r = 3)) rfl k ((k + 1) * k) (by dsimp [mdl_poly_nat]; grind)) h1
    simp only [Int.modEq_iff]; omega

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  for nm in [`test_aime1984, `test_wb_10329] do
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
