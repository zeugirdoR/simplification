import Lean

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

theorem mdl_exp_prod_bool {b1 b2 x y C : Nat} (q : Nat → Nat → Bool)
    (heq : b1 ^ x * b2 ^ y = C) (k1 k2 : Nat)
    (hb1 : 0 < b1) (hb2 : 0 < b2)
    (hgt1 : Nat.ble (C + 1) (b1 ^ (2 ^ k1) * 1) = true)
    (hgt2 : Nat.ble (C + 1) (1 * b2 ^ (2 ^ k2)) = true)
    (hchk : mdl_bcheck (fun a => mdl_bcheck (fun b => !(Nat.beq (b1 ^ a * b2 ^ b) C) || q a b) k2 0) k1 0 = true) :
    q x y = true := by
  have hx : x < 2 ^ k1 := Nat.lt_of_not_le fun hle =>
    Nat.not_le_of_gt (Nat.le_of_ble_eq_true hgt1) (heq ▸ Nat.mul_le_mul (Nat.pow_le_pow_right hb1 hle) (Nat.one_le_pow y b2 hb2))
  have hy : y < 2 ^ k2 := Nat.lt_of_not_le fun hle =>
    Nat.not_le_of_gt (Nat.le_of_ble_eq_true hgt2) (heq ▸ Nat.mul_le_mul (Nat.one_le_pow x b1 hb1) (Nat.pow_le_pow_right hb2 hle))
  have hb1' := mdl_bcheck_spec _ k1 0 hchk x (Nat.zero_le x) (by rw [Nat.zero_add]; exact hx)
  have hb2' := mdl_bcheck_spec (fun b => !(Nat.beq (b1 ^ x * b2 ^ b) C) || q x b) k2 0 hb1' y (Nat.zero_le y) (by rw [Nat.zero_add]; exact hy)
  rw [heq, Nat.beq_refl] at hb2'
  exact hb2'

theorem crush_amc12b_2004_p3 (x y : Nat) (h₀ : 2 ^ x * 3 ^ y = 1296) : x + y = 8 :=
  Nat.eq_of_beq_eq_true (mdl_exp_prod_bool (fun a b => Nat.beq (a + b) 8) h₀ 4 3
    (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) rfl rfl rfl)

theorem mdl_nat_mod_dvd_bool (m k : Nat) (hm : 0 < m) (hkm : m ≤ 2 ^ k) (g : Nat → Nat)
    (hcong : ∀ n, g n % m = g (n % m) % m)
    (hchk : mdl_bcheck (fun r => Nat.beq (g r % m) 0) k 0 = true) (n : Nat) : m ∣ g n := by
  rw [Nat.dvd_iff_mod_eq_zero, hcong n]
  have hlt : n % m < 2 ^ k := Nat.lt_of_lt_of_le (Nat.mod_lt n hm) hkm
  exact Nat.eq_of_beq_eq_true (mdl_bcheck_spec _ k 0 hchk (n % m) (Nat.zero_le _) (by rw [Nat.zero_add]; exact hlt))

theorem crush_div3 (n : Nat) : 3 ∣ n ^ 3 + 2 * n :=
  mdl_nat_mod_dvd_bool 3 2 (Nat.zero_lt_succ _) (Nat.le_succ _) (fun k => k ^ 3 + 2 * k)
    (fun k => by rw [Nat.add_mod, Nat.pow_mod, Nat.mul_mod, Nat.add_mod ((k % 3) ^ 3), Nat.pow_mod (k % 3), Nat.mul_mod 2 (k % 3), Nat.mod_mod])
    rfl n

theorem mdl_gcd_lcm_bool {m n g L : Nat} (q : Nat → Nat → Bool)
    (hg : Nat.gcd m n = g) (hl : Nat.lcm m n = L) (k : Nat)
    (hpos : 0 < g * L) (hbound : Nat.ble (g * L + 1) (2 ^ k) = true)
    (hchk : mdl_bcheck (fun a => !(Nat.beq (Nat.gcd a (g * L / a)) g && Nat.beq (Nat.lcm a (g * L / a)) L) || q a (g * L / a)) k 0 = true) :
    q m n = true := by
  have hprod : m * n = g * L := by have := Nat.gcd_mul_lcm m n; rw [hg, hl] at this; exact this.symm
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, Nat.zero_mul] at hprod; exact Nat.ne_of_gt hpos hprod.symm
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at hprod; exact Nat.ne_of_gt hpos hprod.symm
  have hm : m < 2 ^ k := Nat.lt_of_le_of_lt (hprod ▸ Nat.le_mul_of_pos_right m hn0) (Nat.le_of_ble_eq_true hbound)
  have hdiv : g * L / m = n := by rw [← hprod, Nat.mul_div_cancel_left n hm0]
  have hb := mdl_bcheck_spec _ k 0 hchk m (Nat.zero_le m) (by rw [Nat.zero_add]; exact hm)
  rw [hdiv, hg, hl, Nat.beq_refl, Nat.beq_refl] at hb
  exact hb

theorem crush_277 (m n : Nat) (h₀ : Nat.gcd m n = 6) (h₁ : Nat.lcm m n = 126) : 60 ≤ m + n :=
  Nat.le_of_ble_eq_true (mdl_gcd_lcm_bool (fun a b => Nat.ble 60 (a + b)) h₀ h₁ 10
    (Nat.zero_lt_succ _) rfl rfl)

theorem crush_711 (m n : Nat) (_h₀ : 0 < m ∧ 0 < n) (h₁ : Nat.gcd m n = 8) (h₂ : Nat.lcm m n = 112) : 72 ≤ m + n :=
  Nat.le_of_ble_eq_true (mdl_gcd_lcm_bool (fun a b => Nat.ble 72 (a + b)) h₁ h₂ 10
    (Nat.zero_lt_succ _) rfl rfl)

theorem crush_100 (n : Nat) (_h₀ : 0 < n) (h₁ : Nat.gcd n 40 = 10) (h₂ : Nat.lcm n 40 = 280) : n = 70 :=
  have hb := mdl_gcd_lcm_bool (fun a b => !(Nat.beq b 40) || Nat.beq a 70) h₁ h₂ 12
    (Nat.zero_lt_succ _) rfl rfl
  Nat.eq_of_beq_eq_true (by rw [Nat.beq_refl] at hb; exact hb)

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  for nm in [`mdl_bcheck_spec, `mdl_exp_prod_bool, `mdl_gcd_lcm_bool, `crush_amc12b_2004_p3, `crush_div3, `crush_277, `crush_711, `crush_100] do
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
