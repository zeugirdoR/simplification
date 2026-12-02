import compat_prelude

set_option linter.unusedVariables false

-- ============================================================================
-- CROSS-THEOREM MDL LIBRARY PROTOTYPE (0 sorryAx!)
-- ============================================================================

-- L1: Logarithmic-depth Boolean range reflection [lo, lo + 2^k)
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

-- L2: Univariate Horner Polynomial Modular Reflection (`Nat` & `Int`)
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

theorem mdl_poly_nat_dvd (cs : List Nat) (m k : Nat) (hm : 0 < m) (hkm : m ≤ 2 ^ k)
    (hchk : mdl_bcheck (fun r => Nat.beq (mdl_poly_nat cs r % m) 0) k 0 = true)
    (n v : Nat) (hv : v = mdl_poly_nat cs n) : m ∣ v := by
  rw [hv, Nat.dvd_iff_mod_eq_zero, mdl_poly_nat_mod]
  have hlt : n % m < 2 ^ k := Nat.lt_of_lt_of_le (Nat.mod_lt n hm) hkm
  exact Nat.eq_of_beq_eq_true (mdl_bcheck_spec _ k 0 hchk (n % m) (Nat.zero_le _) (by rw [Nat.zero_add]; exact hlt))

def mdl_poly_int : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * mdl_poly_int cs x

theorem mdl_poly_int_mod (cs : List Int) (x m : Int) :
    mdl_poly_int cs x % m = mdl_poly_int cs (x % m) % m := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    dsimp [mdl_poly_int]
    rw [Int.add_emod, Int.mul_emod, ih]
    conv => rhs; rw [Int.add_emod, Int.mul_emod, Int.emod_emod]

theorem mdl_int_mod_range (x : Int) (m : Nat) (hm : 0 < m) :
    x % (m : Int) = ↑((x % (m : Int)).toNat) ∧ (x % (m : Int)).toNat < m := by
  have h0 : 0 ≤ x % (m : Int) := Int.emod_nonneg x (by omega)
  have h1 : x % (m : Int) < (m : Int) := Int.emod_lt_of_pos x (by omega)
  omega

theorem mdl_poly_int_mod_pred (cs : List Int) (m k : Nat) (hm : 0 < m) (hkm : m ≤ 2 ^ k)
    (q : Int → Bool)
    (hchk : mdl_bcheck (fun r => q (mdl_poly_int cs (r : Int) % (m : Int))) k 0 = true)
    (x v : Int) (hv : v = mdl_poly_int cs x) : q (v % (m : Int)) = true := by
  rw [hv, mdl_poly_int_mod]
  obtain ⟨hcast, hltm⟩ := mdl_int_mod_range x m hm
  rw [hcast]
  have hlt : (x % (m : Int)).toNat < 2 ^ k := Nat.lt_of_lt_of_le hltm hkm
  exact mdl_bcheck_spec _ k 0 hchk (x % (m : Int)).toNat (Nat.zero_le _) (by rw [Nat.zero_add]; exact hlt)

-- L3: Polymorphic Order-<=4 Tail-Recursive Sequence & Pisano Periodicity
def mdl_iter4 {α : Type} (step : α → α → α → α → α) : Nat → α → α → α → α → α
  | 0, a, _, _, _ => a
  | n + 1, a, b, c, d => mdl_iter4 step n b c d (step a b c d)

theorem mdl_iter4_shift {α : Type} (g : Nat → α) (step : α → α → α → α → α)
    (hrec : ∀ k, g (k + 4) = step (g k) (g (k + 1)) (g (k + 2)) (g (k + 3))) :
    ∀ n k, mdl_iter4 step n (g k) (g (k + 1)) (g (k + 2)) (g (k + 3)) = g (k + n)
  | 0, k => by rw [Nat.add_zero]; rfl
  | n + 1, k => by
    dsimp [mdl_iter4]
    rw [← hrec k]
    have ih := mdl_iter4_shift g step hrec n (k + 1)
    have h1 : k + 1 + 1 = k + 2 := rfl
    have h2 : k + 1 + 2 = k + 3 := rfl
    have h3 : k + 1 + 3 = k + 4 := rfl
    have h4 : k + 1 + n = k + (n + 1) := by omega
    rw [h1, h2, h3, h4] at ih
    exact ih

theorem mdl_iter4_periodic {α : Type} (g : Nat → α) (step : α → α → α → α → α)
    (v0 v1 v2 v3 : α) (p : Nat) (hp : 0 < p)
    (hb0 : g 0 = v0) (hb1 : g 1 = v1) (hb2 : g 2 = v2) (hb3 : g 3 = v3)
    (hrec : ∀ k, g (k + 4) = step (g k) (g (k + 1)) (g (k + 2)) (g (k + 3)))
    (hp0 : mdl_iter4 step p v0 v1 v2 v3 = v0)
    (hp1 : mdl_iter4 step (p + 1) v0 v1 v2 v3 = v1)
    (hp2 : mdl_iter4 step (p + 2) v0 v1 v2 v3 = v2)
    (hp3 : mdl_iter4 step (p + 3) v0 v1 v2 v3 = v3) :
    ∀ n, g n = mdl_iter4 step (n % p) v0 v1 v2 v3 := by
  have h_eq : ∀ m, g m = mdl_iter4 step m v0 v1 v2 v3 := fun m => by
    have hs := mdl_iter4_shift g step hrec m 0
    rw [Nat.zero_add, hb0, hb1, hb2, hb3] at hs
    exact hs.symm
  have h_per_step : ∀ k, g (k + p) = g k ∧ g (k + 1 + p) = g (k + 1) ∧ g (k + 2 + p) = g (k + 2) ∧ g (k + 3 + p) = g (k + 3) := by
    intro k
    induction k with
    | zero =>
      have e1 : 1 + p = p + 1 := Nat.add_comm 1 p
      have e2 : 2 + p = p + 2 := Nat.add_comm 2 p
      have e3 : 3 + p = p + 3 := Nat.add_comm 3 p
      rw [Nat.zero_add, e1, e2, e3]
      exact ⟨(h_eq p).trans (hp0.trans hb0.symm),
             (h_eq (p + 1)).trans (hp1.trans hb1.symm),
             (h_eq (p + 2)).trans (hp2.trans hb2.symm),
             (h_eq (p + 3)).trans (hp3.trans hb3.symm)⟩
    | succ k ih =>
      rcases ih with ⟨i0, i1, i2, i3⟩
      have s2 : k + 1 + 1 + p = k + 2 + p := by omega
      have s3 : k + 1 + 2 + p = k + 3 + p := by omega
      have s4 : k + 1 + 3 + p = (k + p) + 4 := by omega
      have s5 : k + p + 1 = k + 1 + p := by omega
      have s6 : k + p + 2 = k + 2 + p := by omega
      have s7 : k + p + 3 = k + 3 + p := by omega
      refine ⟨i1, s2 ▸ i2, s3 ▸ i3, ?_⟩
      rw [s4, hrec (k + p), s5, s6, s7, i0, i1, i2, i3, ← hrec k]
  have h_mul : ∀ q r, g (r + p * q) = g r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have heq : r + p * (q + 1) = (r + p * q) + p := by grind
      rw [heq, (h_per_step (r + p * q)).1, ih r]
  intro n
  have hdiv := Nat.mod_add_div n p
  conv => lhs; rw [← hdiv]
  rw [h_mul (n / p) (n % p), h_eq (n % p)]

-- 1. mathd_numbertheory_405 (was 140 LoC, 2,091,061,051,708 kernel tree nodes!!)
theorem test_405 (a b c : Nat) (t : Nat → Nat) (h₀ : t 0 = 0) (h₁ : t 1 = 1)
    (h₂ : ∀ n > 1, t n = t (n - 2) + t (n - 1)) (h₃ : a ≡ 5 [MOD 16]) (h₄ : b ≡ 10 [MOD 16])
    (h₅ : c ≡ 15 [MOD 16]) : (t a + t b + t c) % 7 = 5 := by
  have hp := mdl_iter4_periodic (fun k => t k % 7) (fun _ _ x y => (x + y) % 7) 0 1 1 2 16 (Nat.zero_lt_succ _)
    (by simp [h₀]) (by simp [h₁]) (by rw [h₂ 2 (by decide)]; simp [h₀, h₁])
    (by rw [h₂ 3 (by decide), h₂ 2 (by decide)]; simp [h₀, h₁])
    (fun k => by rw [h₂ (k + 4) (by omega)]; exact Nat.add_mod (t (k + 2)) (t (k + 3)) 7)
    rfl rfl rfl rfl
  have ha := hp a; have hb := hp b; have hc := hp c
  rw [Nat.modEq_iff.mp h₃] at ha; rw [Nat.modEq_iff.mp h₄] at hb; rw [Nat.modEq_iff.mp h₅] at hc
  dsimp [mdl_iter4] at ha hb hc; omega

-- 2. amc12a_2021_p8 (was 278 LoC, 141,640 kernel tree nodes!)
theorem test_p8 (d : Nat → Nat) (h₀ : d 0 = 0) (h₁ : d 1 = 0) (h₂ : d 2 = 1)
    (h₃ : ∀ n ≥ 3, d n = d (n - 1) + d (n - 3)) : Even (d 2021) ∧ Odd (d 2022) ∧ Even (d 2023) := by
  have hp := mdl_iter4_periodic (fun k => d k % 2) (fun _ a _ c => (c + a) % 2) 0 0 1 1 7 (Nat.zero_lt_succ _)
    (by simp [h₀]) (by simp [h₁]) (by simp [h₂]) (by rw [h₃ 3 (by decide)]; simp [h₀, h₂])
    (fun k => by rw [h₃ (k + 4) (by omega)]; exact Nat.add_mod (d (k + 3)) (d (k + 1)) 2)
    rfl rfl rfl rfl
  simp only [Nat.even_iff, Nat.odd_iff, hp 2021, hp 2022, hp 2023]; decide

-- 3. mathd_numbertheory_483 (was 136 LoC, 26,592 kernel tree nodes!)
theorem test_483 (a : Nat → Nat) (h₀ : a 1 = 1) (h₁ : a 2 = 1)
    (h₂ : ∀ n, a (n + 2) = a (n + 1) + a n) : a 100 % 4 = 3 := by
  have hp := mdl_iter4_periodic (fun k => a (k + 1) % 4) (fun _ _ x y => (y + x) % 4) 1 1 2 3 6 (Nat.zero_lt_succ _)
    (by simp [h₀]) (by simp [h₁]) (by rw [h₂ 1]; simp [h₀, h₁]) (by rw [h₂ 2, h₂ 1]; simp [h₀, h₁])
    (fun k => by rw [h₂ (k + 3)]; exact Nat.add_mod (a (k + 4)) (a (k + 3)) 4)
    rfl rfl rfl rfl 99
  exact hp

-- 4. aimeII_2001_p3 (was 71 LoC, 662,891 kernel tree nodes!)
theorem test_aime2001 (x : Nat → Int) (h₀ : x 1 = 211) (h₂ : x 2 = 375) (h₃ : x 3 = 420)
    (h₄ : x 4 = 523) (h₆ : ∀ n ≥ 5, x n = x (n - 1) - x (n - 2) + x (n - 3) - x (n - 4)) :
    x 531 + x 753 + x 975 = 898 := by
  have hp := mdl_iter4_periodic (fun k => x (k + 1)) (fun a b c d => d - c + b - a) 211 375 420 523 10 (Nat.zero_lt_succ _)
    h₀ h₂ h₃ h₄ (fun k => h₆ (k + 5) (by omega)) rfl rfl rfl rfl
  have v1 := hp 530; have v2 := hp 752; have v3 := hp 974
  dsimp [mdl_iter4] at v1 v2 v3; omega

-- 5. induction_divisibility_3divnto3m2n (was 26 LoC, 19,947 kernel tree nodes!)
theorem test_div3 (n : Nat) : 3 ∣ n ^ 3 + 2 * n :=
  mdl_poly_nat_dvd [0, 2, 0, 1] 3 2 (Nat.zero_lt_succ _) (Nat.le_succ _) rfl n (n ^ 3 + 2 * n) (by dsimp [mdl_poly_nat]; grind)

-- 6. numbertheory_sqmod4in01d (was 35 LoC, 37,183 kernel tree nodes!)
theorem test_sqmod4 (a : Int) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 :=
  of_decide_eq_true (mdl_poly_int_mod_pred [0, 0, 1] 4 2 (Nat.zero_lt_succ _) (Nat.le_refl _)
    (fun r => decide (r = 0 ∨ r = 1)) rfl a (a ^ 2) (by dsimp [mdl_poly_int]; grind))

-- 7. numbertheory_sqmod3in01d (was 31 LoC, 21,800 kernel tree nodes!)
theorem test_sqmod3 (a : Int) : a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1 :=
  of_decide_eq_true (mdl_poly_int_mod_pred [0, 0, 1] 3 2 (Nat.zero_lt_succ _) (Nat.le_succ _)
    (fun r => decide (r = 0 ∨ r = 1)) rfl a (a ^ 2) (by dsimp [mdl_poly_int]; grind))

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  for nm in [`mdl_bcheck_spec, `mdl_iter4_periodic, `mdl_poly_nat_dvd, `mdl_poly_int_mod_pred,
             `test_405, `test_p8, `test_483, `test_aime2001, `test_div3, `test_sqmod4, `test_sqmod3] do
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
