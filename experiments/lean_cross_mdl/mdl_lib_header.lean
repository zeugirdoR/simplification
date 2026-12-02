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

theorem mdl_bcheck_zero (p : Nat → Bool) (k : Nat) (h : mdl_bcheck p k 0 = true)
    {x : Nat} (hx : x < 2 ^ k) : p x = true :=
  mdl_bcheck_spec p k 0 h x (Nat.zero_le x) ((Nat.zero_add (2 ^ k)).symm ▸ hx)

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
    rw [Nat.zero_add m, hb0, hb1, hb2, hb3] at hs
    exact hs.symm
  have h_per_step : ∀ k, g (k + p) = g k ∧ g (k + 1 + p) = g (k + 1) ∧ g (k + 2 + p) = g (k + 2) ∧ g (k + 3 + p) = g (k + 3) := by
    intro k; induction k with
    | zero =>
      have e1 : 1 + p = p + 1 := Nat.add_comm 1 p
      have e2 : 2 + p = p + 2 := Nat.add_comm 2 p
      have e3 : 3 + p = p + 3 := Nat.add_comm 3 p
      rw [Nat.zero_add, e1, e2, e3]
      exact ⟨(h_eq p).trans (hp0.trans hb0.symm), (h_eq (p + 1)).trans (hp1.trans hb1.symm),
             (h_eq (p + 2)).trans (hp2.trans hb2.symm), (h_eq (p + 3)).trans (hp3.trans hb3.symm)⟩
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
    intro q; induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have heq : r + p * (q + 1) = (r + p * q) + p := by grind
      rw [heq, (h_per_step (r + p * q)).1, ih r]
  intro n
  have hdiv := Nat.mod_add_div n p
  conv => lhs; rw [← hdiv]
  rw [h_mul (n / p) (n % p), h_eq (n % p)]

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
  exact mdl_bcheck_zero _ k hchk (Nat.lt_of_lt_of_le (Nat.mod_lt n hm) hkm)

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
    (q : Int → Int → Bool)
    (hchk : mdl_bcheck (fun r => q (r : Int) (mdl_poly_int cs (r : Int) % (m : Int))) k 0 = true)
    (x v : Int) (hv : v = mdl_poly_int cs x) : q (x % (m : Int)) (v % (m : Int)) = true := by
  rw [hv, mdl_poly_int_mod]
  obtain ⟨hcast, hltm⟩ := mdl_int_mod_range x m hm
  rw [hcast]
  exact mdl_bcheck_zero _ k hchk (Nat.lt_of_lt_of_le hltm hkm)

theorem mdl_pow_ge_linear (b n : Nat) (hb : 2 ≤ b) : (b - 1) * n + 1 ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
    have h1 : (b - 1) * k * 1 ≤ (b - 1) * k * b := Nat.mul_le_mul_left _ (by omega)
    have h2 : ((b - 1) * k + 1) * b ≤ b ^ k * b := Nat.mul_le_mul_right b ih
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
