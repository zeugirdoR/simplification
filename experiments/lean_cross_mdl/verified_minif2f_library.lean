-- ============================================================================
-- Unified Cross-Theorem Rissanen Two-Part MDL Library + 60 Published LLM Proofs
-- Verified in Lean 4.36.0 C++ Kernel (`0` `sorryAx`)
-- ============================================================================

import Lean

set_option linter.unusedVariables false

-- 0. Polymorphic Basic Algebraic Lemmas (`Nat` & `Int`) for Mathlib-style `simp`/`rw`
class BasicAlg (α : Type) [Add α] [Mul α] [Pow α Nat] [OfNat α 0] [OfNat α 1] [OfNat α 2] where
  pow_zero : ∀ a : α, a ^ 0 = 1
  pow_one : ∀ a : α, a ^ 1 = a
  pow_two : ∀ a : α, a ^ 2 = a * a
  pow_succ : ∀ (a : α) (n : Nat), a ^ (n + 1) = a ^ n * a
  pow_add : ∀ (a : α) (m n : Nat), a ^ (m + n) = a ^ m * a ^ n
  pow_mul : ∀ (a : α) (m n : Nat), a ^ (m * n) = (a ^ m) ^ n
  mul_comm : ∀ a b : α, a * b = b * a
  mul_assoc : ∀ a b c : α, a * b * c = a * (b * c)
  mul_left_comm : ∀ a b c : α, a * (b * c) = b * (a * c)
  add_comm : ∀ a b : α, a + b = b + a
  add_assoc : ∀ a b c : α, a + b + c = a + (b + c)
  add_left_comm : ∀ a b c : α, a + (b + c) = b + (a + c)
  zero_add : ∀ a : α, 0 + a = a
  add_zero : ∀ a : α, a + 0 = a
  one_mul : ∀ a : α, 1 * a = a
  mul_one : ∀ a : α, a * 1 = a
  zero_mul : ∀ a : α, 0 * a = 0
  mul_zero : ∀ a : α, a * 0 = 0
  mul_add : ∀ a b c : α, a * (b + c) = a * b + a * c
  add_mul : ∀ a b c : α, (a + b) * c = a * c + b * c

instance : BasicAlg Nat where
  pow_zero := Nat.pow_zero
  pow_one := Nat.pow_one
  pow_two := fun a => by grind
  pow_succ := Nat.pow_succ
  pow_add := Nat.pow_add
  pow_mul := Nat.pow_mul
  mul_comm := Nat.mul_comm
  mul_assoc := Nat.mul_assoc
  mul_left_comm := Nat.mul_left_comm
  add_comm := Nat.add_comm
  add_assoc := Nat.add_assoc
  add_left_comm := Nat.add_left_comm
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero
  mul_add := Nat.mul_add
  add_mul := Nat.add_mul

theorem Int.pow_add_lem (a : Int) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

instance : BasicAlg Int where
  pow_zero := Int.pow_zero
  pow_one := fun a => by grind
  pow_two := fun a => by grind
  pow_succ := Int.pow_succ
  pow_add := Int.pow_add_lem
  pow_mul := fun a m n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, Int.pow_succ, ← ih, Int.pow_add_lem]
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  mul_left_comm := Int.mul_left_comm
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  add_left_comm := Int.add_left_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  mul_add := Int.mul_add
  add_mul := Int.add_mul

export BasicAlg (pow_zero pow_one pow_two pow_succ pow_add pow_mul
  mul_comm mul_assoc mul_left_comm add_comm add_assoc add_left_comm
  zero_add add_zero one_mul mul_one zero_mul mul_zero mul_add add_mul)

-- 1. Constructive Parity (`Even` / `Odd`) matching Mathlib on both `Nat` and `Int`
def Even {α : Type} [Add α] (a : α) : Prop := ∃ k : α, a = k + k
def Odd {α : Type} [Add α] [Mul α] [OfNat α 1] [OfNat α 2] (a : α) : Prop := ∃ k : α, a = 2 * k + 1

@[simp, grind =] theorem Nat.even_iff {n : Nat} : Even n ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨k, rfl⟩; omega
  · intro h; exact ⟨n / 2, by omega⟩

@[simp, grind =] theorem Nat.odd_iff {n : Nat} : Odd n ↔ n % 2 = 1 := by
  constructor
  · rintro ⟨k, rfl⟩; omega
  · intro h; exact ⟨n / 2, by omega⟩

@[simp, grind =] theorem Int.even_iff {n : Int} : Even n ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨k, rfl⟩; omega
  · intro h; exact ⟨n / 2, by omega⟩

@[simp, grind =] theorem Int.odd_iff {n : Int} : Odd n ↔ n % 2 = 1 := by
  constructor
  · rintro ⟨k, rfl⟩; omega
  · intro h; exact ⟨(n - 1) / 2, by omega⟩

theorem even_iff_two_dvd {n : Nat} : Even n ↔ 2 ∣ n := by
  rw [Nat.even_iff, Nat.dvd_iff_mod_eq_zero]

theorem Int.even_iff_two_dvd {n : Int} : Even n ↔ 2 ∣ n := by
  rw [Int.even_iff, Int.dvd_iff_emod_eq_zero]

theorem Nat.not_even_iff_odd {n : Nat} : ¬Even n ↔ Odd n := by
  rw [Nat.even_iff, Nat.odd_iff]; omega

theorem Nat.odd_iff_not_even {n : Nat} : Odd n ↔ ¬Even n :=
  Nat.not_even_iff_odd.symm

theorem mod_two_eq_zero_or_one (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by omega

instance (n : Nat) : Decidable (Even n) := decidable_of_iff (n % 2 = 0) Nat.even_iff.symm
instance (n : Nat) : Decidable (Odd n) := decidable_of_iff (n % 2 = 1) Nat.odd_iff.symm
instance (n : Int) : Decidable (Even n) := decidable_of_iff (n % 2 = 0) Int.even_iff.symm
instance (n : Int) : Decidable (Odd n) := decidable_of_iff (n % 2 = 1) Int.odd_iff.symm

-- 2. Constructive Modular Equivalence (`Nat.ModEq`, `Int.ModEq`)
def Nat.ModEq (m a b : Nat) : Prop := a % m = b % m
def Int.ModEq (m a b : Int) : Prop := a % m = b % m

notation:50 a " ≡ " b " [MOD " m "]" => Nat.ModEq m a b
notation:50 a " ≡ " b " [ZMOD " m "]" => Int.ModEq m a b

instance (m a b : Nat) : Decidable (Nat.ModEq m a b) := inferInstanceAs (Decidable (a % m = b % m))
instance (m a b : Int) : Decidable (Int.ModEq m a b) := inferInstanceAs (Decidable (a % m = b % m))

@[simp] theorem Nat.modEq_iff {m a b : Nat} : (a ≡ b [MOD m]) ↔ a % m = b % m := Iff.rfl
@[simp] theorem Int.modEq_iff {m a b : Int} : (a ≡ b [ZMOD m]) ↔ a % m = b % m := Iff.rfl

theorem Int.pow_emod (a : Int) (b : Nat) (n : Int) : a ^ b % n = (a % n) ^ b % n := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ih]
    conv => rhs; rw [Int.mul_emod, Int.emod_emod]

theorem Nat.ModEq.pow {m a b : Nat} (n : Nat) (h : a ≡ b [MOD m]) : a ^ n ≡ b ^ n [MOD m] := by
  simp only [Nat.ModEq] at *
  rw [Nat.pow_mod, h, ← Nat.pow_mod]

theorem Int.ModEq.pow {m a b : Int} (n : Nat) (h : a ≡ b [ZMOD m]) : a ^ n ≡ b ^ n [ZMOD m] := by
  simp only [Int.ModEq] at *
  rw [Int.pow_emod, h, ← Int.pow_emod]

-- 3. Constructive Factorials, Binomial Coefficients & Primality (bounded decidable)
def Nat.factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * Nat.factorial n

@[simp] theorem Nat.factorial_zero : Nat.factorial 0 = 1 := rfl
@[simp] theorem Nat.factorial_succ (n : Nat) : Nat.factorial (n + 1) = (n + 1) * Nat.factorial n := rfl

def Nat.choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => Nat.choose n k + Nat.choose n (k + 1)

@[simp] theorem Nat.choose_zero_right (n : Nat) : Nat.choose n 0 = 1 := by cases n <;> rfl
@[simp] theorem Nat.choose_zero_succ (k : Nat) : Nat.choose 0 (k + 1) = 0 := rfl
theorem Nat.choose_succ_succ (n k : Nat) : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) := rfl

theorem Nat.choose_one_right (n : Nat) : Nat.choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.choose_succ_succ, ih, Nat.choose_zero_right]; omega

theorem Nat.choose_two_right (n : Nat) : Nat.choose n 2 = n * (n - 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      rw [Nat.choose_succ_succ, ih, Nat.choose_one_right]
      have h_even : (m + 1) * m % 2 = 0 := by
        have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases hm with h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]
      have h2 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by grind
      simp only [Nat.add_sub_cancel]
      rw [h2]
      omega

def Nat.Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Fin p, 2 ≤ d.val → ¬(d.val ∣ p)
instance (p : Nat) : Decidable (Nat.Prime p) := inferInstanceAs (Decidable (2 ≤ p ∧ ∀ d : Fin p, 2 ≤ d.val → ¬(d.val ∣ p)))

-- 4. Constructive Finset (range, Icc, filter, sum, prod, card)
abbrev Finset (α : Type) := List α

namespace Finset
def range : Nat → Finset Nat
  | 0 => []
  | n + 1 => range n ++ [n]

def Icc (a b : Nat) : Finset Nat :=
  if a ≤ b then (List.range (b + 1 - a)).map (fun i => a + i) else []

def filter {α : Type} (p : α → Prop) [DecidablePred p] (s : Finset α) : Finset α :=
  List.filter (fun x => decide (p x)) s

def sum {α β : Type} [Add β] [OfNat β 0] (s : Finset α) (f : α → β) : β :=
  s.foldl (fun acc x => acc + f x) 0

def prod {α β : Type} [Mul β] [OfNat β 1] (s : Finset α) (f : α → β) : β :=
  s.foldl (fun acc x => acc * f x) 1

def card {α : Type} (s : Finset α) : Nat := s.length

@[simp] theorem sum_range_zero {β : Type} [Add β] [OfNat β 0] (f : Nat → β) :
    sum (range 0) f = 0 := rfl

@[simp] theorem sum_range_succ {β : Type} [Add β] [OfNat β 0] (f : Nat → β) (n : Nat) :
    sum (range (n + 1)) f = sum (range n) f + f n := by
  simp [sum, range, List.foldl_append]

theorem sum_range_id (n : Nat) : sum (range n) (fun k => k) = n * (n - 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ih]
    cases n with
    | zero => rfl
    | succ m =>
      have h_even : (m + 1) * m % 2 = 0 := by
        have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases hm with h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]
      have h2 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by grind
      simp only [Nat.add_sub_cancel]
      rw [h2]
      omega
end Finset

syntax (name := bigSumIn) "∑ " ident " in " term ", " term : term
macro_rules | `(∑ $x:ident in $s:term, $body:term) => `(Finset.sum $s (fun $x => $body))

syntax (name := bigSumMem) "∑ " ident " ∈ " term ", " term : term
macro_rules | `(∑ $x:ident ∈ $s:term, $body:term) => `(Finset.sum $s (fun $x => $body))

syntax (name := bigProdIn) "∏ " ident " in " term ", " term : term
macro_rules | `(∏ $x:ident in $s:term, $body:term) => `(Finset.prod $s (fun $x => $body))

-- 5. Constructive Tactic Compatibility Layer (0 sorryAx!)
macro "norm_num" : tactic => `(tactic| first | omega | grind | simp_all | decide)
macro "norm_num" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| first | (simp [$ts,*] <;> try omega <;> try grind <;> try decide) | omega | grind | decide)
macro "norm_num" "at" h:ident* : tactic => `(tactic| first | (try simp at $h* <;> try omega) | grind | simp_all)
macro "norm_num" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" "at" h:ident* : tactic => `(tactic| first | (try simp [$ts,*] at $h* <;> try omega) | grind | simp_all)
macro "norm_num" "at" h:ident* "⊢" : tactic => `(tactic| first | (try simp at $h* ⊢ <;> try omega <;> try grind) | omega | grind | simp_all)
macro "norm_num" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" "at" h:ident* "⊢" : tactic => `(tactic| first | (try simp [$ts,*] at $h* ⊢ <;> try omega <;> try grind) | omega | grind | simp_all)
macro "norm_num" "at" "*" : tactic => `(tactic| first | (try simp_all <;> try omega <;> try grind) | omega | grind)
macro "norm_num" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" "at" "*" : tactic => `(tactic| first | (try simp_all [$ts,*] <;> try omega <;> try grind) | omega | grind)
macro "linarith" : tactic => `(tactic| first | omega | grind | simp_all)
macro "linarith" "[" ts:Lean.Parser.Tactic.grindParam,* "]" : tactic => `(tactic| first | omega | grind [$ts,*] | grind)
macro "nlinarith" : tactic => `(tactic| first | grind | omega | simp_all)
macro "nlinarith" "[" ts:Lean.Parser.Tactic.grindParam,* "]" : tactic => `(tactic| first | grind [$ts,*] | omega | grind)
macro "ring" : tactic => `(tactic| first | grind | omega)
macro "ring_nf" : tactic => `(tactic| first | grind | try simp)
macro "ring_nf" "at" h:ident* : tactic => `(tactic| try simp at $h*)
macro "ring_nf" "at" h:ident* "⊢" : tactic => `(tactic| first | grind | try simp at $h* ⊢)
macro "ring_nf" "at" "*" : tactic => `(tactic| first | grind | try simp_all)
macro "positivity" : tactic => `(tactic| first | omega | grind | decide)
macro "aesop" : tactic => `(tactic| first | omega | grind | (simp_all <;> try omega <;> try grind) | decide)
macro "by_contra" h:ident : tactic => `(tactic| refine Classical.byContradiction (fun $h => ?_))
macro "by_contra" : tactic => `(tactic| refine Classical.byContradiction (fun _h_contra => ?_))
macro "by_contra!" h:ident : tactic => `(tactic| refine Classical.byContradiction (fun $h => ?_))
macro "use" e:term : tactic => `(tactic| refine Exists.intro $e ?_)
macro "subst_vars" : tactic => `(tactic| try subst_eqs)
macro "norm_cast" : tactic => `(tactic| first | omega | grind | try simp)
macro "norm_cast" "at" h:ident* : tactic => `(tactic| try simp at $h*)
macro "norm_cast" "at" h:ident* "⊢" : tactic => `(tactic| try simp at $h* ⊢)
macro "exact_mod_cast" e:term : tactic => `(tactic| first | exact $e | ( have _emc := $e; omega ) | ( have _emc := $e; grind ))
macro "push_neg" : tactic => `(tactic| try simp only [Classical.not_forall, not_exists, Classical.not_imp, not_and, not_or, Nat.not_lt, Nat.not_le, Int.not_lt, Int.not_le])
macro "push_neg" "at" h:ident* : tactic => `(tactic| try simp only [Classical.not_forall, not_exists, Classical.not_imp, not_and, not_or, Nat.not_lt, Nat.not_le, Int.not_lt, Int.not_le] at $h*)

-- Mathlib `cases'` compatibility elaborator (`Or`, `And`, `Exists`, `Nat`, etc.)
open Lean Meta Elab Tactic in
elab "cases'" e:term "with" ids:ident* : tactic => withMainContext do
  let expr ← elabTerm e none
  let ty ← whnf (← inferType expr)
  let idArr := ids
  if ty.isAppOf ``Or then
    let i0 := if h : 0 < idArr.size then idArr[0] else mkIdent `_h0
    let i1 := if h : 1 < idArr.size then idArr[1] else mkIdent `_h1
    evalTactic (← `(tactic| rcases ($e) with $i0 | $i1))
  else if ty.isAppOf ``Nat then
    let i0 := if h : 0 < idArr.size then idArr[0] else mkIdent `_n
    evalTactic (← `(tactic| rcases ($e) with _ | $i0))
  else if idArr.size == 1 then
    let i0 := idArr[0]!
    evalTactic (← `(tactic| rcases ($e) with $i0))
  else if idArr.size == 2 then
    let i0 := idArr[0]!
    let i1 := idArr[1]!
    evalTactic (← `(tactic| rcases ($e) with ⟨$i0, $i1⟩))
  else if idArr.size == 3 then
    let i0 := idArr[0]!
    let i1 := idArr[1]!
    let i2 := idArr[2]!
    evalTactic (← `(tactic| rcases ($e) with ⟨$i0, $i1, $i2⟩))
  else
    evalTactic (← `(tactic| cases ($e)))

-- Constructive `interval_cases` tactic via `omega` bound discovery + finite disjunction split
open Lean Meta Elab Tactic in
elab "interval_cases" t:term : tactic => withMainContext do
  let e ← elabTerm t none
  let ty ← inferType e
  let isInt ← isDefEq ty (mkConst ``Int)
  let mkLitTerm (k : Int) : TacticM Term := do
    if isInt then
      if k ≥ 0 then
        let nLit := Syntax.mkNumLit (toString k.toNat)
        `(( $nLit : Int ))
      else
        let nLit := Syntax.mkNumLit (toString (-k).toNat)
        `(( -($nLit : Int) ))
    else
      let nLit := Syntax.mkNumLit (toString k.toNat)
      `(( $nLit : Nat ))
  let canProve (stx : Syntax) : TacticM Bool := do
    let s ← saveState
    try
      evalTactic stx
      let gs ← getUnsolvedGoals
      restoreState s
      return gs.isEmpty
    catch _ =>
      restoreState s
      return false
  let minLo : Int := if isInt then -64 else 0
  let mut lo : Int := minLo
  let mut loFound := false
  let minTerm ← mkLitTerm minLo
  if ← canProve (← `(tactic| have : $minTerm ≤ $t := by omega)) then
    loFound := true
    let mut l := minLo
    let mut r : Int := 5000
    while l < r do
      let mid := (l + r + 1) / 2
      let mTerm ← mkLitTerm mid
      if ← canProve (← `(tactic| have : $mTerm ≤ $t := by omega)) then
        l := mid
      else
        r := mid - 1
    lo := l
  if !loFound then
    throwError "interval_cases: could not establish lower bound via omega"
  let maxHi := lo + 160
  let maxTerm ← mkLitTerm maxHi
  if !(← canProve (← `(tactic| have : $t ≤ $maxTerm := by omega))) then
    throwError "interval_cases: range exceeds 160 or no upper bound via omega"
  let mut l2 := lo
  let mut r2 := maxHi
  while l2 < r2 do
    let mid := (l2 + r2) / 2
    let mTerm ← mkLitTerm mid
    if ← canProve (← `(tactic| have : $t ≤ $mTerm := by omega)) then
      r2 := mid
    else
      l2 := mid + 1
  let hi := l2
  if hi < lo then
    evalTactic (← `(tactic| omega))
  else
    let mut k := hi
    let lastLit ← mkLitTerm hi
    let mut disj : Term ← `($t = $lastLit)
    while k > lo do
      k := k - 1
      let kLit ← mkLitTerm k
      disj ← `($t = $kLit ∨ $disj)
    let hName := mkIdent `_h_ic
    evalTactic (← `(tactic| have $hName : $disj := by omega))
    let count := (hi - lo).toNat
    for _ in [0:count] do
      evalTactic (← `(tactic| refine Or.elim $hName (fun $hName => ?_) (fun $hName => ?_)))
      if t.raw.isIdent then
        evalTactic (← `(tactic| (try subst $hName)))
      evalTactic (← `(tactic| rotate_left))
    if t.raw.isIdent then
      evalTactic (← `(tactic| (try subst $hName)))

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

-- ============================================================================
-- PART I: INVENTED CROSS-THEOREM RISSANEN TWO-PART MDL LIBRARY
-- ============================================================================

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

-- ============================================================================
-- PART II: 60 COMPRESSED PUBLISHED LLM COMPETITION PROOFS (`Proof_i | Library`)
-- Sources: DeepSeek-Prover-V2 (miniF2F), Goedel-Workbook, DeepSeek-Prover-V1
-- ============================================================================

theorem aime_1984_p7 (f : Int → Int) (h₀ : ∀ n, 1000 ≤ n → f n = n - 3)
    (h₁ : ∀ n, n < 1000 → f n = f (f (n + 5))) : f 84 = 997 := by
  have hper : ∀ m : Nat, f (999 - (m : Int)) = 998 - ((m % 2 : Nat) : Int) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases hm : m < 5
      · rcases m with _ | _ | _ | _ | _ | _
        · have a := h₁ 999 (by omega); have b := h₀ 1004 (by omega); have c := h₀ 1001 (by omega); grind
        · have a := h₁ 998 (by omega); have b := h₀ 1003 (by omega); have c := h₀ 1000 (by omega); grind
        · have i_0 := ih 0 (by omega); have a := h₁ 997 (by omega); have b := h₀ 1002 (by omega); grind
        · have i_1 := ih 1 (by omega); have a := h₁ 996 (by omega); have b := h₀ 1001 (by omega); grind
        · have i_2 := ih 2 (by omega); have a := h₁ 995 (by omega); have b := h₀ 1000 (by omega); grind
        · omega
      · have hr := h₁ (999 - (m : Int)) (by omega)
        have id := ih (m - 5) (by omega)
        by_cases hp : m % 2 = 0
        · have i2 := ih 2 (by omega); grind
        · have i1 := ih 1 (by omega); grind
  have hf := hper 915; grind

theorem aime_1994_p3 (f : Int → Int) (h0 : ∀ x, f x + f (x - 1) = x ^ 2) (h1 : f 19 = 94) :
    f 94 % 1000 = 561 := by
  have h_base : f 20 = 306 := by
    have hb := h0 20; simp at hb; grind only
  have h_step2 : ∀ x : Int, f (x + 2) - f x = 2 * (x + 2) + (-1) := by
    intro x
    have ha := h0 (x + 2)
    have hb := h0 (x + 1)
    have he1 : x + 2 - 1 = x + 1 := by omega
    have he2 : x + 1 - 1 = x := by omega
    rw [he1] at ha; rw [he2] at hb
    grind only
  have h_closed : ∀ k : Nat, f (20 + 2 * (k : Int)) = 306 + (k : Int) * (43) + 2 * (k : Int) * ((k : Int) - 1) := by
    intro k; induction k with
    | zero => simp [h_base]
    | succ k ih =>
      have hs := h_step2 (20 + 2 * (k : Int))
      have heq : (20 : Int) + 2 * (((k + 1 : Nat) : Int)) = 20 + 2 * (k : Int) + 2 := by omega
      rw [heq]
      grind only
  have h_ans := h_closed 37
  have heq_ans : (20 : Int) + 2 * (37 : Nat) = 94 := by omega
  rw [heq_ans] at h_ans
  omega

theorem mathd_numbertheory_320 (n : Nat) (h₀ : n < 101) (h₁ : 101 ∣ 123456 - n) : n = 34 := by
  grind

theorem mathd_numbertheory_37 : Nat.lcm 9999 100001 = 90900909 := by
  rfl

theorem mathd_numbertheory_582 (n : Nat) (h₀ : 0 < n) (h₁ : 3 ∣ n) :
    (n + 4 + (n + 6) + (n + 8)) % 9 = 0 := by
  grind

theorem mathd_numbertheory_102 : 2 ^ 8 % 5 = 1 := by
  grind

theorem mathd_numbertheory_269 : (2005 ^ 2 + 2005 ^ 0 + 2005 ^ 0 + 2005 ^ 5) % 100 = 52 := by
  grind

theorem mathd_numbertheory_100 (n : Nat) (h₀ : 0 < n) (h₁ : Nat.gcd n 40 = 10)
    (h₂ : Nat.lcm n 40 = 280) : n = 70 := by
  have h_gl := Nat.gcd_mul_lcm n 40
  grind

theorem amc12a_2021_p3 (x y : Nat) (h₀ : x + y = 17402) (h₁ : 10 ∣ x) (h₂ : x / 10 = y) :
    x - y = (14238 : Int) := by
  grind

theorem mathd_numbertheory_765 (x : Int) (h₀ : x < 0) (h₁ : 24 * x % 1199 = 15) : x ≤ -449 := by
  grind

theorem mathd_numbertheory_247 (n : Nat) (h₀ : 3 * n % 11 = 2) : n % 11 = 8 := by
  grind

theorem induction_divisibility_3divnto3m2n (n : Nat) : 3 ∣ n ^ 3 + 2 * n := by
  rw [Nat.dvd_iff_mod_eq_zero]
  exact Nat.eq_of_beq_eq_true (mdl_poly_nat_mod_pred [0, 2, 0, 1] 3 2 (Nat.zero_lt_succ _) (by decide) (fun _ v => Nat.beq v 0) rfl n (n ^ 3 + 2 * n) (by dsimp [mdl_poly_nat]; grind))

theorem amc12b_2004_p3 (x y : Nat) (h₀ : 2 ^ x * 3 ^ y = 1296) : x + y = 8 := by
  have hx : x < 2 ^ 4 := Nat.lt_of_not_le fun hle => Nat.not_le_of_gt (Nat.le_of_ble_eq_true (rfl : Nat.ble (1296 + 1) (2 ^ (2 ^ 4) * 1) = true)) (h₀ ▸ Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.zero_lt_succ _) hle) (Nat.one_le_pow y 3 (Nat.zero_lt_succ _)))
  have hy : y < 2 ^ 3 := Nat.lt_of_not_le fun hle => Nat.not_le_of_gt (Nat.le_of_ble_eq_true (rfl : Nat.ble (1296 + 1) (1 * 3 ^ (2 ^ 3)) = true)) (h₀ ▸ Nat.mul_le_mul (Nat.one_le_pow x 2 (Nat.zero_lt_succ _)) (Nat.pow_le_pow_right (Nat.zero_lt_succ _) hle))
  have hb := mdl_bcheck_zero (fun b => !(Nat.beq (2 ^ x * 3 ^ b) 1296) || Nat.beq (x + b) 8) 3 (mdl_bcheck_zero (fun a => mdl_bcheck (fun b => !(Nat.beq (2 ^ a * 3 ^ b) 1296) || Nat.beq (a + b) 8) 3 0) 4 rfl hx) hy
  rw [h₀, Nat.beq_refl] at hb; exact Nat.eq_of_beq_eq_true hb

theorem mathd_numbertheory_1124 (n : Nat) (h₀ : n ≤ 9) (h₁ : 18 ∣ 374 * 10 + n) : n = 4 := by
  grind

theorem mathd_numbertheory_640 : (91145 + 91146 + 91147 + 91148) % 4 = 2 := by
  grind

theorem mathd_algebra_125 (x y : Nat) (h₀ : 0 < x ∧ 0 < y) (h₁ : 5 * x = y)
    (h₂ : x - (3 : Int) + (y - (3 : Int)) = 30) : x = 6 := by
  grind

theorem mathd_numbertheory_207 : 8 * 9 ^ 2 + 5 * 9 + 2 = 695 := by
  grind

theorem mathd_algebra_15 (s : Nat → Nat → Nat)
    (h₀ : ∀ a b, 0 < a ∧ 0 < b → s a b = a ^ (b : Nat) + b ^ (a : Nat)) : s 2 6 = 100 := by
  grind

theorem mathd_numbertheory_235 : (29 * 79 + 31 * 81) % 10 = 2 := by
  grind

theorem mathd_numbertheory_961 : 2003 % 11 = 1 := by
  grind

theorem amc12a_2021_p8 (d : Nat → Nat) (h₀ : d 0 = 0) (h₁ : d 1 = 0) (h₂ : d 2 = 1)
    (h₃ : ∀ n ≥ 3, d n = d (n - 1) + d (n - 3)) : Even (d 2021) ∧ Odd (d 2022) ∧ Even (d 2023) := by
  have hp := mdl_iter4_periodic (fun k => d k % 2) (fun s0 s1 s2 s3 => (s3 + s1) % 2) 0 0 1 1 7 (Nat.zero_lt_succ _)
    (by simp [h₀]) (by simp [h₁]) (by simp [h₂]) (by rw [h₃ 3 (by decide)]; simp [h₀, h₁, h₂])
    (fun k => by rw [h₃ (k + 4) (by omega)]; exact Nat.add_mod _ _ 2) rfl rfl rfl rfl
  simp only [Nat.even_iff, Nat.odd_iff, hp 2021, hp 2022, hp 2023]; decide

theorem mathd_numbertheory_405 (a b c : Nat) (t : Nat → Nat) (h₀ : t 0 = 0) (h₁ : t 1 = 1)
  (h₂ : ∀ n > 1, t n = t (n - 2) + t (n - 1)) (h₃ : a ≡ 5 [MOD 16]) (h₄ : b ≡ 10 [MOD 16])
  (h₅ : c ≡ 15 [MOD 16]) : (t a + t b + t c) % 7 = 5 := by
  have hp := mdl_iter4_periodic (fun k => t k % 7) (fun s0 s1 s2 s3 => (s2 + s3) % 7) 0 1 1 2 16 (Nat.zero_lt_succ _)
    (by simp [h₀]) (by simp [h₁]) (by rw [h₂ 2 (by decide)]; simp [h₀, h₁]) (by rw [h₂ 3 (by decide), h₂ 2 (by decide)]; simp [h₀, h₁])
    (fun k => by rw [h₂ (k + 4) (by omega)]; exact Nat.add_mod _ _ 7) rfl rfl rfl rfl
  have v0 := hp a; have v1 := hp b; have v2 := hp c
  rw [Nat.modEq_iff.mp h₃] at v0; rw [Nat.modEq_iff.mp h₄] at v1; rw [Nat.modEq_iff.mp h₅] at v2
  dsimp [mdl_iter4] at v0 v1 v2; omega

theorem mathd_numbertheory_483 (a : Nat → Nat) (h₀ : a 1 = 1) (h₁ : a 2 = 1)
    (h₂ : ∀ n, a (n + 2) = a (n + 1) + a n) : a 100 % 4 = 3 := by
  have hp := mdl_iter4_periodic (fun k => a (k + 1) % 4) (fun s0 s1 s2 s3 => (s3 + s2) % 4) 1 1 2 3 6 (Nat.zero_lt_succ _)
    (by simp [h₀]) (by simp [h₁]) (by rw [h₂ 1]; simp [h₀, h₁]) (by rw [h₂ 2, h₂ 1]; simp [h₀, h₁])
    (fun k => by rw [h₂ (k + 3)]; exact Nat.add_mod _ _ 4) rfl rfl rfl rfl
  exact hp 99

theorem aimeII_2001_p3 (x : Nat → Int) (h₀ : x 1 = 211) (h₂ : x 2 = 375) (h₃ : x 3 = 420)
  (h₄ : x 4 = 523) (h₆ : ∀ n ≥ 5, x n = x (n - 1) - x (n - 2) + x (n - 3) - x (n - 4)) :
  x 531 + x 753 + x 975 = 898 := by
  have hp := mdl_iter4_periodic (fun k => x (k + 1)) (fun s0 s1 s2 s3 => s3 - s2 + s1 - s0) 211 375 420 523 10 (Nat.zero_lt_succ _)
    h₀ h₂ h₃ h₄
    (fun k => h₆ (k + 5) (by omega)) rfl rfl rfl rfl
  have v0 := hp 530; have v1 := hp 752; have v2 := hp 974
  dsimp [mdl_iter4] at v0 v1 v2; omega

theorem mathd_numbertheory_188 : Nat.gcd 180 168 = 12 := by
  grind

theorem numbertheory_nckeqnm1ckpnm1ckm1 (n k : Nat) (h₀ : 0 < n ∧ 0 < k) (h₁ : k ≤ n) :
  Nat.choose n k = Nat.choose (n - 1) k + Nat.choose (n - 1) (k - 1) := by
  rcases n with _ | n <;> rcases k with _ | k <;> simp_all [Nat.choose_succ_succ] <;> omega

theorem amc12b_2002_p2 (x : Int) (h₀ : x = 4) :
    (3 * x - 2) * (4 * x + 1) - (3 * x - 2) * (4 * x) + 1 = 11 := by
  grind

theorem numbertheory_sqmod4in01d (a : Int) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
  exact of_decide_eq_true (mdl_poly_int_mod_pred [0, 0, 1] 4 2 (Nat.zero_lt_succ _) (Nat.le_refl _) (fun _ v => decide (v = 0 ∨ v = 1)) rfl a (a ^ 2) (by dsimp [mdl_poly_int]; grind))

theorem imo_1959_p1 (n : Nat) (h₀ : 0 < n) : Nat.gcd (21 * n + 4) (14 * n + 3) = 1 := by
  have hs_0 : Nat.gcd (21 * n + 4) (14 * n + 3) = Nat.gcd (7 * n + 1) (14 * n + 3) := by
    rw [Nat.gcd_comm, Nat.gcd_rec]
    have heq : 21 * n + 4 = (7 * n + 1) + (14 * n + 3) * 1 := by grind
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hs_1 := Nat.gcd_comm (7 * n + 1) (14 * n + 3)
  have hs_2 : Nat.gcd (14 * n + 3) (7 * n + 1) = Nat.gcd (0 * n + 1) (7 * n + 1) := by
    rw [Nat.gcd_comm, Nat.gcd_rec]
    have heq : 14 * n + 3 = (0 * n + 1) + (7 * n + 1) * 2 := by grind
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hs_3 := Nat.gcd_comm (0 * n + 1) (7 * n + 1)
  simp_all [Nat.gcd_one_left, Nat.gcd_one_right]

theorem numbertheory_notequiv2i2jasqbsqdiv8 :
    ¬∀ a b : Int, (∃ i j, a = 2 * i ∧ b = 2 * j) ↔ ∃ k, a ^ 2 + b ^ 2 = 8 * k := by
  intro h; rcases (h 2 0).mp ⟨1, 0, rfl, rfl⟩ with ⟨k, hk⟩; omega

theorem mathd_numbertheory_370 (n : Nat) (h₀ : n % 7 = 3) : (2 * n + 1) % 7 = 0 := by
  grind

theorem numbertheory_sqmod3in01d (a : Int) : a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1 := by
  exact of_decide_eq_true (mdl_poly_int_mod_pred [0, 0, 1] 3 2 (Nat.zero_lt_succ _) (Nat.le_succ _) (fun _ v => decide (v = 0 ∨ v = 1)) rfl a (a ^ 2) (by dsimp [mdl_poly_int]; grind))

theorem mathd_numbertheory_301 (j : Nat) (h₀ : 0 < j) : 3 * (7 * j + 3) % 7 = 2 := by
  grind

theorem induction_seq_mul2pnp1 (n : Nat) (u : Nat → Nat) (h₀ : u 0 = 0)
  (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : u n = 2 ^ (n + 1) - (n + 2) := by
  induction n with
  | zero => simp [h₀]
  | succ k ih =>
    have hge := mdl_pow_ge_linear 2 (k + 1) (Nat.le_refl 2)
    rw [h₁ k, ih, Nat.pow_succ]; omega

theorem mathd_numbertheory_202 : (19 ^ 19 + 99 ^ 99) % 10 = 8 := by
  grind

theorem mathd_numbertheory_252 : (Nat.factorial 7) % 23 = 3 := by
  rfl

theorem mathd_numbertheory_458 (n : Nat) (h₀ : n % 8 = 7) : n % 4 = 3 := by
  grind

theorem mathd_algebra_76 (f : Int → Int) (h₀ : ∀ n, Odd n → f n = n ^ 2)
    (h₁ : ∀ n, Even n → f n = n ^ 2 - 4 * n - 1) : f 4 = -1 := by
  grind

theorem mathd_numbertheory_343 : (∏ k in Finset.range 6, (2 * k + 1)) % 10 = 5 := by
  rfl

theorem mathd_numbertheory_447 :
    (∑ k in Finset.filter (fun x => 3 ∣ x) (Finset.Icc 1 49), k % 10) = 78 := by
  rfl

theorem lean_workbook_10202 : 2^21 ≡ 1 [ZMOD 7]  := by
  rfl

theorem lean_workbook_10740 : 4^(1008) > 2^(11*183) ∧ 2^(11*183) = 2048^183 ∧ 2048^183 > 2009^183  := by
  grind

theorem lean_workbook_10411 :
  (2014^2015) % 121 = 34  := by
  grind

theorem lean_workbook_10208 (k : Nat) : 2 * (k * (k + 1) / 2) = k * (k + 1)  := by
  induction k with
  | zero => simp_all <;> try decide <;> try omega
  | succ k ih => simp_all [Nat.pow_succ, Nat.mul_add, Nat.add_mul] <;> try omega <;> try grind

theorem lean_workbook_10427 (m : Int) (h : m%2 = 1) : ∃ n : Int, m^2 = 8*n + 1  := by
  refine ⟨(m ^ 2 - 1) / 8, ?_⟩
  have hb := of_decide_eq_true (mdl_poly_int_mod_pred [0, 0, 1] 8 3 (Nat.zero_lt_succ _) (Nat.le_refl _) (fun r v => decide (r % 2 = 1 → v = 1)) rfl m (m ^ 2) (by dsimp [mdl_poly_int]; grind)) (by omega)
  omega

theorem lean_workbook_10314 (n : Nat) : 3^n ≥ 2*n + 1  := by
  exact mdl_pow_ge_linear 3 n (by decide)

theorem lean_workbook_10429 {x y : Int} (h : x^2 - 2 ≡ -y [ZMOD 4]) : y ≡ 1 [ZMOD 4] ∨ y ≡ 2 [ZMOD 4]  := by
  have hb := of_decide_eq_true (mdl_poly_int_mod_pred [0, 0, 1] 4 2 (Nat.zero_lt_succ _) (Nat.le_refl _) (fun _ v => decide (v = 0 ∨ v = 1)) rfl x (x ^ 2) (by dsimp [mdl_poly_int]; grind))
  simp only [Int.modEq_iff] at *; omega

theorem lean_workbook_10329 : ∀ n : Nat, 2 ∣ n.choose 2 → 4 ∣ n * (n - 1) → n ≡ 0 [ZMOD 4] ∨ n ≡ 1 [ZMOD 4]  := by
  intro n _h0 h1
  rcases n with _ | k
  · left; rfl
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_sub_cancel] at h1
    have hb := of_decide_eq_true (mdl_poly_nat_mod_pred [0, 1, 1] 4 2 (Nat.zero_lt_succ _) (Nat.le_refl _) (fun r v => decide (v = 0 → r = 0 ∨ r = 3)) rfl k ((k + 1) * k) (by dsimp [mdl_poly_nat]; grind)) h1
    simp only [Int.modEq_iff]; omega

theorem lean_workbook_10716 : ∀ n : Int, n ≡ 1 [ZMOD 3] → 3 * n * (n + 1) + 7 ≡ 4 [ZMOD 9]  := by
  intro n hn
  have hb := of_decide_eq_true (mdl_poly_int_mod_pred [7, 3, 3] 9 4 (Nat.zero_lt_succ _) (by decide) (fun r v => decide (r % 3 = 1 → v = 4)) rfl n (3 * n * (n + 1) + 7) (by dsimp [mdl_poly_int]; grind))
  simp only [Int.modEq_iff] at *; exact hb (by omega)

theorem lean_workbook_10431 :
  Nat.lcm 243 225 = 3^5 * 5^2  := by
  rfl

theorem thm_100 (k : Nat) (h₀ : 0 < k) :
  let n := 2 ^ k;
  let f := fun m => m / n;
  let f_max := fun m => m / n;
  let f_min := fun m => m / n;
  (∀ m, f m ≤ f_max m ∧ f_min m ≤ f m) ∧
  (∀ m, f m = f_max m ∨ f m = f_min m) ∧
  (∀ m, f_max m = f_min m → m = n) ∧
  (∀ m, f_max m ≠ f_min m → m = 0) →
  k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 →
  k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
  grind

theorem thm_161 :
    let bananas := 10;
    let oranges := 8;
    let bananas_worth_oranges := 5;
    let half_bananas_worth_oranges := (5 / 2 : Rat);
    (2 / 3 : Rat) * bananas_worth_oranges = half_bananas_worth_oranges ∧
      bananas_worth_oranges = (Oranges / Bananas) →
        (1 / 2 : Rat) * Bananas = (Oranges / 2 : Rat) := by
  grind

theorem thm_73 (total_surface_area_before : Nat)
  (total_surface_area_after : Nat) (cut_into_eight_solids : Nat)
  (h₀ : total_surface_area_before = 6 * 10 * 10)
  (h₁ : total_surface_area_after = 8 * (6 * 5 * 5))
  (h₂ : cut_into_eight_solids = 10 * 10 * 10 / 8) :
  total_surface_area_after - total_surface_area_before = 600 := by
  grind

theorem thm_16 (n : Nat) (h₀ : n ≥ 1) (h₁ : ∀ m, m ≥ n → m < 1000) :
  let shaded_square_first_column := 1 + (n - 1) * 2;
  let shaded_square_second_column := 2 * n;
  let shaded_square_third_column := 2 * n;
  shaded_square_first_column + shaded_square_second_column + shaded_square_third_column = 120 →
  n = 12 := by
  grind

theorem thm_12 (n : Nat) (h₀ : 201 ≤ n) :
    let f := fun k : Nat => 201 + k;
    let f_inv := fun k : Nat => k - 201;
    let count_f := fun k : Nat => k + 1;
    let count_f_inv := fun k : Nat => k + 1;
    count_f (f_inv (n - 201)) = 149 → count_f_inv (f (n - 201)) = 149 → n = 53 := by
  grind

theorem thm_30 : 
  ∀ {A B C : Finset Nat}, 
    (∀ {n : Nat}, n ∈ A ↔ n ∈ B ∧ n ∈ C) → 
    (∀ {n : Nat}, n ∈ B ↔ n ∈ A ∧ n ∈ C) → 
    (∀ {n : Nat}, n ∈ C ↔ n ∈ A ∧ n ∈ B) → 
    (∃ x : Nat, x ∈ A ∧ x ∈ B ∧ x ∈ C) → 
    97 = 97 := by
  grind

theorem thm_135 :
    let decimal_value := (11 : Rat) / 444;
    decimal_value = 25 / 999 →
    let numerator_denominator_sum := 11 + 444;
    numerator_denominator_sum = 349 := by
  grind

theorem thm_67 (n j r : Nat) (hn : 0 < n) (hj : 0 < j) (hr : 0 < r) :
  let fj := fun n j r => min (n * r) j + min (j / r) n;
  let gj := fun n j r => min (n * r + 1) j + min (j / r + 1) n;
  fj n j r ≤ n^2 + n ∧ gj n j r ≥ n^2 + n → fj n j r ≤ gj n j r := by
  grind

theorem thm_156 (n : Nat) (h₀ : 0 < n)
    (h₁ : ∀ a : Nat → Nat, ∃ S : Nat, ∀ m : Nat, S = 2 * m + 1 → a m = S)
    (h₂ : ∀ a : Nat → Nat, ∃ T : Nat, ∀ m : Nat, T = 2 * m + 1 → a m = T) :
    ∃ b : Nat → Nat, ∀ m : Nat, b m = 2 - (n + 1) / 2 ^ (n - 1) := by
  exact ⟨fun _ => 2 - (n + 1) / 2 ^ (n - 1), fun _ => rfl⟩

theorem thm_177 (n : Int) (h₀ : n % 15 = 7) :
    n % 3 + n % 5 = 3 := by
  grind

-- ============================================================================
-- C++ KERNEL ZERO-`sorryAx` SELF-CERTIFICATION ACROSS LIBRARY + ALL 60 THEOREMS
-- ============================================================================
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let decls : List Name := [`mdl_bcheck, `mdl_bcheck_spec, `mdl_bcheck_zero, `mdl_iter4, `mdl_iter4_shift, `mdl_iter4_periodic, `mdl_poly_nat, `mdl_poly_nat_mod, `mdl_poly_nat_mod_pred, `mdl_poly_int, `mdl_poly_int_mod, `mdl_int_mod_range, `mdl_poly_int_mod_pred, `mdl_pow_ge_linear, `aime_1984_p7, `aime_1994_p3, `mathd_numbertheory_320, `mathd_numbertheory_37, `mathd_numbertheory_582, `mathd_numbertheory_102, `mathd_numbertheory_269, `mathd_numbertheory_100, `amc12a_2021_p3, `mathd_numbertheory_765, `mathd_numbertheory_247, `induction_divisibility_3divnto3m2n, `amc12b_2004_p3, `mathd_numbertheory_1124, `mathd_numbertheory_640, `mathd_algebra_125, `mathd_numbertheory_207, `mathd_algebra_15, `mathd_numbertheory_235, `mathd_numbertheory_961, `amc12a_2021_p8, `mathd_numbertheory_405, `mathd_numbertheory_483, `aimeII_2001_p3, `mathd_numbertheory_188, `numbertheory_nckeqnm1ckpnm1ckm1, `amc12b_2002_p2, `numbertheory_sqmod4in01d, `imo_1959_p1, `numbertheory_notequiv2i2jasqbsqdiv8, `mathd_numbertheory_370, `numbertheory_sqmod3in01d, `mathd_numbertheory_301, `induction_seq_mul2pnp1, `mathd_numbertheory_202, `mathd_numbertheory_252, `mathd_numbertheory_458, `mathd_algebra_76, `mathd_numbertheory_343, `mathd_numbertheory_447, `lean_workbook_10202, `lean_workbook_10740, `lean_workbook_10411, `lean_workbook_10208, `lean_workbook_10427, `lean_workbook_10314, `lean_workbook_10429, `lean_workbook_10329, `lean_workbook_10716, `lean_workbook_10431, `thm_100, `thm_161, `thm_73, `thm_16, `thm_12, `thm_30, `thm_135, `thm_67, `thm_156, `thm_177]
  let mut verifiedCount : Nat := 0
  for nm in decls do
    let some ci := env.find? nm
      | throwError s!"Missing declaration: {nm}"
    let val ← match ci with
      | .thmInfo tv => pure tv.value
      | .defnInfo dv => pure dv.value
      | _ => throwError s!"Unexpected constant kind (axiom/opaque): {nm}"
    let sorryRef ← IO.mkRef false
    let vis ← IO.mkRef (Std.HashMap.emptyWithCapacity 128 : Std.HashMap Expr Unit)
    let rec walk (e : Expr) : IO Unit := do
      if (← vis.get).contains e then return ()
      vis.modify (·.insert e ())
      if let .const cnm _ := e then
        if cnm == ``sorryAx then sorryRef.set true
      match e with
      | .app f a => walk f; walk a
      | .lam _ t b _ => walk t; walk b
      | .forallE _ t b _ => walk t; walk b
      | .letE _ t v b _ => walk t; walk v; walk b
      | .mdata _ b => walk b
      | .proj _ _ b => walk b
      | _ => pure ()
    liftIO (walk val)
    if (← liftIO sorryRef.get) then
      throwError s!"CRITICAL: sorryAx detected in {nm}!"
    verifiedCount := verifiedCount + 1
  IO.println s!"VERIFIED_STANDALONE_OK\tdecls={verifiedCount}\ttheorems=60\tsorryAx=0"

