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
