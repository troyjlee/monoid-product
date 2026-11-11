/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.QuotientFinder
import Mathlib.Data.ZMod.Basic

/-!
# Jones quotient-finder axiom guards and physical regressions

The cost guarantees audited here are expected preparation-cost and physical
Gram-load bounds conditional on a lower-quotient oracle. They do not assert
a worst-case native query circuit or a complete Jones query theorem.
-/

/-- info: 'MonoidProduct.Jones.QuotientSearch.WordFamily.toBlocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.WordFamily.toBlocks

/-- info: 'MonoidProduct.Jones.QuotientSearch.product_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.product_cut

/-- info: 'MonoidProduct.Jones.QuotientSearch.product_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.product_empty

/-- info: 'MonoidProduct.Jones.QuotientSearch.cachedCore_prefix_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.cachedCore_prefix_correct

/-- info: 'MonoidProduct.Jones.QuotientSearch.cachedCore_suffix_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.cachedCore_suffix_correct

/-- info: 'MonoidProduct.Jones.QuotientSearch.halfWindow_length_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.halfWindow_length_le

/-- info: 'MonoidProduct.Jones.QuotientSearch.cachedCore_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.cachedCore_cost

/-- info: 'MonoidProduct.Jones.QuotientSearch.cached_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.cached_cost

/-- info: 'MonoidProduct.Jones.QuotientSearch.cachedCore_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.cachedCore_bounds

/-- info: 'MonoidProduct.Jones.QuotientSearch.zero_of_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.zero_of_contains

/-- info: 'MonoidProduct.Jones.QuotientSearch.Minimal.proper_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.Minimal.proper_nonzero

/-- info: 'MonoidProduct.Jones.QuotientSearch.First.prefix_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.First.prefix_threshold

/-- info: 'MonoidProduct.Jones.QuotientSearch.First.suffix_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.First.suffix_threshold

/-- info: 'MonoidProduct.Jones.QuotientSearch.First.minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.First.minimal

/-- info: 'MonoidProduct.Jones.QuotientSearch.First.finish_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.First.finish_le

/-- info: 'MonoidProduct.Jones.QuotientSearch.First.start_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.First.start_le

/-- info: 'MonoidProduct.Jones.QuotientSearch.First.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.First.unique

/-- info: 'MonoidProduct.Jones.QuotientSearch.exists_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.exists_first

/-- info: 'MonoidProduct.Jones.QuotientSearch.zero_iff_contains_minimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.zero_iff_contains_minimal

/-- info: 'MonoidProduct.Jones.QuotientSearch.firstSpec_of_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.firstSpec_of_first

/-- info: 'MonoidProduct.Jones.QuotientSearch.firstSpec_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.firstSpec_some

/-- info: 'MonoidProduct.Jones.QuotientSearch.firstSpec_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.firstSpec_none

/-- info: 'MonoidProduct.Jones.QuotientSearch.finishFirst_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.finishFirst_correct

/-- info: 'MonoidProduct.Jones.QuotientSearch.findFirst_correct_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.findFirst_correct_some

/-- info: 'MonoidProduct.Jones.QuotientSearch.findFirst_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.findFirst_correct

/-- info: 'MonoidProduct.Jones.QuotientSearch.finishFirst_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.finishFirst_cost

/-- info: 'MonoidProduct.Jones.QuotientSearch.findFirst_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.findFirst_cost

/-- info: 'MonoidProduct.Jones.QuotientSearch.findFirst_gram_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.findFirst_gram_data

section JonesQuotientFinderExamples

open MonoidProduct
open MonoidProduct.Jones.QuotientSearch
open MonoidProduct.Infix.CappedQueryStopped

-- A block can be nonzero but annihilate the cached prefix.
example : (3 : ZMod 6) ≠ 0 ∧ goLeft false (merge false (2 : ZMod 6) 3) = true := by
  decide

-- Adjacent minimal intervals may overlap in a physical coordinate.
example : Minimal id (![2, 3, 2] : Fin 3 → ZMod 6) 0 2 := by
  constructor <;> decide
example : Minimal id (![2, 3, 2] : Fin 3 → ZMod 6) 1 3 := by
  constructor <;> decide

-- The first zero prefix and its last zero suffix really select [0,2).
example : First id (![2, 3, 2] : Fin 3 → ZMod 6) ⟨0, 3⟩ 0 2 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro t _ ht
    have : t ≤ 1 := by omega
    interval_cases t <;> decide
  · intro t ht ht'
    have : 1 ≤ t := by omega
    interval_cases t <;> decide

-- A singleton zero is minimal, with empty identity deletions.
example : Minimal id (![0] : Fin 1 → ZMod 6) 0 1 := by
  constructor <;> decide

-- Empty public windows return NONE exactly, with no quotient query.
example {S Q : Type} [Fintype S] [DecidableEq S]
    [MonoidWithZero Q] [Fintype Q] [DecidableEq Q] [Nontrivial Q]
    {letter : S → Q} (F : BlockFamily letter) (d n : ℕ) (x : Fin n → S) :
    (findFirst F ⟨0, 0⟩ (Nat.zero_le n) d).prob x none = 1 := by
  simp [findFirst, Preparation.pure_prob]

-- Reversed public windows are also query-free on every input.
example {S Q : Type} [Fintype S] [DecidableEq S]
    [MonoidWithZero Q] [Fintype Q] [DecidableEq Q] [Nontrivial Q]
    {letter : S → Q} (F : BlockFamily letter) (d n : ℕ) (x : Fin n → S) :
    (findFirst F ⟨1, 0⟩ (Nat.zero_le n) d).cost x = 0 := by
  simp [findFirst, Preparation.pure]

-- The full-word oracle is enough, with no separate physical-block hypothesis.
example {S Q : Type} [Fintype S] [DecidableEq S]
    [MonoidWithZero Q] [Fintype Q] [DecidableEq Q] [Nontrivial Q]
    {letter : S → Q} (F : WordFamily letter) (J : Window) {n : ℕ}
    (h : J.hi ≤ n) (d : ℕ) (x : Fin n → S) :
    1 - 5 * (1/8:ℝ)^(d + 3) ≤
      (findFirst F.toBlocks J h d).prob x (firstSpec (letter := letter) J h x) :=
  findFirst_correct F.toBlocks J h d x

end JonesQuotientFinderExamples
