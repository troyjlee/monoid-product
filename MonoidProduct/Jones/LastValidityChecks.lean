/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.QuotientLastFinder
import MonoidProduct.Jones.ReesQuotientBridge
import Mathlib.Data.ZMod.Basic

/-!
# Last-interval and total labeled-hull verification checks

The expected preparation-cost bounds assume a supplied quotient-product
preparation. These checks do not assert a native worst-case query compiler,
exact validity duals, or an instantiated Jones quotient oracle.
-/

/-- info: 'MonoidProduct.Jones.QuotientSearch.Last.suffix_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.Last.suffix_threshold

/-- info: 'MonoidProduct.Jones.QuotientSearch.Last.prefix_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.Last.prefix_threshold

/-- info: 'MonoidProduct.Jones.QuotientSearch.Last.minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.Last.minimal

/-- info: 'MonoidProduct.Jones.QuotientSearch.Last.start_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.Last.start_ge

/-- info: 'MonoidProduct.Jones.QuotientSearch.Last.finish_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.Last.finish_ge

/-- info: 'MonoidProduct.Jones.QuotientSearch.Last.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.Last.unique

/-- info: 'MonoidProduct.Jones.QuotientSearch.exists_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.exists_last

/-- info: 'MonoidProduct.Jones.QuotientSearch.lastSpec_of_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.lastSpec_of_last

/-- info: 'MonoidProduct.Jones.QuotientSearch.lastSpec_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.lastSpec_some

/-- info: 'MonoidProduct.Jones.QuotientSearch.lastSpec_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.lastSpec_none

/-- info: 'MonoidProduct.Jones.QuotientSearch.finishLast_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.finishLast_correct

/-- info: 'MonoidProduct.Jones.QuotientSearch.findLast_correct_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.findLast_correct_some

/-- info: 'MonoidProduct.Jones.QuotientSearch.findLast_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.findLast_correct

/-- info: 'MonoidProduct.Jones.QuotientSearch.finishLast_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.finishLast_cost

/-- info: 'MonoidProduct.Jones.QuotientSearch.findLast_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.findLast_cost

/-- info: 'MonoidProduct.Jones.QuotientSearch.findLast_gram_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.findLast_gram_data

/-- info: 'MonoidProduct.Jones.QuotientSearch.minimal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.minimal_iff

/-- info: 'MonoidProduct.Jones.QuotientSearch.checkMinimal_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.checkMinimal_correct

/-- info: 'MonoidProduct.Jones.QuotientSearch.checkMinimal_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.checkMinimal_cost

/-- info: 'MonoidProduct.Jones.QuotientSearch.map_winProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.map_winProd

/-- info: 'MonoidProduct.Jones.QuotientSearch.readLetter_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.readLetter_correct

/-- info: 'MonoidProduct.Jones.QuotientSearch.readLetter_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.readLetter_cost

/-- info: 'MonoidProduct.Jones.QuotientSearch.recoverProduct_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.recoverProduct_correct

/-- info: 'MonoidProduct.Jones.QuotientSearch.recoverProduct_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.recoverProduct_cost

/-- info: 'MonoidProduct.Jones.QuotientSearch.checkProductLabel_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.checkProductLabel_correct

/-- info: 'MonoidProduct.Jones.QuotientSearch.checkProductLabel_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.checkProductLabel_cost

/-- info: 'MonoidProduct.Jones.QuotientSearch.checkProductLabel_cost_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.checkProductLabel_cost_root

/-- info: 'MonoidProduct.Jones.QuotientSearch.rees_product_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.rees_product_zero_iff

/-- info: 'MonoidProduct.Jones.QuotientSearch.rees_minimal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.rees_minimal_iff

/-- info: 'MonoidProduct.Jones.QuotientSearch.reesLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.reesLift

/-- info: 'MonoidProduct.Jones.QuotientSearch.reesMonoidWithZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.reesMonoidWithZero

/-- info: 'MonoidProduct.Jones.QuotientSearch.reesNontrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.reesNontrivial

namespace MonoidProduct.Jones.LastValidityChecks

open MonoidProduct
open MonoidProduct.Jones.QuotientSearch
open MonoidProduct.Infix.CappedQueryStopped

private instance : Fact (1 < 6) := ⟨by decide⟩

private theorem lastOverlap : Last id (![2, 3, 2] : Fin 3 → ZMod 6) ⟨0, 3⟩ 1 3 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro t ht ht'
    have : t ≤ 2 := by omega
    interval_cases t <;> decide
  · intro t ht ht'
    have : 2 ≤ t := by omega
    interval_cases t <;> decide

-- The last of two overlapping minimal intervals is [1,3), not [0,2).
example : lastSpec (letter := id) ⟨0, 3⟩ (by decide : 3 ≤ 3)
    (![2, 3, 2] : Fin 3 → ZMod 6) = some (1, 3) :=
  lastSpec_of_last _ _ _ _ lastOverlap

-- Single-letter zero hulls remain minimal and last.
example : Last id (![0] : Fin 1 → ZMod 6) ⟨0, 1⟩ 0 1 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro t ht ht'
    have : t = 0 := by omega
    subst t
    decide
  · intro t ht ht'
    change t ≤ 1 at ht'
    have : t = 1 := by omega
    subst t
    decide

-- True absence returns the canonical NONE.
example : lastSpec (letter := id) ⟨0, 2⟩ (by decide : 2 ≤ 2)
    (![1, 1] : Fin 2 → ZMod 6) = none := by
  apply (lastSpec_none _ _ _).mpr
  decide

-- The whole interval [0,3) is zero but is not minimal.
example : minimalValid (letter := id) (0 : Fin 4) 3
    (![2, 3, 2] : Fin 3 → ZMod 6) = false := by
  simp only [minimalValid, decide_eq_false_iff_not]
  intro h
  exact h.deleteRight (by decide)

-- Empty and reversed candidates are rejected.
example : minimalValid (letter := id) (2 : Fin 4) 1
    (![2, 3, 2] : Fin 3 → ZMod 6) = false := by
  simp only [minimalValid, decide_eq_false_iff_not]
  intro h
  have := h.lt
  norm_num at this

-- A correct minimal hull paired with an incorrect product is rejected.
example : productLabelValid (MonoidHom.id (ZMod 6)) id (0 : Fin 4) 2 1
    (![2, 3, 2] : Fin 3 → ZMod 6) = false := by
  simp only [productLabelValid, decide_eq_false_iff_not]
  intro h
  have hz : winProd id (![2, 3, 2] : Fin 3 → ZMod 6) 0 2 = 0 := by decide
  exact (by decide : (0 : ZMod 6) ≠ 1) (hz.symm.trans h.2)

-- Exact physical endpoint reads distinguish original values.
example : (readLetter id (1 : Fin 3)).prob (![2, 3, 2] : Fin 3 → ZMod 6) 3 = 1 :=
  readLetter_correct _ _ _

private def zeroIdeal : ReesIdeal (ZMod 6) where
  carrier := {0}
  mul_mem := by
    intro p a ha q
    simp only [Finset.mem_singleton] at ha ⊢
    rw [ha]
    simp
  carrier_nonempty := Finset.singleton_nonempty 0
  one_notMem := by decide

-- The generic Rees lift is proved rather than assumed.
example : (reesLift zeroIdeal).lift (ReesQuot.projHom zeroIdeal (2 : ZMod 6)) = 2 := by
  apply (reesLift zeroIdeal).correct
  change ReesQuot.proj zeroIdeal 2 ≠ ReesQuot.zero
  intro hz
  have h := ReesQuot.proj_eq_zero_iff.mp hz
  exact (by decide : (2 : ZMod 6) ∉ zeroIdeal.carrier) h

-- The existing Rees quotient satisfies the physical ideal-minimality criterion.
example : Minimal (ReesQuot.projHom zeroIdeal ∘ id)
    (![2, 3, 2] : Fin 3 → ZMod 6) 0 2 := by
  rw [rees_minimal_iff]
  decide

-- Depth one gives error at most 1/16 for every proposed labeled hull.
example {S Q M : Type} [Fintype S] [DecidableEq S]
    [MonoidWithZero Q] [Fintype Q] [DecidableEq Q] [Nontrivial Q]
    [Monoid M] [Fintype M] [DecidableEq M]
    (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : BlockFamily (φ ∘ letter)) {n : ℕ} (a b : Fin (n + 1)) (v : M)
    (x : Fin n → S) :
    15 / 16 ≤ (checkProductLabel φ L letter F a b v 1).prob x
      (productLabelValid φ letter a b v x) := by
  have h := checkProductLabel_correct φ L letter F a b v 1 x
  norm_num at h ⊢
  exact h

-- Empty hosts return NONE without a quotient call.
example {S Q : Type} [Fintype S] [DecidableEq S]
    [MonoidWithZero Q] [Fintype Q] [DecidableEq Q] [Nontrivial Q]
    {letter : S → Q} (F : BlockFamily letter) (d n : ℕ) (x : Fin n → S) :
    (findLast F ⟨0, 0⟩ (Nat.zero_le n) d).prob x none = 1 := by
  simp [findLast, Preparation.pure_prob]

-- Malformed labeled candidates have zero expected cost, not a hidden endpoint read.
example {S Q M : Type} [Fintype S] [DecidableEq S]
    [MonoidWithZero Q] [Fintype Q] [DecidableEq Q] [Nontrivial Q]
    [Monoid M] [Fintype M] [DecidableEq M]
    (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : BlockFamily (φ ∘ letter)) {n : ℕ} (a : Fin (n + 1)) (v : M) (d : ℕ)
    (x : Fin n → S) : (checkProductLabel φ L letter F a a v d).cost x = 0 := by
  rw [checkProductLabel, checkMinimal, dite_eq_right (Nat.lt_irrefl _), Preparation.bind_cost]
  simp only [Preparation.pure_prob]
  simp [Preparation.pure]

end MonoidProduct.Jones.LastValidityChecks
