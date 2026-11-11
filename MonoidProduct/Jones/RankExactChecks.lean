/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.RankQuotientFinder

/-!
# Exact validity and concrete rank-finder checks

These dual conclusions assume a supplied product family for the actual finite
Jones rank quotient. They do not construct that family or an unconditional
Jones query algorithm, nor assert a native worst-case compiler.
-/

/-- info: 'MonoidProduct.Jones.QuotientSearch.relabel_prob_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.relabel_prob_ge

/-- info: 'MonoidProduct.Jones.QuotientSearch.outputValid_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.outputValid_hasDual

/-- info: 'MonoidProduct.Jones.QuotientSearch.hasDual_of_accuratePreparation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.hasDual_of_accuratePreparation

/-- info: 'MonoidProduct.Jones.QuotientSearch.minimalValid_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.minimalValid_gram

/-- info: 'MonoidProduct.Jones.QuotientSearch.minimalValid_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.minimalValid_hasDual

/-- info: 'MonoidProduct.Jones.QuotientSearch.productLabelValid_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.productLabelValid_gram

/-- info: 'MonoidProduct.Jones.QuotientSearch.productLabelValid_hasDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.productLabelValid_hasDual

/-- info: 'MonoidProduct.Jones.QuotientSearch.firstSpec_valid_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.firstSpec_valid_hasDual

/-- info: 'MonoidProduct.Jones.QuotientSearch.lastSpec_valid_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.lastSpec_valid_hasDual

/-- info: 'MonoidProduct.Jones.QuotientSearch.firstSpec_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.firstSpec_hasDual

/-- info: 'MonoidProduct.Jones.QuotientSearch.lastSpec_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.QuotientSearch.lastSpec_hasDual

/-- info: 'MonoidProduct.Jones.RankFinder.product_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.RankFinder.product_zero_iff

/-- info: 'MonoidProduct.Jones.RankFinder.minimal_iff_rankMinimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.RankFinder.minimal_iff_rankMinimal

/-- info: 'MonoidProduct.Jones.RankFinder.RankMinimal.proper_rank_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.RankFinder.RankMinimal.proper_rank_gt

/-- info: 'MonoidProduct.Jones.RankFinder.rank_le_iff_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.RankFinder.rank_le_iff_contains

/-- info: 'MonoidProduct.Jones.RankFinder.firstSpec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.RankFinder.firstSpec_sound

/-- info: 'MonoidProduct.Jones.RankFinder.lastSpec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.RankFinder.lastSpec_sound

/-- info: 'MonoidProduct.Jones.RankFinder.findFirst_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.RankFinder.findFirst_correct

/-- info: 'MonoidProduct.Jones.RankFinder.findLast_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.RankFinder.findLast_correct

/-- info: 'MonoidProduct.Jones.RankFinder.firstSpec_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.RankFinder.firstSpec_hasDual

/-- info: 'MonoidProduct.Jones.RankFinder.lastSpec_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.RankFinder.lastSpec_hasDual

/-- info: 'MonoidProduct.Jones.RankFinder.productLabelValid_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.RankFinder.productLabelValid_eq

/-- info: 'MonoidProduct.Jones.RankFinder.productLabelValid_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.RankFinder.productLabelValid_hasDual

/-- info: 'MonoidProduct.Jones.RankFinder.recoverProduct_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.RankFinder.recoverProduct_correct

/-- info: 'MonoidProduct.Jones.RankFinder.rankLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.RankFinder.rankLift

/-- info: 'MonoidProduct.Jones.diagramFintype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.diagramFintype

/-- info: 'MonoidProduct.Jones.diagramDecidableEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.diagramDecidableEq

/-- info: 'MonoidProduct.Jones.rankQuotientFintype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.rankQuotientFintype

/-- info: 'MonoidProduct.Jones.rankQuotientDecidableEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.rankQuotientDecidableEq

namespace MonoidProduct.Jones.RankExactChecks

open MonoidProduct MonoidProduct.Jones MonoidProduct.Jones.Diagram
open MonoidProduct.Jones.QuotientSearch
open QuantumQueryComplexity

private instance : Fact (4 % 2 ≤ 2) := ⟨by decide⟩
private instance : Fact (2 < 4) := ⟨by decide⟩
private instance : Fact (4 % 2 ≤ 0) := ⟨by decide⟩
private instance : Fact (0 < 4) := ⟨by decide⟩

-- The concrete hook collapses at the rank-two threshold.
example : rankProjection 2 (hook 4 0 (by decide)) = 0 := by
  simp [rankProjection_eq_zero_iff, rank_hook]

-- That same hook remains nonzero in the rank-zero quotient.
example : rankProjection 0 (hook 4 0 (by decide)) ≠ 0 := by
  simp [rankProjection_eq_zero_iff, rank_hook]

-- The concrete nonzero lift recovers the actual hook, not only its quotient class.
example : (RankFinder.rankLift (w := 4) (p := 0)).lift
    (rankProjection 0 (hook 4 0 (by decide))) = hook 4 0 (by decide) := by
  apply (RankFinder.rankLift (w := 4) (p := 0)).correct
  simp [rankProjection_eq_zero_iff, rank_hook]

-- Identity also lifts exactly in a proper quotient.
example : (RankFinder.rankLift (w := 4) (p := 2)).lift 1 = 1 := by
  have h := (RankFinder.rankLift (w := 4) (p := 2)).correct 1
    (by simp)
  simpa only [map_one] using h

private theorem singletonRankMinimal : RankFinder.RankMinimal 2 id
    (![hook 4 0 (by decide)] : Fin 1 → Diagram 4) 0 1 := by
  simp [RankFinder.RankMinimal, winProd, rangeProd, padAt, rank_hook]

-- Physical quotient minimality is discharged by actual stacked ranks.
example : QuotientSearch.Minimal (rankProjection 2 ∘ id)
    (![hook 4 0 (by decide)] : Fin 1 → Diagram 4) 0 1 :=
  (RankFinder.minimal_iff_rankMinimal _ _ _ _).mpr singletonRankMinimal

-- Every proper interval of this hull has rank above the threshold.
example : 2 < (winProd id (![hook 4 0 (by decide)] : Fin 1 → Diagram 4) 0 0).rank :=
  RankFinder.RankMinimal.proper_rank_gt id singletonRankMinimal
    (by decide) (by decide) (by decide) (Or.inr (by decide))

-- Odd-width rank-zero ideals are empty; no zero-bearing proper quotient is fabricated.
example : ¬ ∃ d : Diagram 3, d ∈ rankIdeal 0 := by
  rw [rankIdeal_nonempty_iff]
  decide

-- An identity-only physical host has canonical NONE in the concrete rank quotient.
example : firstSpec (letter := rankProjection 2 ∘ id) ⟨0, 1⟩ (by decide : 1 ≤ 1)
    (![1] : Fin 1 → Diagram 4) = none := by
  apply (firstSpec_none _ _ _).mpr
  intro hz
  have h := (RankFinder.product_zero_iff (p := 2) id
    (![1] : Fin 1 → Diagram 4) 0 1).mp hz
  simp [winProd, rangeProd, padAt] at h

-- The exact minimality dual of a zero-span candidate has cost zero.
example {S Q : Type} [Fintype S] [DecidableEq S]
    [MonoidWithZero Q] [Fintype Q] [DecidableEq Q] [Nontrivial Q]
    {letter : S → Q} (F : BlockFamily letter) {n : ℕ} (a : Fin (n + 1)) :
    HasDual (minimalValid (letter := letter) a a) 0 := by
  simpa using minimalValid_hasDual F a a

-- Exact labeled-hull validity retains the same literal zero-span behavior.
example {S Q M : Type} [Fintype S] [DecidableEq S]
    [MonoidWithZero Q] [Fintype Q] [DecidableEq Q] [Nontrivial Q]
    [Monoid M] [Fintype M] [DecidableEq M]
    (φ : M →* Q) (L : NonzeroLift φ) (read : S → M)
    (F : BlockFamily (φ ∘ read)) {n : ℕ} (a : Fin (n + 1)) (v : M) :
    HasDual (productLabelValid φ read a a v) 0 := by
  simpa using productLabelValid_hasDual φ L read F a a v

-- Canonical first/last duals require an explicit concrete rank-product family.
example (F : RankFinder.RankProductFamily (w := 4) (p := 2) (id : Diagram 4 → Diagram 4))
    {n : ℕ} (J : Window) (h : J.hi ≤ n) :
    HasDual (lastSpec (letter := rankProjection (n := 4) 2 ∘ (id : Diagram 4 → Diagram 4)) J h)
      (21120 * F.coefficient * Real.sqrt (J.length : ℝ)) :=
  RankFinder.lastSpec_hasDual id F J h

-- Original diagram labels, rather than just quotient labels, have exact validity duals.
example (F : RankFinder.RankProductFamily (w := 4) (p := 2) (id : Diagram 4 → Diagram 4))
    {n : ℕ} (a b : Fin (n + 1)) (v : Diagram 4) :
    HasDual (productLabelValid (rankProjection 2) id a b v)
      ((64 * F.coefficient + 8) * Real.sqrt ((b.val - a.val : ℕ) : ℝ)) :=
  RankFinder.productLabelValid_hasDual id F a b v

end MonoidProduct.Jones.RankExactChecks
