/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.RankIdeals

/-! # Axiom and strict-rank-loss regressions for Jones rank ideals -/

/-- info: 'MonoidProduct.Jones.Diagram.lowerThrough_card_eq_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.lowerThrough_card_eq_rank

/-- info: 'MonoidProduct.Jones.Diagram.paired_upper_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.paired_upper_mul

/-- info: 'MonoidProduct.Jones.Diagram.paired_lower_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.paired_lower_mul

/-- info: 'MonoidProduct.Jones.Diagram.rank_mul_le_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rank_mul_le_left

/-- info: 'MonoidProduct.Jones.Diagram.rank_mul_le_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rank_mul_le_right

/-- info: 'MonoidProduct.Jones.Diagram.rank_sandwich_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rank_sandwich_le

/-- info: 'MonoidProduct.Jones.Diagram.rank_prod_le_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rank_prod_le_of_mem

/-- info: 'MonoidProduct.Jones.Diagram.mul_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.mul_eq_one_iff

/-- info: 'MonoidProduct.Jones.Diagram.rankIdeal_eq_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rankIdeal_eq_top_iff

/-- info: 'MonoidProduct.Jones.Diagram.rankCongruence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rankCongruence

/-- info: 'MonoidProduct.Jones.Diagram.rankProjection_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rankProjection_eq_iff

/-- info: 'MonoidProduct.Jones.Diagram.rankProjection_absorbing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rankProjection_absorbing

/-- info: 'MonoidProduct.Jones.Diagram.rankProjection_ne_one_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rankProjection_ne_one_of_mem

/-- info: 'MonoidProduct.Jones.Diagram.rankQuotient_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rankQuotient_nontrivial


namespace MonoidProduct.Jones.RankChecks
open Diagram

/-- Width-four hook with cups at columns zero and one. -/
private def hookLeft : Diagram 4 where
  mate := ![1, 0, 5, 4, 3, 2, 7, 6]
  involutive := by intro i; fin_cases i <;> decide
  no_fixed := by decide
  noncrossing := by decide

/-- Width-four hook with cups at columns two and three. -/
private def hookRight : Diagram 4 where
  mate := ![7, 6, 3, 2, 5, 4, 1, 0]
  involutive := by intro i; fin_cases i <;> decide
  no_fixed := by decide
  noncrossing := by decide

/-- The two factors each have rank two. -/
example : hookLeft.rank = 2 ∧ hookRight.rank = 2 := by decide

/-- Disjoint hooks lose all through strings after actual stacking. This checks
strict rank loss, not just preservation by identities or an idempotent. -/
theorem disjoint_hooks_rank_zero : (hookLeft * hookRight).rank = 0 := by
  have h01 : (hookLeft * hookRight).mate (upper (0 : Fin 4)) = upper 1 :=
    paired_upper_mul hookLeft hookRight (by decide)
  have hpath : Stacked hookLeft hookRight (.inl 2) (.inl 3) :=
    Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ (.first (.inl 2) (.inr 2) (by decide)))
      (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel _ _ (.second (.inl 2) (.inl 3) (by decide)))
        (Relation.EqvGen.rel _ _ (.first (.inr 3) (.inl 3) (by decide))))
  have h23 : (hookLeft * hookRight).mate (upper (2 : Fin 4)) = upper 3 :=
    ((stack_connected_iff hookLeft hookRight (.inl 2) (.inl 3)).2 hpath).resolve_left (by decide)
  have h10 := ((hookLeft * hookRight).mate_eq_iff _ _).1 h01
  have h32 := ((hookLeft * hookRight).mate_eq_iff _ _).1 h23
  have he : (hookLeft * hookRight).upperThrough = ∅ := by
    ext i
    fin_cases i <;> simp [upperThrough, h01, h10, h23, h32]
  exact Finset.card_eq_zero.mpr he

/-- Entering a rank ideal need not be witnessed by an individual input letter. -/
example : hookLeft * hookRight ∈ rankIdeal 0 ∧
    hookLeft ∉ rankIdeal 0 ∧ hookRight ∉ rankIdeal 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mem_rankIdeal, disjoint_hooks_rank_zero] using (Nat.zero_le 0)
  · decide
  · decide

/-- The rank-two quotient collapses the two distinct rank-two hooks. -/
example : rankProjection 2 hookLeft = rankProjection 2 hookRight := by
  exact rankProjection_eq_of_mem (by decide) (by decide)

/-- The rank-zero quotient keeps the two rank-two hooks distinct. -/
example : rankProjection 0 hookLeft ≠ rankProjection 0 hookRight := by
  intro h
  have heq := (rankProjection_eq_iff_of_rank_gt (e := hookRight)
    (by decide : 0 < hookLeft.rank)).1 h
  have hm := congrArg (fun d : Diagram 4 => d.mate 0) heq
  norm_num [hookLeft, hookRight] at hm

/-- At width zero even threshold zero is the whole monoid. -/
example : (rankIdeal 0 : SemigroupIdeal (Diagram 0)) = ⊤ :=
  (rankIdeal_eq_top_iff 0).2 (Nat.zero_le 0)

/-- The rank-two ideal at width four is proper. -/
example : (1 : Diagram 4) ∉ rankIdeal 2 := one_not_mem_rankIdeal (by decide)

/-- The concrete proper rank-two quotient is nontrivial. -/
example : Nontrivial (RankQuotient 4 2) :=
  rankQuotient_nontrivial (by decide) ⟨hookLeft, by decide⟩

/-- info: 'MonoidProduct.Jones.RankChecks.disjoint_hooks_rank_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms disjoint_hooks_rank_zero


end MonoidProduct.Jones.RankChecks
