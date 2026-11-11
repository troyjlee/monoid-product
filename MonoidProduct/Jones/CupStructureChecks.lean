/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.RankZero
import MonoidProduct.Jones.AdjacentCups

/-! # Axiom and boundary-case checks for concrete Jones cups and rank zero -/

/-- info: 'MonoidProduct.Jones.Diagram.even_rank_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.even_rank_deficit
/-- info: 'MonoidProduct.Jones.Diagram.rank_mod_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rank_mod_two
/-- info: 'MonoidProduct.Jones.Diagram.mod_two_le_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.mod_two_le_rank
/-- info: 'MonoidProduct.Jones.Diagram.rank_add_two_le_of_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rank_add_two_le_of_ne_one
/-- info: 'MonoidProduct.Jones.Diagram.cupBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.cupBlock
/-- info: 'MonoidProduct.Jones.Diagram.rank_cupBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rank_cupBlock
/-- info: 'MonoidProduct.Jones.Diagram.cupBlock_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.cupBlock_mul_self
/-- info: 'MonoidProduct.Jones.Diagram.hook_upper_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.hook_upper_cup
/-- info: 'MonoidProduct.Jones.Diagram.hook_lower_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.hook_lower_cup
/-- info: 'MonoidProduct.Jones.Diagram.hook_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.hook_mul_self
/-- info: 'MonoidProduct.Jones.Diagram.exists_rank_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.exists_rank_iff
/-- info: 'MonoidProduct.Jones.Diagram.exists_adjacent_upper_cup_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.exists_adjacent_upper_cup_in
/-- info: 'MonoidProduct.Jones.Diagram.exists_adjacent_upper_cup_of_ne_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.exists_adjacent_upper_cup_of_ne_one
/-- info: 'MonoidProduct.Jones.Diagram.rankIdeal_nonempty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rankIdeal_nonempty_iff
/-- info: 'MonoidProduct.Jones.Diagram.instRankQuotientMonoidWithZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.instRankQuotientMonoidWithZero
/-- info: 'MonoidProduct.Jones.Diagram.rankProjection_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rankProjection_eq_zero_iff
/-- info: 'MonoidProduct.Jones.Diagram.instRankQuotientNontrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.instRankQuotientNontrivial
/-- info: 'MonoidProduct.Jones.Diagram.rankProjection_prod_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rankProjection_prod_eq_zero_iff

namespace MonoidProduct.Jones.CupStructureChecks

open Diagram

example : (cupBlock 9 2 2 (by decide)).rank = 5 := by decide
example : (hook 6 3 (by decide)).rank = 4 := by decide
example : (minimalRankDiagram 8).rank = 0 := by decide
example : (minimalRankDiagram 9).rank = 1 := by decide
example : ∃ d : Diagram 7, d.rank = 3 := (exists_rank_iff 7 3).2 (by decide)
example : ¬ ∃ d : Diagram 7, d.rank = 2 := by rw [exists_rank_iff]; decide
example : ¬ ∃ d : Diagram 3, d ∈ rankIdeal 0 := by rw [rankIdeal_nonempty_iff]; decide
example : ∃ d : Diagram 4, d ∈ rankIdeal 0 := by rw [rankIdeal_nonempty_iff]
example : hook 5 2 (by decide) * hook 5 2 (by decide) = hook 5 2 (by decide) :=
  hook_mul_self _
example : ∃ a b : Fin 5, a.val + 1 = b.val ∧
    (hook 5 2 (by decide)).Paired (.inl a) (.inl b) :=
  exists_adjacent_upper_cup_of_ne_one _ (hook_ne_one _)

section Zero

local instance : Fact (4 % 2 ≤ 0) := ⟨by decide⟩
local instance : Fact (0 < 4) := ⟨by decide⟩

example : (0 : RankQuotient 4 0) ≠ 1 := zero_ne_one
example (q : RankQuotient 4 0) : q * 0 = 0 := mul_zero q
example (q : RankQuotient 4 0) : 0 * q = 0 := zero_mul q
example : rankProjection 0 (minimalRankDiagram 4) = 0 := by
  rw [rankProjection_eq_zero_iff, rank_minimalRankDiagram]
example : rankProjection 0 (hook 4 1 (by decide)) ≠ 0 := by
  rw [ne_eq, rankProjection_eq_zero_iff, rank_hook]
  decide
example : rankProjection 0 (1 : Diagram 4) ≠ 0 := by simp
example : (([] : List (Diagram 4)).map (rankProjection 0)).prod ≠ 0 := by simp

end Zero

section Trivial

local instance : Fact (0 % 2 ≤ 0) := ⟨by decide⟩

example : (1 : RankQuotient 0 0) = 0 := by
  rw [← map_one (rankProjection (n := 0) 0), rankProjection_eq_zero_iff, rank_one]

end Trivial

end MonoidProduct.Jones.CupStructureChecks
