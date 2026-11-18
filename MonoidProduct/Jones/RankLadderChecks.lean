/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.RankLadder

/-!
# Regression checks for link patterns and the rank ladder

* Link patterns are read from the concrete partner map (`upperPattern_crossCup`,
  `lowerPattern_crossCup`), and one pattern alone does not determine a diagram:
  `hookCup ≠ crossCup` although their upper patterns agree (`upperPattern_hookCup`).
* **Overlapping crossings must be glued, not multiplied.**  For the one-letter word `crossCup`
  of `J₄` at the threshold `p = 2` (its rank), the first prefix and the latest suffix entering
  `I₂` are both the whole word.  The product of the two crossing products is
  `crossCup * crossCup ≠ crossCup` (`crossCup_mul_self_ne`: the through strings of the first
  factor close into an upper cup of the second), while gluing their patterns returns the product
  (`patternGlue_crossCup`).  This is why `jt:recover-layer` combines boundary patterns.
* The ladder with no step: `J₂` and `J₃` get square-root families from `R₀` alone
  (`hasRootFamily_jones_two`, `RankLadder.hasRootFamily_jones_three`).
-/

namespace MonoidProduct.Jones.RankLadderChecks

open Diagram RankLadder BlockTriangular

/-- A rank-two diagram of `J₄`: an upper cup on the columns `0, 1`, a lower cup on the columns
`2, 3`, and through strings from the upper columns `2, 3` to the lower columns `0, 1`. -/
def crossCup : Diagram 4 where
  mate := (![1, 0, 7, 6, 5, 4, 3, 2] : Fin 8 → Fin 8)
  involutive := by intro v; revert v; decide
  no_fixed := by decide
  noncrossing := by decide

/-- The first hook of `J₄`, written out: cups on the columns `0, 1` in both rows and vertical
strings in the columns `2, 3`. -/
def hookCup : Diagram 4 where
  mate := (![1, 0, 5, 4, 3, 2, 7, 6] : Fin 8 → Fin 8)
  involutive := by intro v; revert v; decide
  no_fixed := by decide
  noncrossing := by decide

theorem rank_crossCup : crossCup.rank = 2 := by decide

theorem upperPattern_crossCup : crossCup.upperPattern = ![some 1, some 0, none, none] := by
  decide

theorem lowerPattern_crossCup : crossCup.lowerPattern = ![none, none, some 3, some 2] := by
  decide

theorem upperPattern_hookCup : hookCup.upperPattern = crossCup.upperPattern := by decide

theorem hookCup_ne_crossCup : hookCup ≠ crossCup := fun h =>
  absurd (congrArg (fun d : Diagram 4 => d.mate 2) h : hookCup.mate 2 = crossCup.mate 2)
    (by decide)

/-- In `crossCup * crossCup` the upper columns `2` and `3` are joined: down the first factor to
the middle columns `0, 1`, which the second factor joins by its upper cup. -/
theorem crossCup_mul_self_paired : (crossCup * crossCup).Paired (.inl 2) (.inl 3) := by
  have hs : Stacked crossCup crossCup (.inl 2) (.inl 3) :=
    .trans _ _ _ (.rel _ _ (.first (.inl 2) (.inr 0) (by decide)))
      (.trans _ _ _ (.rel _ _ (.second (.inl 0) (.inl 1) (by decide)))
        (.rel _ _ (.first (.inr 1) (.inl 3) (by decide))))
  exact ((stack_connected_iff crossCup crossCup _ _).2 hs).resolve_left (by decide)

theorem crossCup_mul_self_ne : crossCup * crossCup ≠ crossCup := fun h => by
  have hp := crossCup_mul_self_paired
  rw [h] at hp
  exact absurd hp (by decide)

theorem patternGlue_crossCup : patternGlue crossCup crossCup = crossCup :=
  patternGlue_eq rfl rfl

/-- `J₂` from the ladder with no step (also known from commutativity). -/
theorem hasRootFamily_jones_two : HasRootFamily (Diagram 2) :=
  (hasRootFamily_jones_iff 2).2
    (exists_jonesHookRootFamily (k := 0) (rankLossInput_of_le_one (by norm_num)))

/-- The rank-loss input of `J₄` is not vacuous: its level `0` is a real step. -/
theorem rankLossInput_two_level_zero : 2 * (0 + 1) + 2 % 2 ≤ 2 := by norm_num

end MonoidProduct.Jones.RankLadderChecks
