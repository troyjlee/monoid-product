/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.LowerAction
import MonoidProduct.Jones.RankLadderChecks

/-!
# Regression checks for the partial-constant Jones action

* A rank-`p` diagram acts as a partial constant that need not be total: in `J₄` at `p = 2`,
  `crossCup` sends the lower pattern of `hookCup` to its own lower pattern
  (`lowerAction_crossCup_hookCup`), but is undefined at its own lower pattern
  (`lowerAction_crossCup_crossCup`), because `crossCup * crossCup` loses rank.
* The parity hypothesis of `lowerAction_eq_none_iff` cannot be dropped: `J₄` has no diagram of
  rank `1`, so `Q₁` is empty and the identity acts as the empty map although its rank is `4 ≥ 1`
  (`lowerAction_one_four_one`).
-/

namespace MonoidProduct.Jones.LowerActionChecks

open Diagram RankLadderChecks

theorem rank_hookCup : hookCup.rank = 2 := by decide

/-- The through strings of `hookCup` in the columns `2, 3` continue through `crossCup`. -/
theorem rank_hookCup_mul_crossCup : (hookCup * crossCup).rank = 2 := by
  have h2 : (hookCup * crossCup).Paired (.inl 2) (.inr 0) :=
    ((stack_connected_iff _ _ _ _).2 (stacked_through hookCup crossCup (j := 2)
      (by decide) (by decide))).resolve_left (by decide)
  have h3 : (hookCup * crossCup).Paired (.inl 3) (.inr 1) :=
    ((stack_connected_iff _ _ _ _).2 (stacked_through hookCup crossCup (j := 3)
      (by decide) (by decide))).resolve_left (by decide)
  have hsub : ({2, 3} : Finset (Fin 4)) ⊆ (hookCup * crossCup).upperThrough := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact mem_upperThrough_of_paired _ h2
    · rw [Finset.mem_singleton.mp hi]
      exact mem_upperThrough_of_paired _ h3
  have hle := Finset.card_le_card hsub
  have hr := rank_mul_le_right hookCup crossCup
  rw [rank_crossCup] at hr
  change ({2, 3} : Finset (Fin 4)).card ≤ (hookCup * crossCup).rank at hle
  have hc : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
  omega

/-- `crossCup * crossCup` has lost rank: its upper columns `2, 3` are joined. -/
theorem rank_crossCup_mul_self_ne : (crossCup * crossCup).rank ≠ 2 := by
  intro h
  have hu := upperPattern_mul_of_rank_eq (a := crossCup) (z := crossCup)
    (h.trans rank_crossCup.symm)
  have hs := (upperPattern_eq_some_iff (crossCup * crossCup) 2 3).2 crossCup_mul_self_paired
  rw [hu, upperPattern_crossCup] at hs
  exact absurd hs (by decide)

theorem lowerAction_crossCup_hookCup :
    lowerAction 2 crossCup (toLowerPattern hookCup rank_hookCup) =
      some (toLowerPattern crossCup rank_crossCup) := by
  rw [lowerAction_apply, dite_eq_left rank_hookCup_mul_crossCup]
  exact congrArg some (Subtype.ext (lowerPattern_mul_of_rank_eq
    (rank_hookCup_mul_crossCup.trans rank_crossCup.symm)))

theorem lowerAction_crossCup_crossCup :
    lowerAction 2 crossCup (toLowerPattern crossCup rank_crossCup) = none := by
  rw [lowerAction_apply, dite_eq_right rank_crossCup_mul_self_ne]

/-- `J₄` has no diagram of rank `1`. -/
theorem isEmpty_lowerPattern_four_one : IsEmpty (LowerPattern 4 1) :=
  ⟨fun s => by
    obtain ⟨d, hd, _⟩ := s.2
    have := rank_mod_two d
    omega⟩

theorem lowerAction_one_four_one (s : LowerPattern 4 1) : lowerAction 1 1 s = none :=
  (isEmpty_lowerPattern_four_one.false s).elim

theorem rank_one_four : (1 : Diagram 4).rank = 4 := rank_identity 4

end MonoidProduct.Jones.LowerActionChecks
