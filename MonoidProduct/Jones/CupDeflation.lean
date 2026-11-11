/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.CupInflation
import MonoidProduct.Jones.CupBlocks

/-! # Contracting specified upper and lower cups

Any diagram with the specified two adjacent cups contracts to a unique
smaller diagram. Reconstruction is exact and rank is preserved. In
particular, rank and the positions of its two cups characterize a one-cup
diagram; the symmetric special case is the standard hook.
-/

namespace MonoidProduct.Jones.Diagram

variable {n : ℕ}

private theorem lower_gap_pair (d : Diagram (n + 2)) (b : Fin (n + 1))
    (hb : d.Paired (.inr (columnLeft b)) (.inr (columnRight b))) :
    d.mate (cupLeft (lowerCupGap b)) = cupRight (lowerCupGap b) := by
  rw [cupLeft_lowerCupGap, cupRight_lowerCupGap]
  exact d.paired_symm hb

private theorem removed_upper_pair (d : Diagram (n + 2)) (a b : Fin (n + 1))
    (ha : d.Paired (.inl (columnLeft a)) (.inl (columnRight a)))
    (hb : d.Paired (.inr (columnLeft b)) (.inr (columnRight b))) :
    (d.removeCup (lowerCupGap b) (lower_gap_pair d b hb)).mate (cupLeft (upperCupGap a)) =
      cupRight (upperCupGap a) := by
  apply cupSkip_injective (lowerCupGap b)
  rw [cupSkip_removeCup_mate, cupSkip_upperCupGap_left, cupSkip_upperCupGap_right]
  exact ha

/-- Contract a specified adjacent upper cup and lower cup, leaving a concrete
planar diagram on two fewer strands. -/
def deflateCups (d : Diagram (n + 2)) (a b : Fin (n + 1))
    (ha : d.Paired (.inl (columnLeft a)) (.inl (columnRight a)))
    (hb : d.Paired (.inr (columnLeft b)) (.inr (columnRight b))) : Diagram n :=
  (d.removeCup (lowerCupGap b) (lower_gap_pair d b hb)).removeCup
    (upperCupGap a) (removed_upper_pair d a b ha hb)

/-- Reinsert both removed cups to recover the original diagram exactly. -/
@[simp] theorem inflateCups_deflateCups (d : Diagram (n + 2)) (a b : Fin (n + 1))
    (ha : d.Paired (.inl (columnLeft a)) (.inl (columnRight a)))
    (hb : d.Paired (.inr (columnLeft b)) (.inr (columnRight b))) :
    (d.deflateCups a b ha hb).inflateCups a b = d := by
  unfold deflateCups inflateCups
  rw [insertCup_removeCup, insertCup_removeCup]

/-- Removing newly inserted upper and lower cups recovers the middle diagram. -/
@[simp] theorem deflateCups_inflateCups (d : Diagram n) (a b : Fin (n + 1)) :
    (d.inflateCups a b).deflateCups a b (d.inflateCups_upper_cup a b)
      (d.inflateCups_lower_cup a b) = d := by
  apply inflateCups_injective a b
  exact inflateCups_deflateCups _ _ _ _ _

/-- Contracting the two specified cups preserves the exact through-string rank. -/
@[simp] theorem rank_deflateCups (d : Diagram (n + 2)) (a b : Fin (n + 1))
    (ha : d.Paired (.inl (columnLeft a)) (.inl (columnRight a)))
    (hb : d.Paired (.inr (columnLeft b)) (.inr (columnRight b))) :
    (d.deflateCups a b ha hb).rank = d.rank := by
  rw [← rank_inflateCups _ a b, inflateCups_deflateCups]

/-- Pairing in the contracted middle diagram is exactly original pairing
between surviving endpoints. -/
theorem deflateCups_paired_iff (d : Diagram (n + 2)) (a b : Fin (n + 1))
    (ha : d.Paired (.inl (columnLeft a)) (.inl (columnRight a)))
    (hb : d.Paired (.inr (columnLeft b)) (.inr (columnRight b))) (u v : Endpoint n) :
    (d.deflateCups a b ha hb).Paired u v ↔
      d.Paired (inflationEndpoint a b u) (inflationEndpoint a b v) := by
  have h := inflateCups_paired_iff (d.deflateCups a b ha hb) a b u v
  rw [inflateCups_deflateCups] at h
  exact h.symm

/-- The smaller middle diagram between two specified cups is unique. -/
theorem existsUnique_inflateCups (d : Diagram (n + 2)) (a b : Fin (n + 1))
    (ha : d.Paired (.inl (columnLeft a)) (.inl (columnRight a)))
    (hb : d.Paired (.inr (columnLeft b)) (.inr (columnRight b))) :
    ∃! e : Diagram n, e.inflateCups a b = d := by
  refine ⟨d.deflateCups a b ha hb, inflateCups_deflateCups d a b ha hb, ?_⟩
  intro e he
  apply inflateCups_injective a b
  exact he.trans (inflateCups_deflateCups d a b ha hb).symm

/-- A diagram of rank `n` on `n+2` strands with the named upper and lower cups
is the concrete one-cup diagram at exactly those positions. -/
theorem eq_oneCup_of_rank_and_cups (d : Diagram (n + 2)) (a b : Fin (n + 1))
    (hr : d.rank = n)
    (ha : d.Paired (.inl (columnLeft a)) (.inl (columnRight a)))
    (hb : d.Paired (.inr (columnLeft b)) (.inr (columnRight b))) : d = oneCup a b := by
  have he : d.deflateCups a b ha hb = identity n :=
    (rank_eq_iff_identity _).1 ((rank_deflateCups d a b ha hb).trans hr)
  rw [← inflateCups_deflateCups d a b ha hb, he]
  rfl

/-- A one-cup diagram with coincident upper and lower cup positions is exactly
the already-defined standard hook, not a new abstract generator. -/
theorem oneCup_self_eq_hook (a : Fin (n + 1)) :
    oneCup a a = hook (n + 2) a.val (by omega) := by
  symm
  apply eq_oneCup_of_rank_and_cups
  · rw [rank_hook]
    omega
  · exact hook_upper_cup _
  · exact hook_lower_cup _

end MonoidProduct.Jones.Diagram
