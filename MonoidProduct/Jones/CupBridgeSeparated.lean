/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.CupBridge

/-! # The separated branch of the Jones cup derivative

For disjoint middle cups the contracted product is a one-cup diagram on two
fewer strands. Its upper and lower indices are the explicit shifted indices
in the paper. Every asserted connection is proved by a path through the
actual stacked graph; no rank-only abstraction is used.
-/

namespace MonoidProduct.Jones.Diagram

variable {n : ℕ}

/-- The surviving upper cup's index after deleting the first middle cup. -/
def separatedUpper (b c : Fin (n + 3))
    (h : b.val + 2 ≤ c.val ∨ c.val + 2 ≤ b.val) : Fin (n + 1) :=
  ⟨if c.val < b.val then c.val else c.val - 2, by
    have hb := b.isLt
    have hc := c.isLt
    split_ifs <;> omega⟩

/-- The surviving lower cup's index after deleting the second middle cup. -/
def separatedLower (b c : Fin (n + 3))
    (h : b.val + 2 ≤ c.val ∨ c.val + 2 ≤ b.val) : Fin (n + 1) :=
  ⟨if b.val < c.val then b.val else b.val - 2, by
    have hb := b.isLt
    have hc := c.isLt
    split_ifs <;> omega⟩

private theorem skip_separated_upper_left (b c : Fin (n + 3))
    (h : b.val + 2 ≤ c.val ∨ c.val + 2 ≤ b.val) :
    columnSkip b (columnLeft (separatedUpper b c h)) = columnLeft c := by
  apply Fin.ext
  change CupIndex.skipVal b.val (if c.val < b.val then c.val else c.val - 2) = c.val
  unfold CupIndex.skipVal
  split_ifs <;> omega

private theorem skip_separated_upper_right (b c : Fin (n + 3))
    (h : b.val + 2 ≤ c.val ∨ c.val + 2 ≤ b.val) :
    columnSkip b (columnRight (separatedUpper b c h)) = columnRight c := by
  apply Fin.ext
  change CupIndex.skipVal b.val ((if c.val < b.val then c.val else c.val - 2) + 1) = c.val + 1
  unfold CupIndex.skipVal
  split_ifs <;> omega

private theorem skip_separated_lower_left (b c : Fin (n + 3))
    (h : b.val + 2 ≤ c.val ∨ c.val + 2 ≤ b.val) :
    columnSkip c (columnLeft (separatedLower b c h)) = columnLeft b := by
  apply Fin.ext
  change CupIndex.skipVal c.val (if b.val < c.val then b.val else b.val - 2) = b.val
  unfold CupIndex.skipVal
  split_ifs <;> omega

private theorem skip_separated_lower_right (b c : Fin (n + 3))
    (h : b.val + 2 ≤ c.val ∨ c.val + 2 ≤ b.val) :
    columnSkip c (columnRight (separatedLower b c h)) = columnRight b := by
  apply Fin.ext
  change CupIndex.skipVal c.val ((if b.val < c.val then b.val else b.val - 2) + 1) = b.val + 1
  unfold CupIndex.skipVal
  split_ifs <;> omega

/-- Deleting two separated pairs commutes with the paper's adjusted indices.
This is the exact alignment of all remaining middle through endpoints. -/
theorem columnSkip_separated_commute (b c : Fin (n + 3))
    (h : b.val + 2 ≤ c.val ∨ c.val + 2 ≤ b.val) (i : Fin n) :
    columnSkip b (columnSkip (separatedUpper b c h) i) =
      columnSkip c (columnSkip (separatedLower b c h) i) := by
  apply Fin.ext
  change CupIndex.skipVal b.val
      (CupIndex.skipVal (if c.val < b.val then c.val else c.val - 2) i.val) =
    CupIndex.skipVal c.val
      (CupIndex.skipVal (if b.val < c.val then b.val else b.val - 2) i.val)
  unfold CupIndex.skipVal
  split_ifs <;> omega

private theorem separated_upper_path (a b c z : Fin (n + 3))
    (h : b.val + 2 ≤ c.val ∨ c.val + 2 ≤ b.val) :
    Stacked (oneCup a b) (oneCup c z)
      (.inl (columnSkip a (columnLeft (separatedUpper b c h))))
      (.inl (columnSkip a (columnRight (separatedUpper b c h)))) := by
  have hfirst := oneCup_through a b (columnLeft (separatedUpper b c h))
  have hlast := (oneCup a b).paired_symm (oneCup_through a b (columnRight (separatedUpper b c h)))
  rw [skip_separated_upper_left] at hfirst
  rw [skip_separated_upper_right] at hlast
  exact .trans _ _ _ (.rel _ _ (.first _ _ hfirst))
    (.trans _ _ _ (.rel _ _ (.second _ _ ((identity (n + 2)).inflateCups_upper_cup c z)))
      (.rel _ _ (.first _ _ hlast)))

private theorem separated_lower_path (a b c z : Fin (n + 3))
    (h : b.val + 2 ≤ c.val ∨ c.val + 2 ≤ b.val) :
    Stacked (oneCup a b) (oneCup c z)
      (.inr (columnSkip z (columnLeft (separatedLower b c h))))
      (.inr (columnSkip z (columnRight (separatedLower b c h)))) := by
  have hfirst := (oneCup c z).paired_symm (oneCup_through c z (columnLeft (separatedLower b c h)))
  have hlast := oneCup_through c z (columnRight (separatedLower b c h))
  rw [skip_separated_lower_left] at hfirst
  rw [skip_separated_lower_right] at hlast
  exact .trans _ _ _ (.rel _ _ (.second _ _ hfirst))
    (.trans _ _ _ (.rel _ _ (.first _ _ ((identity (n + 2)).inflateCups_lower_cup a b)))
      (.rel _ _ (.second _ _ hlast)))

private theorem separated_through_path (a b c z : Fin (n + 3))
    (h : b.val + 2 ≤ c.val ∨ c.val + 2 ≤ b.val) (i : Fin n) :
    Stacked (oneCup a b) (oneCup c z)
      (.inl (columnSkip a (columnSkip (separatedUpper b c h) i)))
      (.inr (columnSkip z (columnSkip (separatedLower b c h) i))) := by
  have hfirst := oneCup_through a b (columnSkip (separatedUpper b c h) i)
  have hlast := oneCup_through c z (columnSkip (separatedLower b c h) i)
  rw [columnSkip_separated_commute] at hfirst
  exact stacked_through _ _ hfirst hlast

private theorem columnLeft_ne_columnRight (a : Fin (n + 1)) : columnLeft a ≠ columnRight a := by
  intro h
  have he := congrArg Fin.val h
  change a.val = a.val + 1 at he
  omega

/-- Contracting the two outer cups of a separated-cup product leaves exactly
the one-cup diagram with the paper's shifted upper and lower indices. -/
theorem deflate_oneCup_mul_of_separated (a b c z : Fin (n + 3))
    (h : b.val + 2 ≤ c.val ∨ c.val + 2 ≤ b.val) :
    (oneCup a b * oneCup c z).deflateCups a z
      (paired_upper_mul _ _ ((identity (n + 2)).inflateCups_upper_cup a b))
      (paired_lower_mul _ _ ((identity (n + 2)).inflateCups_lower_cup c z)) =
      oneCup (separatedUpper b c h) (separatedLower b c h) := by
  apply eq_oneCup_of_connections
  · apply (deflateCups_paired_iff _ _ _ _ _ _ _).2
    have hc := (stack_connected_iff _ _ _ _).2 (separated_upper_path a b c z h)
    apply hc.resolve_left
    intro he
    exact columnLeft_ne_columnRight _ (columnSkip_injective a (Sum.inl.inj he))
  · apply (deflateCups_paired_iff _ _ _ _ _ _ _).2
    have hc := (stack_connected_iff _ _ _ _).2 (separated_lower_path a b c z h)
    apply hc.resolve_left
    intro he
    exact columnLeft_ne_columnRight _ (columnSkip_injective z (Sum.inr.inj he))
  · intro i
    apply (deflateCups_paired_iff _ _ _ _ _ _ _).2
    have hc := (stack_connected_iff _ _ _ _).2 (separated_through_path a b c z h i)
    exact hc.resolve_left (by intro he; cases he)

/-- The separated branch of the concrete Jones cup derivative, with the
outer cup insertions retained and the smaller middle one-cup diagram explicit. -/
theorem oneCup_mul_of_separated (a b c z : Fin (n + 3))
    (h : b.val + 2 ≤ c.val ∨ c.val + 2 ≤ b.val) :
    oneCup a b * oneCup c z =
      (oneCup (separatedUpper b c h) (separatedLower b c h)).inflateCups a z := by
  have he := congrArg (fun d : Diagram (n + 2) => d.inflateCups a z)
    (deflate_oneCup_mul_of_separated a b c z h)
  exact (inflateCups_deflateCups _ _ _ _ _).symm.trans he

/-- Separated middle cups lose exactly two additional through strings. -/
theorem rank_oneCup_mul_of_separated (a b c z : Fin (n + 3))
    (h : b.val + 2 ≤ c.val ∨ c.val + 2 ≤ b.val) :
    (oneCup a b * oneCup c z).rank = n := by
  rw [oneCup_mul_of_separated a b c z h, rank_inflateCups, rank_oneCup]

end MonoidProduct.Jones.Diagram
