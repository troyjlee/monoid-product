/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.CupDeflation

/-! # The identity cases of the cup derivative bridge

When the two middle cup positions coincide or are adjacent, every surviving
through string crosses the middle by an explicit path. Consequently the
product of two one-cup diagrams retains just the two outer cups. This proves
the identity branch of the paper's bridge formula at the level of concrete
square diagrams, without assuming a rectangular composition calculus.
-/

namespace MonoidProduct.Jones.Diagram

variable {n : ℕ}

/-- Named cups and all order-preserving surviving through strings uniquely
characterize the corresponding one-cup diagram. -/
theorem eq_oneCup_of_connections (d : Diagram (n + 2)) (a b : Fin (n + 1))
    (ha : d.Paired (.inl (columnLeft a)) (.inl (columnRight a)))
    (hb : d.Paired (.inr (columnLeft b)) (.inr (columnRight b)))
    (ht : ∀ i : Fin n, d.Paired (.inl (columnSkip a i)) (.inr (columnSkip b i))) :
    d = oneCup a b := by
  apply eq_oneCup_of_rank_and_cups d a b _ ha hb
  apply Nat.le_antisymm
  · have h := (d.deflateCups a b ha hb).rank_le
    rwa [rank_deflateCups] at h
  · let f : Fin n → d.upperThrough := fun i => ⟨columnSkip a i, d.mem_upperThrough_of_paired (ht i)⟩
    have hf : Function.Injective f := by
      intro i j he
      exact columnSkip_injective a (congrArg Subtype.val he)
    simpa only [Fintype.card_fin, Fintype.card_coe, rank] using Fintype.card_le_of_injective f hf

private theorem oneCup_stacked_through_of_close (a b c z : Fin (n + 1))
    (hbc : b.val ≤ c.val + 1) (hcb : c.val ≤ b.val + 1) (i : Fin n) :
    Stacked (oneCup a b) (oneCup c z) (.inl (columnSkip a i)) (.inr (columnSkip z i)) := by
  have hfirst := oneCup_through a b i
  have hlast := oneCup_through c z i
  by_cases he : columnSkip b i = columnSkip c i
  · rw [he] at hfirst
    exact stacked_through _ _ hfirst hlast
  have hv : CupIndex.skipVal b.val i.val ≠ CupIndex.skipVal c.val i.val :=
    fun h => he (Fin.ext h)
  have hcases : (c.val = b.val + 1 ∧ i.val = b.val) ∨
      (b.val = c.val + 1 ∧ i.val = c.val) := by
    unfold CupIndex.skipVal at hv
    split_ifs at hv <;> omega
  rcases hcases with ⟨hpos, hi⟩ | ⟨hpos, hi⟩
  · have hx : columnSkip b i = columnRight c := by
      apply Fin.ext
      change CupIndex.skipVal b.val i.val = c.val + 1
      unfold CupIndex.skipVal
      split_ifs <;> omega
    have hm : columnLeft c = columnRight b := by apply Fin.ext; change c.val = b.val + 1; omega
    have hy : columnSkip c i = columnLeft b := by
      apply Fin.ext
      change CupIndex.skipVal c.val i.val = b.val
      unfold CupIndex.skipVal
      split_ifs <;> omega
    have hc : (oneCup c z).Paired (.inl (columnSkip b i)) (.inl (columnLeft c)) := by
      rw [hx]
      exact (oneCup c z).paired_symm ((identity n).inflateCups_upper_cup c z)
    have hb : (oneCup a b).Paired (.inr (columnLeft c)) (.inr (columnSkip c i)) := by
      rw [hm, hy]
      exact (oneCup a b).paired_symm ((identity n).inflateCups_lower_cup a b)
    exact .trans _ _ _ (.rel _ _ (.first _ _ hfirst))
      (.trans _ _ _ (.rel _ _ (.second _ _ hc))
        (.trans _ _ _ (.rel _ _ (.first _ _ hb)) (.rel _ _ (.second _ _ hlast))))
  · have hx : columnSkip b i = columnLeft c := by
      apply Fin.ext
      change CupIndex.skipVal b.val i.val = c.val
      unfold CupIndex.skipVal
      split_ifs <;> omega
    have hm : columnRight c = columnLeft b := by apply Fin.ext; change c.val + 1 = b.val; omega
    have hy : columnSkip c i = columnRight b := by
      apply Fin.ext
      change CupIndex.skipVal c.val i.val = b.val + 1
      unfold CupIndex.skipVal
      split_ifs <;> omega
    have hc : (oneCup c z).Paired (.inl (columnSkip b i)) (.inl (columnRight c)) := by
      rw [hx]
      exact (identity n).inflateCups_upper_cup c z
    have hb : (oneCup a b).Paired (.inr (columnRight c)) (.inr (columnSkip c i)) := by
      rw [hm, hy]
      exact (identity n).inflateCups_lower_cup a b
    exact .trans _ _ _ (.rel _ _ (.first _ _ hfirst))
      (.trans _ _ _ (.rel _ _ (.second _ _ hc))
        (.trans _ _ _ (.rel _ _ (.first _ _ hb)) (.rel _ _ (.second _ _ hlast))))

/-- Coincident or adjacent middle cups give the identity branch of the Jones
cup derivative: only the outer upper and lower cups remain in the product. -/
theorem oneCup_mul_of_close (a b c z : Fin (n + 1))
    (hbc : b.val ≤ c.val + 1) (hcb : c.val ≤ b.val + 1) :
    oneCup a b * oneCup c z = oneCup a z := by
  apply eq_oneCup_of_connections
  · exact paired_upper_mul _ _ ((identity n).inflateCups_upper_cup a b)
  · exact paired_lower_mul _ _ ((identity n).inflateCups_lower_cup c z)
  · intro i
    have h := (stack_connected_iff _ _ _ _).2
      (oneCup_stacked_through_of_close a b c z hbc hcb i)
    exact h.resolve_left (by intro he; cases he)

/-- Equal middle cup positions close an internal loop and leave the outer
one-cup diagram unchanged. -/
@[simp] theorem oneCup_mul_matching (a b z : Fin (n + 1)) :
    oneCup a b * oneCup b z = oneCup a z :=
  oneCup_mul_of_close a b b z (by omega) (by omega)

/-- Neighboring middle cup positions also leave exactly the two outer cups. -/
theorem oneCup_mul_adjacent (a b c z : Fin (n + 1))
    (h : b.val + 1 = c.val ∨ c.val + 1 = b.val) :
    oneCup a b * oneCup c z = oneCup a z :=
  oneCup_mul_of_close a b c z (by omega) (by omega)

/-- Contracting the two outer cups of a close-cup product gives the actual
vertical identity on the strip with two fewer strands. -/
theorem deflate_oneCup_mul_of_close (a b c z : Fin (n + 1))
    (hbc : b.val ≤ c.val + 1) (hcb : c.val ≤ b.val + 1) :
    (oneCup a b * oneCup c z).deflateCups a z
      (paired_upper_mul _ _ ((identity n).inflateCups_upper_cup a b))
      (paired_lower_mul _ _ ((identity n).inflateCups_lower_cup c z)) = identity n := by
  apply inflateCups_injective a z
  exact (inflateCups_deflateCups _ _ _ _ _).trans (oneCup_mul_of_close a b c z hbc hcb)

end MonoidProduct.Jones.Diagram
