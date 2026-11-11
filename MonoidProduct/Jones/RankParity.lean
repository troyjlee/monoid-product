/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Rank

/-! # Rank parity and upper cups

The non-through upper vertices are paired by the actual mate involution.
Counting the two endpoints of each cup gives the parity restriction on rank.
-/

namespace MonoidProduct.Jones.Diagram

private theorem even_card_of_involution {α : Type*} [Fintype α] [LinearOrder α]
    (f : α → α) (hf : Function.Involutive f) (hne : ∀ x, f x ≠ x) :
    Even (Fintype.card α) := by
  classical
  have hcard : (Finset.univ.filter fun x => x < f x).card =
      (Finset.univ.filter fun x => ¬ x < f x).card := by
    apply Finset.card_bij (fun x _ => f x)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hf]
      exact not_lt_of_gt hx
    · intro x _ y _ h
      exact hf.injective h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨f y, ?_, hf y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hf]
      exact lt_of_le_of_ne (le_of_not_gt hy) (hne y)
  refine ⟨(Finset.univ.filter fun x => x < f x).card, ?_⟩
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset α)) (fun x => x < f x)
  rw [← hcard, Finset.card_univ] at h
  exact h.symm

variable {n : ℕ}

/-- Upper vertices belonging to cups rather than through strings. -/
def upperCupEndpoints (d : Diagram n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (d.mate (upper i)).val < n

/-- The upper row is partitioned into through endpoints and cup endpoints. -/
theorem rank_add_upperCupEndpoints_card (d : Diagram n) :
    d.rank + d.upperCupEndpoints.card = n := by
  simpa only [rank, upperThrough, upperCupEndpoints, not_le, Finset.card_univ,
    Fintype.card_fin] using
    Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin n => n ≤ (d.mate (upper i)).val)

private def cupMate (d : Diagram n) (i : d.upperCupEndpoints) : d.upperCupEndpoints :=
  let j : Fin n := ⟨(d.mate (upper i.val)).val, (Finset.mem_filter.mp i.property).2⟩
  ⟨j, by
    have hj : upper j = d.mate (upper i.val) := by apply Fin.ext; rfl
    simp only [upperCupEndpoints, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hj, d.involutive]
    exact i.val.isLt⟩

private theorem cupMate_upper (d : Diagram n) (i : d.upperCupEndpoints) :
    upper (cupMate d i).val = d.mate (upper i.val) := by apply Fin.ext; rfl

private theorem cupMate_involutive (d : Diagram n) : Function.Involutive (cupMate d) := by
  intro i
  apply Subtype.ext
  apply Fin.ext
  have h : upper (cupMate d (cupMate d i)).val = upper i.val :=
    (cupMate_upper d (cupMate d i)).trans
      ((congrArg d.mate (cupMate_upper d i)).trans (d.involutive _))
  simpa only [upper_val] using congrArg Fin.val h

private theorem cupMate_ne (d : Diagram n) (i : d.upperCupEndpoints) : cupMate d i ≠ i := by
  intro h
  have hu := cupMate_upper d i
  rw [h] at hu
  exact d.no_fixed (upper i.val) hu.symm

/-- Every upper cup accounts for exactly two upper vertices. -/
theorem even_upperCupEndpoints_card (d : Diagram n) : Even d.upperCupEndpoints.card := by
  simpa only [Fintype.card_coe] using
    even_card_of_involution (cupMate d) (cupMate_involutive d) (cupMate_ne d)

/-- The rank deficit is even: all lost upper endpoints occur in cups. -/
theorem even_rank_deficit (d : Diagram n) : Even (n - d.rank) := by
  have h := d.rank_add_upperCupEndpoints_card
  have he := d.even_upperCupEndpoints_card
  have : n - d.rank = d.upperCupEndpoints.card := by omega
  rwa [this]

/-- A diagram's rank has the parity of its width. -/
theorem rank_mod_two (d : Diagram n) : d.rank % 2 = n % 2 := by
  obtain ⟨k, hk⟩ := d.even_rank_deficit
  have hr := d.rank_le
  omega

/-- The minimum possible rank is zero in even width and one in odd width. -/
theorem mod_two_le_rank (d : Diagram n) : n % 2 ≤ d.rank := by
  rw [← d.rank_mod_two]
  exact Nat.mod_le _ _

/-- A nonidentity diagram loses at least two through strings. -/
theorem rank_add_two_le_of_ne_one (d : Diagram n) (hd : d ≠ 1) : d.rank + 2 ≤ n := by
  have hne : d.rank ≠ n := mt (d.rank_eq_iff_one.mp) hd
  have hr := d.rank_le
  have hp := d.rank_mod_two
  omega

end MonoidProduct.Jones.Diagram
