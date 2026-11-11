/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic

/-!
# Concrete Jones planar pairings

A diagram is a fixed-point-free involution of its actual boundary vertices,
with the usual no-interlacing condition for chords in cyclic boundary order.
Upper vertices occur from left to right, followed by lower vertices from right
to left. Thus the reversal pairing is the vertical identity diagram.

This module proves static connectivity and rank facts directly from that
model. It does not postulate a monoid operation, stacking laws, or the cup
 derivative formula. Those remain separate constructions.
-/

namespace MonoidProduct.Jones

/-- The concrete boundary-connectivity model of a planar Jones diagram.
`noncrossing` says that a vertex inside a paired interval is paired inside it. -/
@[ext] structure Diagram (n : ℕ) where
  mate : Fin (2 * n) → Fin (2 * n)
  involutive : Function.Involutive mate
  no_fixed : ∀ v, mate v ≠ v
  noncrossing : ∀ a b, a < b → b < mate a → a < mate b ∧ mate b < mate a

namespace Diagram

variable {n : ℕ}

/-- Upper boundary position, counted from the left. -/
def upper (i : Fin n) : Fin (2 * n) := ⟨i.val, by omega⟩

/-- Lower boundary position, counted from the left in the rectangle. -/
def lower (i : Fin n) : Fin (2 * n) := ⟨2 * n - 1 - i.val, by omega⟩

@[simp] theorem upper_val (i : Fin n) : (upper i).val = i.val := rfl

@[simp] theorem lower_val (i : Fin n) : (lower i).val = 2 * n - 1 - i.val := rfl

/-- Every lower boundary index lies after all upper boundary indices. -/
theorem lower_ge (i : Fin n) : n ≤ (lower i).val := by simp; omega

/-- Upper and lower vertices are distinct, even at different positions. -/
theorem upper_ne_lower (i j : Fin n) : upper i ≠ lower j := by
  intro h
  have := congrArg Fin.val h
  have := lower_ge j
  simp only [upper_val] at *
  omega

/-- Pairing is injective because following a string twice returns to its start. -/
theorem mate_injective (d : Diagram n) : Function.Injective d.mate := d.involutive.injective

/-- Every specified connection can be followed in either direction. -/
theorem mate_eq_iff (d : Diagram n) (u v : Fin (2 * n)) :
    d.mate u = v ↔ d.mate v = u := by
  constructor <;> intro h
  · rw [← h, d.involutive]
  · rw [← h, d.involutive]

/-- There are only finitely many concrete planar diagrams at fixed width. -/
instance : Finite (Diagram n) := Finite.of_injective mate (by
  intro a b h
  exact Diagram.ext h)

/-- The vertical identity pairing joins position `i` in the two rows. -/
def identity (n : ℕ) : Diagram n where
  mate := Fin.rev
  involutive := Fin.rev_involutive
  no_fixed := by
    intro v h
    have := congrArg Fin.val h
    simp only [Fin.val_rev] at this
    omega
  noncrossing := by
    intro a b hab hba
    constructor
    · simp only [Fin.lt_def, Fin.val_rev] at *
      omega
    · simp only [Fin.lt_def, Fin.val_rev] at *
      omega

/-- The identity joins every upper point to the lower point in the same column. -/
@[simp] theorem identity_upper (i : Fin n) : (identity n).mate (upper i) = lower i := by
  apply Fin.ext
  simp only [identity, Fin.val_rev, upper_val, lower_val]
  omega

/-- The identity joins every lower point to the upper point in the same column. -/
@[simp] theorem identity_lower (i : Fin n) : (identity n).mate (lower i) = upper i := by
  rw [← identity_upper i, (identity n).involutive]

/-- Upper endpoints of through strings, as a finite set of physical columns. -/
def upperThrough (d : Diagram n) : Finset (Fin n) :=
  Finset.univ.filter fun i => n ≤ (d.mate (upper i)).val

/-- The rank is the number of actual strings joining the upper and lower rows. -/
def rank (d : Diagram n) : ℕ := d.upperThrough.card

/-- Rank cannot exceed the width of the rectangle. -/
theorem rank_le (d : Diagram n) : d.rank ≤ n := by
  simpa [rank, upperThrough] using Finset.card_le_card (Finset.filter_subset
    (fun i : Fin n => n ≤ (d.mate (upper i)).val) Finset.univ)

/-- Full rank means that each upper vertex belongs to a through string. -/
theorem rank_eq_iff (d : Diagram n) : d.rank = n ↔
    ∀ i : Fin n, n ≤ (d.mate (upper i)).val := by
  simpa [rank, upperThrough, Finset.filter_eq_self] using
    (Finset.card_eq_iff_eq_univ d.upperThrough)

/-- The vertical identity has full rank. -/
@[simp] theorem rank_identity (n : ℕ) : (identity n).rank = n := by
  apply (rank_eq_iff _).2
  intro i
  simpa using lower_ge i

/-- Through strings preserve left-to-right order. This is derived from the
boundary noncrossing condition, not included as an additional diagram axiom. -/
theorem through_order (d : Diagram n) {i j k l : Fin n}
    (hik : d.mate (upper i) = lower k) (hjl : d.mate (upper j) = lower l)
    (hij : i < j) : k < l := by
  have htop : upper i < upper j := hij
  have hmid : upper j < d.mate (upper i) := by
    rw [hik]
    have := lower_ge k
    change j.val < (lower k).val
    omega
  have h := (d.noncrossing _ _ htop hmid).2
  rw [hik, hjl] at h
  simp only [Fin.lt_def, lower_val] at h ⊢
  omega

/-- The lower column of a full-rank diagram's through string. -/
def throughMap (d : Diagram n) (h : d.rank = n) (i : Fin n) : Fin n :=
  ⟨2 * n - 1 - (d.mate (upper i)).val, by
    have hm := (rank_eq_iff d).1 h i
    have hb := (d.mate (upper i)).isLt
    omega⟩

/-- `throughMap` reads the actual partner in the concrete boundary pairing. -/
theorem mate_upper_eq_lower_throughMap (d : Diagram n) (h : d.rank = n) (i : Fin n) :
    d.mate (upper i) = lower (d.throughMap h i) := by
  apply Fin.ext
  simp only [lower_val, throughMap]
  have hb := (d.mate (upper i)).isLt
  omega

/-- The full-rank through map is increasing. -/
theorem throughMap_strictMono (d : Diagram n) (h : d.rank = n) :
    StrictMono (d.throughMap h) := by
  intro i j hij
  exact d.through_order (d.mate_upper_eq_lower_throughMap h i)
    (d.mate_upper_eq_lower_throughMap h j) hij

/-- Full-rank through strings stay in their original columns. -/
theorem throughMap_eq_self (d : Diagram n) (h : d.rank = n) (i : Fin n) :
    d.throughMap h i = i := by
  have hm := d.throughMap_strictMono h
  apply le_antisymm
  · have hr := ((Fin.rev_strictAnti.comp_strictMono hm).comp Fin.rev_strictAnti).id_le
      (Fin.rev i)
    simpa using hr
  · exact hm.id_le i

/-- A planar diagram has full rank exactly when it is the vertical identity. -/
theorem rank_eq_iff_identity (d : Diagram n) : d.rank = n ↔ d = identity n := by
  constructor
  · intro h
    have hu (i : Fin n) : d.mate (upper i) = lower i := by
      rw [d.mate_upper_eq_lower_throughMap h i, d.throughMap_eq_self h i]
    apply Diagram.ext
    funext v
    by_cases hv : v.val < n
    · let i : Fin n := ⟨v.val, hv⟩
      have hi : upper i = v := by apply Fin.ext; rfl
      rw [← hi, hu i, identity_upper]
    · let i : Fin n := ⟨2 * n - 1 - v.val, by omega⟩
      have hi : lower i = v := by apply Fin.ext; simp only [lower_val, i]; omega
      rw [← hi, identity_lower]
      exact (d.mate_eq_iff _ _).1 (hu i)
  · rintro rfl
    exact rank_identity n

end Diagram
end MonoidProduct.Jones
