/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.AdjacentCups

/-!
# Vertical reflection and adjacent lower cups

`Diagram.flip` reflects a diagram top to bottom: on the cyclic boundary it conjugates the
partner map by the order reversal `v ↦ 2n - 1 - v`, which exchanges `upper i` and `lower i`.
Order reversal preserves the no-interlacing condition, so the result is again a planar
diagram.  Reflection is an involution, fixes the identity, and exchanges the rows of every
connection (`flip_paired_iff`).  Applied to `exists_adjacent_upper_cup_of_ne_one`, it gives an
adjacent lower cup in every nonidentity diagram (`exists_adjacent_lower_cup_of_ne_one`).
-/

namespace MonoidProduct.Jones.Diagram

variable {n : ℕ}

/-- The order reversal of the cyclic boundary, `v ↦ 2n - 1 - v`. -/
def reflect (v : Fin (2 * n)) : Fin (2 * n) := ⟨2 * n - 1 - v.val, by omega⟩

@[simp] private theorem reflect_val (v : Fin (2 * n)) : (reflect v).val = 2 * n - 1 - v.val :=
  rfl

@[simp] private theorem reflect_reflect (v : Fin (2 * n)) : reflect (reflect v) = v := by
  apply Fin.ext
  simp only [reflect_val]
  omega

private theorem reflect_lt_reflect {v w : Fin (2 * n)} : reflect v < reflect w ↔ w < v := by
  simp only [Fin.lt_def, reflect_val]
  omega

private theorem reflect_eq_iff {v w : Fin (2 * n)} : reflect v = w ↔ v = reflect w := by
  constructor
  · rintro rfl
    exact (reflect_reflect v).symm
  · rintro rfl
    exact reflect_reflect w

/-- Reflection exchanges the two rows of the row-labelled boundary. -/
private theorem boundary_swap (u : Endpoint n) : boundary u.swap = reflect (boundary u) := by
  cases u with
  | inl i =>
    apply Fin.ext
    simp only [Sum.swap_inl, boundary, lower_val, reflect_val, upper_val]
  | inr i =>
    apply Fin.ext
    simp only [Sum.swap_inr, boundary, lower_val, reflect_val, upper_val]
    omega

/-- **Vertical reflection** of a diagram. -/
def flip (d : Diagram n) : Diagram n where
  mate v := reflect (d.mate (reflect v))
  involutive := by
    intro v
    change reflect (d.mate (reflect (reflect (d.mate (reflect v))))) = v
    rw [reflect_reflect, d.involutive, reflect_reflect]
  no_fixed := by
    intro v h
    exact d.no_fixed (reflect v) (reflect_eq_iff.1 h)
  noncrossing := by
    intro a b hab hb
    have h₁ : d.mate (reflect a) < reflect b := by
      rw [← reflect_lt_reflect, reflect_reflect]
      exact hb
    have h₂ : reflect b < d.mate (d.mate (reflect a)) := by
      rw [d.involutive]
      exact reflect_lt_reflect.2 hab
    obtain ⟨h₃, h₄⟩ := d.noncrossing _ _ h₁ h₂
    rw [d.involutive] at h₄
    constructor
    · rw [← reflect_lt_reflect, reflect_reflect]
      exact h₄
    · exact reflect_lt_reflect.2 h₃

@[simp] theorem flip_mate (d : Diagram n) (v : Fin (2 * n)) :
    d.flip.mate v = reflect (d.mate (reflect v)) := rfl

@[simp] theorem flip_flip (d : Diagram n) : d.flip.flip = d := by
  apply Diagram.ext
  funext v
  simp only [flip_mate, reflect_reflect]

@[simp] theorem flip_one : (1 : Diagram n).flip = 1 := by
  apply Diagram.ext
  funext v
  apply Fin.ext
  simp only [flip_mate, one_eq_identity, identity, reflect_val, Fin.val_rev]
  omega

theorem flip_eq_one_iff (d : Diagram n) : d.flip = 1 ↔ d = 1 := by
  constructor
  · intro h
    rw [← flip_flip d, h, flip_one]
  · rintro rfl
    exact flip_one

/-- Reflection exchanges the two rows of every connection. -/
theorem flip_paired_iff (d : Diagram n) (u v : Endpoint n) :
    d.flip.Paired u v ↔ d.Paired u.swap v.swap := by
  unfold Paired
  rw [flip_mate, boundary_swap, boundary_swap, reflect_eq_iff]

/-- Every nonidentity diagram contains an adjacent lower cup. -/
theorem exists_adjacent_lower_cup_of_ne_one (d : Diagram n) (hd : d ≠ 1) :
    ∃ a b : Fin n, a.val + 1 = b.val ∧ d.Paired (.inr a) (.inr b) := by
  obtain ⟨a, b, hab, hp⟩ :=
    d.flip.exists_adjacent_upper_cup_of_ne_one (mt d.flip_eq_one_iff.1 hd)
  exact ⟨a, b, hab, (flip_paired_iff d _ _).1 hp⟩

end MonoidProduct.Jones.Diagram
