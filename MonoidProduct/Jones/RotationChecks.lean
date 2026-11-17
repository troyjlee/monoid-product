/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Rotation
import MonoidProduct.Jones.Flip
import MonoidProduct.Jones.CupInflation

/-!
# Regressions for the rotation of Jones diagrams

On three strands, rotation exchanges the two adjacent hooks `oneCup 0 0` and `oneCup 1 1`,
while the top-to-bottom reflection fixes each of them, so `Diagram.rotate` and `Diagram.flip`
are different involutions. The two hooks do not commute, and their product is fixed by rotation,
as `rotate_mul` predicts.
-/

namespace MonoidProduct.Jones.RotationChecks

open Diagram

/-- Rotation exchanges the two adjacent hooks of `J₃`. -/
theorem rotate_oneCup_zero :
    (Diagram.oneCup (n := 1) 0 0).rotate = Diagram.oneCup (n := 1) 1 1 := by
  apply Diagram.ext
  funext v
  revert v
  decide

/-- Reflection fixes the hook with both cups in the first two columns. -/
theorem flip_oneCup_zero :
    (Diagram.oneCup (n := 1) 0 0).flip = Diagram.oneCup (n := 1) 0 0 := by
  apply Diagram.ext
  funext v
  revert v
  decide

/-- Rotation and reflection are different involutions of `J₃`. -/
theorem rotate_ne_flip : ∃ d : Diagram 3, d.rotate ≠ d.flip := by
  refine ⟨Diagram.oneCup (n := 1) 0 0, ?_⟩
  rw [rotate_oneCup_zero, flip_oneCup_zero]
  intro h
  have := congrArg (fun d : Diagram 3 => d.mate 0) h
  revert this
  decide

/-- An upper cup of the top factor survives in the product. -/
private theorem mul_paired_of_upper_cup (d e : Diagram 3) {i j : Fin 3} (hij : i ≠ j)
    (h : d.Paired (.inl i) (.inl j)) : (d * e).Paired (.inl i) (.inl j) := by
  have hc := (stack_connected_iff d e _ _).2 (stacked_upper_cup d e h)
  rw [← mul_eq_stack] at hc
  exact hc.resolve_left (fun h' => hij (Sum.inl_injective h'))

/-- The two adjacent hooks of `J₃` do not commute. -/
theorem oneCup_mul_ne :
    Diagram.oneCup (n := 1) 0 0 * Diagram.oneCup (n := 1) 1 1 ≠
      Diagram.oneCup (n := 1) 1 1 * Diagram.oneCup (n := 1) 0 0 := by
  intro h
  have h₁ := mul_paired_of_upper_cup (Diagram.oneCup (n := 1) 0 0) (Diagram.oneCup (n := 1) 1 1)
    (i := 0) (j := 1) (by decide) (by decide)
  have h₂ := mul_paired_of_upper_cup (Diagram.oneCup (n := 1) 1 1) (Diagram.oneCup (n := 1) 0 0)
    (i := 1) (j := 2) (by decide) (by decide)
  rw [← h] at h₂
  have h₃ := paired_trans_eq _ h₁ h₂
  revert h₃
  decide

/-- `rotate_mul` on the two hooks: their product is fixed by rotation. -/
theorem rotate_mul_oneCup :
    (Diagram.oneCup (n := 1) 0 0 * Diagram.oneCup (n := 1) 1 1).rotate =
      Diagram.oneCup (n := 1) 0 0 * Diagram.oneCup (n := 1) 1 1 := by
  have h : (Diagram.oneCup (n := 1) 1 1).rotate = Diagram.oneCup (n := 1) 0 0 := by
    rw [← rotate_oneCup_zero, rotate_rotate]
  rw [rotate_mul, h, rotate_oneCup_zero]

/-- Rotation is not multiplicative: the order of the factors must be reversed. -/
theorem rotate_mul_ne_mul_rotate :
    (Diagram.oneCup (n := 1) 0 0 * Diagram.oneCup (n := 1) 1 1).rotate ≠
      (Diagram.oneCup (n := 1) 0 0).rotate * (Diagram.oneCup (n := 1) 1 1).rotate := by
  have h : (Diagram.oneCup (n := 1) 1 1).rotate = Diagram.oneCup (n := 1) 0 0 := by
    rw [← rotate_oneCup_zero, rotate_rotate]
  rw [rotate_mul_oneCup, h, rotate_oneCup_zero]
  exact oneCup_mul_ne

end MonoidProduct.Jones.RotationChecks
