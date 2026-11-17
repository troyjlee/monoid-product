/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.KrohnRhodes.ResetWreath

/-!
# Regressions for reset wreath products and the lowest-bit split

The cascades on one and two bits have `3` and `27` elements, and an explicit non-idempotent
two-bit cascade map splits as the reset to `true` of bit `0` with the coefficients `const true`
and `const false` on bit `1`. The left- and right-action reset wreath products differ.
-/

namespace MonoidProduct.KrohnRhodes.ResetWreathChecks

theorem card_resetCascade_one : Nat.card (resetCascade 1) = 3 := by
  rw [card_resetCascade_succ, card_resetCascade_zero]
  norm_num

theorem card_resetCascade_two : Nat.card (resetCascade 2) = 27 := by
  rw [card_resetCascade_succ, card_resetCascade_one]
  norm_num

/-- Bit `0` is reset to `true`, bit `1` to the negation of the old bit `0`. -/
def twoBitMap : Function.End (Fin 2 → Bool) := fun x => ![true, !x 0]

theorem twoBitMap_mem : twoBitMap ∈ resetCascade 2 := by
  refine (mem_cascade _).2 fun i => ?_
  fin_cases i
  · exact ⟨fun _ => some true, fun _ _ _ => rfl, fun _ => rfl⟩
  · exact ⟨fun x => some (!x 0), fun x y h => by dsimp only; rw [h 0 (by decide)], fun _ => rfl⟩

theorem twoBitMap_not_idempotent : twoBitMap * twoBitMap ≠ twoBitMap := fun h =>
  Bool.false_ne_true (congrFun (congrFun h fun _ => false) 1)

/-- The split of `twoBitMap`, by `resetCascadeSuccEquiv_spec` at `Fin.cons y x`. -/
private theorem twoBitMap_split (y : Bool) (x : Fin 1 → Bool) :
    true = (resetCascadeSuccEquiv 1 ⟨twoBitMap, twoBitMap_mem⟩).reset.act y ∧
      (!y) = ((resetCascadeSuccEquiv 1 ⟨twoBitMap, twoBitMap_mem⟩).coeff y :
        Function.End (Fin 1 → Bool)) x 0 := by
  have h := resetCascadeSuccEquiv_spec 1 ⟨twoBitMap, twoBitMap_mem⟩ (Fin.cons y x)
  exact ⟨by simpa [twoBitMap] using congrFun h 0, by simpa [twoBitMap] using congrFun h 1⟩

theorem twoBitMap_reset :
    (resetCascadeSuccEquiv 1 ⟨twoBitMap, twoBitMap_mem⟩).reset = Reset.reset1 := by
  have h := (twoBitMap_split false fun _ => false).1
  revert h
  cases (resetCascadeSuccEquiv 1 ⟨twoBitMap, twoBitMap_mem⟩).reset <;> decide

theorem twoBitMap_coeff_false :
    ((resetCascadeSuccEquiv 1 ⟨twoBitMap, twoBitMap_mem⟩).coeff false :
      Function.End (Fin 1 → Bool)) = fun _ _ => true := by
  funext x i
  rw [Subsingleton.elim i 0]
  exact (twoBitMap_split false x).2.symm

theorem twoBitMap_coeff_true :
    ((resetCascadeSuccEquiv 1 ⟨twoBitMap, twoBitMap_mem⟩).coeff true :
      Function.End (Fin 1 → Bool)) = fun _ _ => false := by
  funext x i
  rw [Subsingleton.elim i 0]
  exact (twoBitMap_split true x).2.symm

/-- The left- and right-action products already differ on the resets. -/
theorem resetWreath_mul_reset_ne :
    (⟨1, Reset.reset0⟩ * ⟨1, Reset.reset1⟩ : ResetWreath (Function.End Bool)).reset ≠
      (⟨1, Reset.reset0⟩ * ⟨1, Reset.reset1⟩ : RightResetWreath (Function.End Bool)).reset := by
  decide

end MonoidProduct.KrohnRhodes.ResetWreathChecks
