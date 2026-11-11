import MonoidProduct.Tropical.ContextualDeletion
import MonoidProduct.Tropical.PureSwitching
set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-!
# Saturated pure products and contextual deletion

The widest switching value of an actual pure product supplies every interior
inequality required by simultaneous deletion. Thus a saturated block with a
small top entry can be replaced by its boundary entries in arbitrary contexts.
The same widest value supplies the self-cross inequalities used in the
adjacent-block reduction. No query construction is assumed here.
-/

namespace MonoidProduct.Tropical.Deletion

variable {k n : ℕ} {σ : Type} [Fintype σ]

/-- Weak saturation of the widest switch gives all strict interior deletion
inequalities for an actual pure product of dimension at least four. The
widest inner endpoints are state `1` and state `k + 2` in zero-based indexing.
All finiteness needed to cancel switching denominators is derived. -/
theorem pure_saturation_deletion_inequality {letter : σ → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin n → σ) (τ : ℝ)
    (hsat : (τ : Trop) ≤ switchingBound (linProd letter n x)
      0 (Fin.last (k + 3)) 1 ⟨k + 2, by omega⟩)
    {i j : Fin (k + 4)} (hi : 0 < i) (hij : i < j) (hj : j < Fin.last (k + 3)) :
    linProd letter n x i j + (τ : Trop) ≤
      linProd letter n x 0 j + linProd letter n x i (Fin.last (k + 3)) := by
  simp only [Fin.lt_def, Fin.val_zero, Fin.val_last] at hi hj
  exact pure_linProd_switchingBound_threshold hL x
    (p := 0) (a := 1) (i := i) (j := j)
    (b := ⟨k + 2, by omega⟩) (q := Fin.last (k + 3))
    (Fin.zero_le _) (by
      simpa only [Fin.le_def, Fin.val_one] using (show 1 ≤ i.val by omega))
    hij.le (by change j.val ≤ k + 2; omega) (by change k + 2 ≤ k + 3; omega) hsat

/-- A weakly saturated actual pure block whose top entry does not exceed the
threshold admits simultaneous contextual deletion. This discharges the
matrix inequalities in `lem:ut-delete` from the proved widest-switch theorem,
not from an assumed oracle or algorithmic recurrence. -/
theorem pure_saturation_context_gt_iff {letter : σ → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin n → σ)
    {L N : TMat (k + 4)} (hleft : IsUtri L) (hright : IsUtri N) (τ : ℝ)
    (htop : linProd letter n x 0 (Fin.last (k + 3)) ≤ (τ : Trop))
    (hsat : (τ : Trop) ≤ switchingBound (linProd letter n x)
      0 (Fin.last (k + 3)) 1 ⟨k + 2, by omega⟩) :
    (τ : Trop) < tmul (tmul L
      (boundaryDelete 0 (Fin.last (k + 3)) (linProd letter n x))) N
      0 (Fin.last (k + 3)) ↔
    (τ : Trop) < tmul (tmul L (linProd letter n x)) N 0 (Fin.last (k + 3)) := by
  classical
  apply boundaryDelete_context_gt_iff hleft
    (isUtri_linProd (fun a => (hL a).toIsUtri) n x) hright
    0 (Fin.last (k + 3)) τ htop
  intro i j hi hij hj
  exact pure_saturation_deletion_inequality hL x τ hsat hi hij hj

/-- Strict saturation gives a positive self-cross at every interior state
of an actual pure product, including any missing-entry cases automatically.
This supplies the matrix premise of the adjacent-cross scalar reduction. -/
theorem pure_saturation_selfCross {letter : σ → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin n → σ) (τ : ℝ)
    (hsat : (τ : Trop) < switchingBound (linProd letter n x)
      0 (Fin.last (k + 3)) 1 ⟨k + 2, by omega⟩)
    {t : Fin (k + 4)} (ht : 0 < t) (htlast : t < Fin.last (k + 3)) :
    (τ : Trop) < linProd letter n x 0 t + linProd letter n x t (Fin.last (k + 3)) := by
  simp only [Fin.lt_def, Fin.val_zero, Fin.val_last] at ht htlast
  apply lt_of_lt_of_le hsat
  exact pure_linProd_switchingBound_le_selfCross hL x
    (p := 0) (a := 1) (t := t) (b := ⟨k + 2, by omega⟩)
    (q := Fin.last (k + 3)) (Fin.zero_le _) (by
      simpa only [Fin.le_def, Fin.val_one] using (show 1 ≤ t.val by omega))
    (by change t.val ≤ k + 2; omega) (by change k + 2 ≤ k + 3; omega)

end MonoidProduct.Tropical.Deletion
