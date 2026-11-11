import MonoidProduct.Tropical.GenericScalarProduct

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Universal cost of the constructed scalar-to-product step
The native construction gives a dimension-independent affine cost transformer.
Its strict-threshold input remains explicit; no higher-width threshold bound or
recurrence is assumed to follow from the smaller product alone.
-/
namespace MonoidProduct.Tropical.GenericScalar
open QuantumQueryComplexity

/-- A deliberately loose universal affine envelope for the constructed full
matrix dual coefficient. This number is independent of dimension and alphabet. -/
def affineStepConstant : ℝ := 10000000000000

/-- The universal step constant is strictly positive. -/
theorem affineStepConstant_pos : 0 < affineStepConstant := by
  norm_num [affineStepConstant]

/-- The actual capped optimizer, cleanup and full-product reconstruction have
an affine cost in their two genuine semantic inputs, with a universal constant. -/
theorem fullDualConstant_le_affine {k : ℕ} (F : Factors k) :
    fullDualConstant F ≤ affineStepConstant * (1 + F.properConstant + F.realConstant) := by
  rw [fullDualConstant, scalarDualConstant_eq]
  norm_num [affineStepConstant, uniformExtractionConstant]
  nlinarith [F.proper_nonneg, F.real_nonneg]

/-- Full exact matrix factors with the universal affine envelope. This uses
the constructed native optimizer, rather than assuming any scalar solver. -/
theorem full_hasDual_affine {k : ℕ} (F : Factors k)
    {S : Type} [Fintype S] [DecidableEq S] {letter : S → TMat (k + 3)}
    (hL : ∀ a, IsPure (letter a)) (n : ℕ) :
    HasDual (linProd letter n)
      (affineStepConstant * (1 + F.properConstant + F.realConstant) * Real.sqrt n) :=
  (full_hasDual F hL n).mono
    (mul_le_mul_of_nonneg_right (fullDualConstant_le_affine F) (Real.sqrt_nonneg _))

/-- Native bounded-error complexity inherits the same dimension-independent
cost transformer on every finite promise and original read map. -/
theorem full_qQueryOn_upper_affine {k : ℕ} (F : Factors k)
    {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
    {letter : S → TMat (k + 3)} (hL : ∀ a, IsPure (letter a)) {n : ℕ}
    (read : X → Fin n → S) :
    (qQueryOn read (fun x => linProd letter n (read x)) (1 / 3) : ℝ) ≤
      (16384 * affineStepConstant * (1 + F.properConstant + F.realConstant)) * Real.sqrt n := by
  have hC : 0 ≤ affineStepConstant * (1 + F.properConstant + F.realConstant) :=
    mul_nonneg affineStepConstant_pos.le (by linarith [F.proper_nonneg, F.real_nonneg])
  have h := qQueryOn_third_le_of_hasDualOn_hom
    ((full_hasDual_affine F hL n).hasDualOn.comap read)
    (mul_nonneg hC (Real.sqrt_nonneg _))
  simpa only [mul_assoc, id_eq] using h

/-- When proper factors are derived from one-state-smaller full products,
the explicit cost is at most four times the universal affine envelope. The
same-width threshold cost is still an independent, indispensable input. -/
theorem smaller_step_hasDual {k : ℕ} (P T : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T)
    (smaller : ∀ {S : Type} [Fintype S] [DecidableEq S] {letter : S → TMat (k + 2)},
      (∀ a, IsPure (letter a)) → ∀ n,
      HasDual (linProd letter n) (P * Real.sqrt n))
    (threshold : ∀ {S : Type} [Fintype S] [DecidableEq S] {letter : S → TMat (k + 3)},
      (∀ a, IsPure (letter a)) → ∀ n (τ : ℝ),
      HasDual (fun x => decide ((τ : Trop) < linProd letter n x 0 (Fin.last (k + 2))))
        (T * Real.sqrt n))
    {S : Type} [Fintype S] [DecidableEq S] {letter : S → TMat (k + 3)}
    (hL : ∀ a, IsPure (letter a)) (n : ℕ) :
    HasDual (linProd letter n)
      ((4 * affineStepConstant) * (1 + P + T) * Real.sqrt n) := by
  let F := Factors.of_smaller P T hP hT smaller threshold
  apply (full_hasDual_affine F hL n).mono
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  change affineStepConstant * (1 + 4 * P + T) ≤ _
  have h := affineStepConstant_pos
  nlinarith

end MonoidProduct.Tropical.GenericScalar
