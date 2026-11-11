import MonoidProduct.Tropical.WidthParametricCoefficient
import MonoidProduct.Tropical.GenericCanonicalPath

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Canonical widest records from the constructed generic scalar optimizer
The actual capped optimizer supplies the perturbed scalar factor required by
canonical transport. Its original threshold/proper-factor hypotheses remain
explicit; no additional optimizer or witness-recovery premise is introduced.
-/
namespace MonoidProduct.Tropical.GenericScalar
open QuantumQueryComplexity LocalQuery
variable {k : ℕ} (F : Factors k)
variable {S : Type} [Fintype S] [DecidableEq S] {letter : S → TMat (k + 3)}

/-- Apply the actual generic scalar construction to the entire honest-tagged
perturbed alphabet, then pay for every original transition record. The sole
analytic inputs are those already recorded in Factors. -/
theorem canonicalTop_hasDual (hL : ∀ a, IsPure (letter a)) (n : ℕ) :
    HasDual (GenericCanonicalPath.transcript (n := n) letter)
      ((scalarDualConstant F + (k + 2 : ℕ)) * Real.sqrt n) :=
  GenericCanonicalPath.hasDual_transcript_sqrt hL (scalarDualConstant F)
    (scalar_hasDual F (GenericCanonicalPath.taggedLetter_pure hL n) n)

/-- The actual full matrix and complete canonical widest transcript. This
retains all queried raw fields; proper-entry canonical paths are not included
by this particular output definition. -/
noncomputable def matrixTopRecords {n : ℕ} (letter : S → TMat (k + 3))
    (x : Fin n → S) :=
  (linProd letter n x, GenericCanonicalPath.transcript letter x)

open Classical in
/-- Combining actual factors retains matrix values, the earliest widest
optimum descriptor and its paid original records. The costs are additive. -/
theorem matrixTopRecords_hasDual (hL : ∀ a, IsPure (letter a)) (n : ℕ) :
    HasDual (matrixTopRecords (n := n) letter)
      ((fullDualConstant F + scalarDualConstant F + (k + 2 : ℕ)) * Real.sqrt n) := by
  classical
  have h := hasDual_pair (full_hasDual F hL n) (canonicalTop_hasDual F hL n)
  convert h using 1 <;> first | rfl | ring

open Classical in
/-- Canonical widest recovery adds only the number of transitions to a
universal affine envelope; it introduces no multiplicative width penalty. -/
theorem matrixTopRecords_hasDual_affine (hL : ∀ a, IsPure (letter a)) (n : ℕ) :
    HasDual (matrixTopRecords (n := n) letter)
      ((2 * affineStepConstant * (1 + F.properConstant + F.realConstant) +
        (k + 2 : ℕ)) * Real.sqrt n) := by
  apply (matrixTopRecords_hasDual F hL n).mono
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hs : scalarDualConstant F ≤ fullDualConstant F := by
    unfold fullDualConstant
    linarith [F.proper_nonneg, scalarDualConstant_nonneg F]
  have hb := fullDualConstant_le_affine F
  nlinarith

open Classical in
/-- Native bounded-error matrix plus canonical widest-record output on any
finite original input promise. Same-width threshold factors are still explicit
in F; this is not an unconditional higher-width recurrence. -/
theorem matrixTopRecords_qQueryOn_upper {X : Type} [Fintype X] [DecidableEq X]
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (read : X → Fin n → S) :
    (qQueryOn read (fun x => matrixTopRecords letter (read x)) (1 / 3) : ℝ) ≤
      16384 * (2 * affineStepConstant * (1 + F.properConstant + F.realConstant) +
        (k + 2 : ℕ)) * Real.sqrt n := by
  have hC : 0 ≤ 2 * affineStepConstant * (1 + F.properConstant + F.realConstant) +
      (k + 2 : ℕ) := by
    have hp := affineStepConstant_pos
    have hf : 0 ≤ 1 + F.properConstant + F.realConstant := by
      linarith [F.proper_nonneg, F.real_nonneg]
    positivity
  have h := qQueryOn_third_le_of_hasDualOn_hom
    ((matrixTopRecords_hasDual_affine F hL n).hasDualOn.comap read)
    (mul_nonneg hC (Real.sqrt_nonneg _))
  simpa only [mul_assoc, id_eq] using h

end MonoidProduct.Tropical.GenericScalar
