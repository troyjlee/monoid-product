import MonoidProduct.Tropical.PureWidthRecurrence
import MonoidProduct.Tropical.ParametricThresholdAllLengths
import MonoidProduct.Tropical.WidthCanonicalTablePaid
import MonoidProduct.Tropical.WidthParametricPathInstances

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Tropical.LocalQuery.PureWidth
open QuantumQueryComplexity WidthParametricPayload GenericScalar

/-- Alphabet-uniform paid records and original-path readouts at a fixed width. -/
structure Uniform (k : ℕ) where
  output : ∀ (S : Type) [Fintype S] [DecidableEq S], SmallerOutput S k
  readout : ∀ (S : Type) [Fintype S] [DecidableEq S], PathReadout (output S)
  bound : ∀ (S : Type) [Fintype S] [DecidableEq S], (output S).coefficient ≤ coefficient k

/-- Projecting the matrix from the genuinely paid record charges its output mask. -/
theorem Uniform.full {k : ℕ} (U : Uniform k)
    {S : Type} [Fintype S] [DecidableEq S] {letter : S → TMat (k + 3)}
    (hL : ∀ a, IsPure (letter a)) (n : ℕ) :
    HasDual (linProd letter n) (2 * coefficient k * Real.sqrt n) := by
  classical
  have h := ((U.output S).factor (m := n) (letter := letter) hL).postcomp_of_determined
    (mul_nonneg (U.output S).nonneg (Real.sqrt_nonneg _))
    ((U.output S).determines (letter := letter))
  apply h.mono
  have hb := mul_le_mul_of_nonneg_right (U.bound S) (Real.sqrt_nonneg (n : ℝ))
  nlinarith

/-- Same-width thresholds are constructed from the previous output on the
identity-extended alphabet, not assumed as a second induction hypothesis. -/
theorem Uniform.threshold {k : ℕ} (U : Uniform k)
    {S : Type} [Fintype S] [DecidableEq S] {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (n : ℕ) (τ : ℝ) :
    HasDual (fun x => decide ((τ : Trop) < linProd letter n x 0 (Fin.last (k + 3))))
      ((2 * 81894400328 * coefficient k) * Real.sqrt n) := by
  classical
  have h := ParametricThresholdAllLengths.hasDual (U.output (Option S))
    (U.readout (Option S)) hL τ n
  apply h.mono
  unfold ParametricThresholdAllLengths.dualConstant ParametricThresholdDyadic.dualConstant
  have hb := mul_le_mul_of_nonneg_right (U.bound (Option S)) (Real.sqrt_nonneg (n : ℝ))
  nlinarith

/-- Both semantic factors are now actual consequences of the smaller output. -/
noncomputable def Uniform.factors {k : ℕ} (U : Uniform k) : Factors (k + 1) :=
  Factors.of_smaller (2 * coefficient k) (2 * 81894400328 * coefficient k)
    (by have := coefficient_nonneg k; positivity)
    (by have := coefficient_nonneg k; positivity)
    U.full U.threshold

/-- The concrete retained successor respects the explicit affine recurrence. -/
theorem Uniform.successor_bound {k : ℕ} (U : Uniform k)
    (S : Type) [Fintype S] [DecidableEq S] :
    (canonicalSuccessor (U.output S) U.factors).coefficient ≤ coefficient (k + 1) := by
  change canonicalRecordConstant (U.output S) U.factors ≤ _
  have hf := fullDualConstant_le_affine U.factors
  have hs : scalarDualConstant U.factors ≤ fullDualConstant U.factors := by
    unfold fullDualConstant
    linarith [U.factors.proper_nonneg, scalarDualConstant_nonneg U.factors]
  have hb := U.bound S
  have hc := coefficient_nonneg k
  unfold canonicalRecordConstant
  rw [coefficient]
  change fullDualConstant U.factors ≤
    affineStepConstant * (1 + 4 * (2 * coefficient k) +
      2 * 81894400328 * coefficient k) at hf
  norm_num [affineStepConstant] at hf
  simp only [stepConstant]
  nlinarith

/-- Actual all-width induction. Each step derives its same-width threshold
from the previous paid canonical output and then constructs the next output. -/
noncomputable def uniform : (k : ℕ) → Uniform k
  | 0 => {
      output := fun _ => canonicalThree
      readout := fun _ => canonicalThreePathReadout
      bound := fun _ => by
        intro _ _
        change WidthThree.fullDualConstant ≤ 1 + WidthThree.fullDualConstant
        linarith }
  | k + 1 => {
      output := fun S => canonicalSuccessor ((uniform k).output S) (uniform k).factors
      readout := fun S => canonicalSuccessorReadout ((uniform k).readout S) (uniform k).factors
      bound := fun S => (uniform k).successor_bound S }

open Classical in
/-- The retained canonical records themselves satisfy a single-exponential
square-root bound, before projecting to the matrix. -/
theorem record_hasDual (k : ℕ) {S : Type} [Fintype S] [DecidableEq S]
    {letter : S → TMat (k + 3)} (hL : ∀ a, IsPure (letter a)) (n : ℕ) :
    HasDual (((uniform k).output S).record (m := n) letter)
      (((coefficient 0 + 3) * (stepConstant + 2) ^ k) * Real.sqrt n) := by
  classical
  apply (((uniform k).output S).factor (m := n) hL).mono
  exact mul_le_mul_of_nonneg_right
    (((uniform k).bound S).trans (coefficient_le_exponential k)) (Real.sqrt_nonneg _)

/-- Unconditional single-exponential square-root dual bound for every pure
finite alphabet and every word length. -/
theorem full_hasDual {k : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    {letter : S → TMat (k + 3)} (hL : ∀ a, IsPure (letter a)) (n : ℕ) :
    HasDual (linProd letter n)
      ((2 * (coefficient 0 + 3) * (stepConstant + 2) ^ k) * Real.sqrt n) := by
  apply ((uniform k).full hL n).mono
  have h := mul_le_mul_of_nonneg_right (coefficient_le_exponential k)
    (Real.sqrt_nonneg (n : ℝ))
  nlinarith

/-- The bounded-error quantum query bound has one universal exponential in
width, independently of alphabet cardinality and numerical precision. -/
theorem full_qQueryOn_upper {k : ℕ} {S X : Type} [Fintype S] [DecidableEq S]
    [Fintype X] [DecidableEq X] {letter : S → TMat (k + 3)}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (read : X → Fin n → S) :
    (qQueryOn read (fun x => linProd letter n (read x)) (1 / 3) : ℝ) ≤
      (32768 * (coefficient 0 + 3) * (stepConstant + 2) ^ k) * Real.sqrt n := by
  have hc := coefficient_nonneg 0
  have h := qQueryOn_third_le_of_hasDualOn_hom
    ((full_hasDual hL n).hasDualOn.comap read)
    (by unfold stepConstant; positivity)
  simp only [id_eq] at h
  convert h using 1
  ring

end MonoidProduct.Tropical.LocalQuery.PureWidth
