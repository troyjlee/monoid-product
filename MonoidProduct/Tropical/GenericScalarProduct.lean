import MonoidProduct.Tropical.GenericScalarAllLengths

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Conditional full matrix reconstruction from the constructed scalar
Proper entries and the constructed widest scalar determine the whole product.
This is an induction interface, not a proof that the threshold premises hold.
-/
namespace MonoidProduct.Tropical.GenericScalar
open QuantumQueryComplexity LocalQuery
variable {k : ℕ} (F : Factors k)
variable {S : Type} [Fintype S] [DecidableEq S]

/-- A matrix is determined by its proper entries and its full top. -/
theorem matrix_eq_of_proper_top {M N : TMat (k + 3)}
    (hp : properEntries M = properEntries N)
    (ht : M 0 (Fin.last (k + 2)) = N 0 (Fin.last (k + 2))) : M = N := by
  funext i j
  by_cases h : i = 0 ∧ j = Fin.last (k + 2)
  · rcases h with ⟨rfl, rfl⟩
    exact ht
  · have he := congrFun (congrFun hp i) j
    simpa only [properEntries, ite_eq_right h] using he

/-- The full-matrix coefficient includes the explicit final output mask. -/
noncomputable def fullDualConstant : ℝ :=
  2 * (F.properConstant + scalarDualConstant F)

/-- Full reconstruction has nonnegative cost. -/
theorem fullDualConstant_nonneg : 0 ≤ fullDualConstant F :=
  mul_nonneg (by norm_num) (add_nonneg F.proper_nonneg (scalarDualConstant_nonneg F))

/-- Actual proper factors and the constructed scalar factors give all matrix
entries at once, with an explicit factor two for their joint output mask. -/
theorem full_hasDual {letter : S → TMat (k + 3)}
    (hL : ∀ a, IsPure (letter a)) (n : ℕ) :
    HasDual (linProd letter n) (fullDualConstant F * Real.sqrt n) := by
  classical
  have hp := LocalQuery.hasDual_pair (F.proper hL n) (scalar_hasDual F hL n)
  have hd := hp.postcomp_of_determined
    (add_nonneg (mul_nonneg F.proper_nonneg (Real.sqrt_nonneg _))
      (mul_nonneg (scalarDualConstant_nonneg F) (Real.sqrt_nonneg _)))
    (g := linProd letter n)
    (fun _ _ he => matrix_eq_of_proper_top (congrArg Prod.fst he) (congrArg Prod.snd he))
  convert hd using 1
  unfold fullDualConstant
  ring

/-- The scalar coefficient is affine in the two genuine semantic input costs.
This identity does not assert any relation between costs at successive widths. -/
theorem scalarDualConstant_eq :
    scalarDualConstant F =
      48 * (96 * (64 * QuantumQueryComplexity.uniformExtractionConstant *
        (257 + 1024 * F.properConstant + 512 * F.realConstant)) +
          4 + 4 * F.realConstant) := by
  unfold scalarDualConstant powerDualConstant scalarOptimizerCoefficient
    nativeCapCoefficient crossingConstant thresholdConstant
  ring

/-- A concrete nonvacuous instance of the generic interface. The previous-width
matrix factors and the genuine width-four thresholds are already constructed. -/
noncomputable def pureFourFactors : Factors 1 :=
  Factors.of_smaller (2 * WidthThree.fullDualConstant)
    LocalQuery.PaidThresholdAllLengths.dualConstant
    (mul_nonneg (by norm_num) WidthThree.fullDualConstant_nonneg)
    LocalQuery.PaidThresholdAllLengths.dualConstant_nonneg
    (fun hL n => WidthThree.hasDual_widthThree hL n)
    (fun hL n τ => LocalQuery.PaidThresholdAllLengths.hasDual hL τ n)

/-- Regression: the generic native construction supplies unconditional factors
for the pure four-state matrix when fed its established semantic inputs. -/
theorem pureFour_full_hasDual {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (n : ℕ) :
    HasDual (linProd letter n) (fullDualConstant pureFourFactors * Real.sqrt n) :=
  full_hasDual pureFourFactors hL n

end MonoidProduct.Tropical.GenericScalar
