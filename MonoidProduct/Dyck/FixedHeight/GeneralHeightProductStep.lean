import MonoidProduct.Dyck.FixedHeight.GeneralHeightDataExtend
import MonoidProduct.Dyck.FixedHeight.GeneralProductTransferRoot

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual full-product step of the simultaneous height induction -/
namespace MonoidProduct.FixedHeight
open GeneralTerminal GeneralSamplerStage QuantumQueryComplexity

/-- The explicit arbitrary-alphabet full-product coefficient obtained from the
actual lower-height physical sampler and exact boundary continuation. -/
noncomputable def heightProductCoefficient (h t : ℕ) (H : ℝ) : ℝ :=
  12 * (t + 2 : ℝ)^2 * atomicWidth (t + 1) *
    productBoundaryBudget
      (denseProductChargeCoefficient t (carrierTierLower h (t + 1))
        (carrierTierUpper h (t + 1)) t (heightLogDegree t) ((t + 2)^2) * H)
      (samplerNu t / 2)

/-- The physical full-product step uses only the retained lower objects in the
simultaneous data. No cost, validity, success, or sampler assumption is added. -/
theorem HeightData.nextProduct_hasDual {h t : ℕ} {H : ℝ} (P : HeightData h t H)
    (ht : 1 ≤ t) (hh : t + 1 ≤ h) (n : ℕ) :
    HasDual (orderedProd : (Fin n → DyckNF (t + 1)) → DyckNF (t + 1))
      (heightProductCoefficient h t H * Real.sqrt (n : ℝ)) := by
  have hn (b : ℕ) (hb : 0 < b) : (P.source ht hh).negative b =
      H * (b : ℝ)^heightTheta t * (1 + Real.log (b : ℝ))^heightLogDegree t := by
    rw [(P.source_parameters ht hh).1]
    exact (heightProfiles_eq hb H t).1
  have hp (b : ℕ) (hb : 0 < b) : (P.source ht hh).positive b =
      H * (1 + Real.log (b : ℝ))^heightLogDegree t := by
    rw [(P.source_parameters ht hh).2.1]
    exact (heightProfiles_eq hb H t).2
  have hfn (b : ℕ) (hb : 0 < b) (r : ℕ) (hr : r ≤ t) :
      (P.finders hh r hr).negative b ≤
        H * (b : ℝ)^heightTheta t * (1 + Real.log (b : ℝ))^heightLogDegree t :=
    ((P.finders_profile ht hh r hr b).1).trans_eq (heightProfiles_eq hb H t).1
  have hfp (b : ℕ) (hb : 0 < b) (r : ℕ) (hr : r ≤ t) :
      (P.finders hh r hr).positive b ≤
        H * (1 + Real.log (b : ℝ))^heightLogDegree t :=
    ((P.finders_profile ht hh r hr b).2).trans_eq (heightProfiles_eq hb H t).2
  exact product_hasDual_from_lower ht (P.product t le_rfl) (P.source ht hh)
    P.block (P.finders hh) (carrierTierLower_ge h (t + 1))
    (carrierTierUpper_ge h (t + 1)) t (heightLogDegree t) ht
    (by unfold heightLogDegree; omega) H P.coefficient_one
    (P.product_bound t le_rfl) (P.source_parameters ht hh).2.2 hn hp P.block_bound hfn hfp n

/-- The constructed next full-product coefficient is nonnegative. -/
theorem heightProductCoefficient_nonneg (h t : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    0 ≤ heightProductCoefficient h t H := by
  unfold heightProductCoefficient productBoundaryBudget
  have hc := denseProductChargeCoefficient_nonneg t (carrierTierLower h (t + 1))
    (carrierTierUpper h (t + 1)) t (heightLogDegree t) ((t + 2)^2)
  positivity [samplerNu_pos t]

/-- Restricting the actual full product to a literal physical window gives the
next exact lower-product object used by the acyclic induction. -/
noncomputable def HeightData.nextProduct {h t : ℕ} {H : ℝ} (P : HeightData h t H)
    (ht : 1 ≤ t) (hh : t + 1 ≤ h) : LowerProductDual (t + 1) :=
  LowerProductDual.of_product (heightProductCoefficient h t H)
    (heightProductCoefficient_nonneg h t (by linarith [P.coefficient_one]))
    (P.nextProduct_hasDual ht hh)

/-- The literal physical-window simulation has the explicit constant overhead. -/
theorem HeightData.nextProduct_coefficient {h t : ℕ} {H : ℝ} (P : HeightData h t H)
    (ht : 1 ≤ t) (hh : t + 1 ≤ h) :
    (P.nextProduct ht hh).coefficient = 2 * heightProductCoefficient h t H := rfl

end MonoidProduct.FixedHeight
