import MonoidProduct.Dyck.FixedHeight.M3RawCost
import MonoidProduct.Dyck.FixedHeight.M3MeasuredSeparator
import MonoidProduct.Dyck.FixedHeight.M3FinalSamplerProbability

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

/-! # Unconditional exact M₃ separators from the concrete physical sampler

The native level-two estimator, fresh physical masks, capped event finder and
bounded-count terminal are fixed here. The probability, charge and physical
semantic obligations are all discharged before constructing exact Gram data.
-/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase CarrierThinning EligibleTwoPhysicalStage
open MonoidProduct.Infix.CappedQueryStopped
attribute [local instance] Classical.propDecidable

/-- Actual valid progress has constant raw mass on every nonempty physical word. -/
theorem m3RootPreparation_good {n : ℕ} (hn : 0 < n) (x : Word n) :
    (1 / 5000000 : ℝ) ≤ prepEventMass (m3RootPreparation n) x (m3FinalGood 512 x) := by
  exact m3FinalConcreteSampler_good hn 512 (by decide) (m3RootParameters n)
    (by decide) (Nat.zero_le n) rfl
    (by norm_num [m3RootParameters,denseParameters])
    (by norm_num [m3RootParameters,denseParameters])
    (by norm_num [m3RootParameters,denseParameters]) x
    (denseParameters_volume (hostWindow n) le_rfl 64 8 4 x)

/-- The same concrete preparation supplies constant exact-validity mass. -/
theorem m3RootPreparation_valid {n : ℕ} (hn : 0 < n) (x : Word n) :
    (1 / 5000000 : ℝ) ≤ prepEventMass (m3RootPreparation n) x
      (fun o => m3FinalValidity 512 o x = true) :=
  (m3RootPreparation_good hn x).trans (prepEventMass_mono _ _ (fun _ h => h.1))

/-- Uniform normalized preparation coefficient, after exact validity purification. -/
noncomputable def m3RootSeparatorConstant : ℝ := m3RootChargeConstant / (1 / 5000000)

/-- The normalized physical preparation coefficient is strictly positive. -/
theorem m3RootSeparatorConstant_pos : 0 < m3RootSeparatorConstant :=
  div_pos m3RootChargeConstant_pos (by norm_num)

/-- Exact physical-query separator Grams exist unconditionally at every positive
length. No eligible-event oracle, preparation hypothesis or recursive dual is assumed. -/
theorem exists_m3SeparatorGramData (n : ℕ) (hn : 0 < n) :
    Nonempty (M3.M3SeparatorGramData (finiteEventCount 2) n 512 (1 / 32)
      m3RootSeparatorConstant (1 / 5000000)) := by
  exact exists_m3SeparatorGramData_of_preparation 512 (m3RootPreparation n)
    (1 / 32) m3RootChargeConstant (1 / 5000000) (1 / 5000000) (by norm_num)
    (fun x => m3RootPreparation_valid hn x)
    (fun x _ => m3RootPreparation_good hn x)
    (fun x => m3RootPreparation_charge hn x)

end MonoidProduct.FixedHeight
