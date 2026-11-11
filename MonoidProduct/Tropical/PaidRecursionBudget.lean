import MonoidProduct.Tropical.PaidFullPreparation
import MonoidProduct.Tropical.NeighborORRecursion

set_option linter.style.header false

/-! # Explicit budget paying the actual pure-four preparation
The coefficient pays the complete rich primary history and gated auxiliary
calls. This arithmetic bridge does not instantiate recursive correctness.
-/
namespace MonoidProduct.DyadicNode.PaidRecursionBudget
open Tropical PaidAuxiliaryCalls
open scoped BigOperators

/-- Ten times the proved full preparation coefficient, including payloads. -/
noncomputable def coefficient : ℝ := 4094720 * WidthThree.fullDualConstant

/-- The selected reciprocal-budget coefficient is nonnegative. -/
theorem coefficient_nonneg : 0 ≤ coefficient :=
  mul_nonneg (by norm_num) WidthThree.fullDualConstant_nonneg

/-- The full actual two-seed preparation is paid by one tenth of the chosen
potential saving. No preparation-cost hypothesis remains. -/
theorem preparation_paid {L N lo m : ℕ} {X : Type} {S : X → DyadicNode L → Prop}
    {h : ∀ x, 0 < hullCount (S x)} (G : RetainedHost S h lo m)
    (hm : 16 < m) (hN : m ≤ N) (x : X) :
    (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
      ∑ t : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ t *
        (PaidFullPreparation.primaryCost G hm hN r x +
          PaidCentralDiscovery.auxiliaryCost G hm hN r t x)) ≤
      coefficient * (G.host x).pot / (m : ℝ) / 10 := by
  have he := PaidFullPreparation.expected_preparation G hm hN x
  exact he.trans_eq (by unfold coefficient; ring)

/-- The chosen budget dominates twice the all-cell short-host history cost.
The factor two also allows a final Boolean mask if an application chooses one.
Only the actual geometric potential upper bound is required here. -/
theorem short_cost_le_budget {M P : ℝ} (hM : 0 < M)
    (hP : P ≤ M * Real.sqrt M) :
    469504 * WidthThree.fullDualConstant * Real.sqrt M ≤
      ReciprocalWeightBudget.budget coefficient M P := by
  have hp : P / M ≤ Real.sqrt M := (div_le_iff₀ hM).mpr (by nlinarith)
  have ht := mul_le_mul_of_nonneg_left hp coefficient_nonneg
  have hs := mul_nonneg WidthThree.fullDualConstant_nonneg (Real.sqrt_nonneg M)
  unfold coefficient at ht
  unfold ReciprocalWeightBudget.budget coefficient
  nlinarith

/-- Nonnegative physical potential keeps this budget below a universal
root-length envelope, independent of the number of hidden blocks. -/
theorem budget_le_root {M P : ℝ} (hM : 0 ≤ M) (hP : 0 ≤ P) :
    ReciprocalWeightBudget.budget coefficient M P ≤
      40947200000 * WidthThree.fullDualConstant * Real.sqrt M := by
  have hp := mul_nonneg coefficient_nonneg (div_nonneg hP hM)
  unfold coefficient at hp
  unfold ReciprocalWeightBudget.budget coefficient
  nlinarith

end MonoidProduct.DyadicNode.PaidRecursionBudget
