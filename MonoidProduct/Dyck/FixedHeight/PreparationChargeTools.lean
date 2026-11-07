import MonoidProduct.Dyck.FixedHeight.VolumeMixtureCharge
import MonoidProduct.Dyck.M2.EligibleProbabilityTools

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! # Exact raw charge accounting for measured physical preparations -/
namespace MonoidProduct.FixedHeight
open scoped BigOperators
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.M2 MonoidProduct.ColoredInversion

variable {ι σ O R : Type} [Fintype ι] [DecidableEq ι]
  [Fintype σ] [DecidableEq σ] [Fintype O] [DecidableEq O]
  [Fintype R] [DecidableEq R]

/-- Adaptive composition pays the first query cost and each continuation's
actual probability-weighted raw charge, including erroneous histories. -/
theorem preparationCharge_bind (P : Preparation ι σ O) (Q : O → Preparation ι σ R)
    (x : ι → σ) (S : R → ℝ) :
    preparationCharge (P.bind Q) x S =
      2 * P.cost x + ∑ o, P.prob x o * preparationCharge (Q o) x S := by
  change 2 * (P.bind Q).cost x + prepExpectation (P.bind Q) x S =
    2 * P.cost x + ∑ o, P.prob x o * (2 * (Q o).cost x + prepExpectation (Q o) x S)
  rw [Preparation.bind_cost, prepExpectation_bind]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have h : (∑ o, P.prob x o * (2 * (Q o).cost x)) =
      ∑ o, 2 * (P.prob x o * (Q o).cost x) := by
    apply Finset.sum_congr rfl
    intro o _
    ring
  rw [h]
  ring

/-- With nonnegative total validity loads, every raw preparation charge is nonnegative. -/
theorem preparationCharge_nonneg (P : Preparation ι σ O) (x : ι → σ)
    (S : O → ℝ) (hS : ∀ o, 0 ≤ S o) : 0 ≤ preparationCharge P x S := by
  exact add_nonneg (mul_nonneg (by norm_num) (P.cost_nonneg x))
    (Finset.sum_nonneg fun o _ => mul_nonneg (P.prob_nonneg x o) (hS o))

/-- Only supported continuation branches need satisfy a uniform charge bound. -/
theorem preparationCharge_bind_le (P : Preparation ι σ O) (Q : O → Preparation ι σ R)
    (x : ι → σ) (S : R → ℝ) (C : ℝ)
    (hC : ∀ o, 0 < P.prob x o → preparationCharge (Q o) x S ≤ C) :
    preparationCharge (P.bind Q) x S ≤ 2 * P.cost x + C := by
  rw [preparationCharge_bind]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ o, P.prob x o * C := by
      apply Finset.sum_le_sum
      intro o _
      by_cases hp : 0 < P.prob x o
      · exact mul_le_mul_of_nonneg_left (hC o hp) (P.prob_nonneg x o)
      · have hz : P.prob x o = 0 := le_antisymm (le_of_not_gt hp) (P.prob_nonneg x o)
        simp only [hz, zero_mul, le_refl]
    _ = C := by rw [← Finset.sum_mul, P.sum_prob, one_mul]

end MonoidProduct.FixedHeight
