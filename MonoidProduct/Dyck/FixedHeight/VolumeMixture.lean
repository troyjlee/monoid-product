import MonoidProduct.Dyck.M2.StratifiedPreparation
import Mathlib.Analysis.SpecificLimits.Normed

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Finite geometric mixtures of public volume budgets

Every branch is a finite retained-history preparation on the original oracle.
The mixture probabilities are public and input-independent. The cost estimates
cover every branch, not just inputs satisfying a guessed volume promise.
-/
namespace MonoidProduct.FixedHeight
open scoped BigOperators
open MonoidProduct.Infix.CappedQueryStopped

/-- Normalizer for the finite list of geometric budget weights. -/
noncomputable def budgetNormalizer (r : ℝ) (N : ℕ) : ℝ :=
  ∑ j : Fin (N + 1), r ^ j.val

/-- The finite budget normalizer includes its zeroth term. -/
theorem budgetNormalizer_one_le {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    1 ≤ budgetNormalizer r N := by
  calc
    1 = r ^ (0 : Fin (N + 1)).val := by simp
    _ ≤ _ := Finset.single_le_sum
      (f := fun j : Fin (N + 1) => r ^ j.val)
      (fun j _ => pow_nonneg hr j.val) (Finset.mem_univ _)

/-- The normalizer is bounded by the infinite convergent geometric sum. -/
theorem budgetNormalizer_le {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    budgetNormalizer r N ≤ (1 - r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hr hr1]
  rw [budgetNormalizer, Fin.sum_univ_eq_sum_range]
  exact Summable.sum_le_tsum (Finset.range (N + 1))
    (fun j _ => pow_nonneg hr j) (summable_geometric_of_lt_one hr hr1)

/-- Public normalized probability of one guessed volume budget. -/
noncomputable def budgetWeight (r : ℝ) (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  r ^ j.val / budgetNormalizer r N

/-- Every public budget weight is nonnegative. -/
theorem budgetWeight_nonneg {r : ℝ} (hr : 0 ≤ r) (N : ℕ) (j : Fin (N + 1)) :
    0 ≤ budgetWeight r N j := by
  exact div_nonneg (pow_nonneg hr j.val) (le_trans (by norm_num) (budgetNormalizer_one_le hr N))

/-- The finite budget weights form an exact probability distribution. -/
theorem budgetWeight_sum {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    (∑ j, budgetWeight r N j) = 1 := by
  unfold budgetWeight
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (lt_of_lt_of_le (by norm_num) (budgetNormalizer_one_le hr N)))

/-- An adequate branch retains a constant fraction of its raw geometric weight. -/
theorem budgetWeight_lower {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (N : ℕ) (j : Fin (N + 1)) :
    (1 - r) * r ^ j.val ≤ budgetWeight r N j := by
  have hden := budgetNormalizer_one_le hr N
  have hb := budgetNormalizer_le hr hr1 N
  have hp : 0 < 1 - r := by linarith
  unfold budgetWeight
  rw [le_div_iff₀ (by linarith : 0 < budgetNormalizer r N)]
  have hm := mul_le_mul_of_nonneg_left hb hp.le
  have he : (1 - r) * (1 - r)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hp)
  rw [he] at hm
  nlinarith [mul_le_mul_of_nonneg_left hm (pow_nonneg hr j.val)]

/-- Branch caps growing reciprocally to the public geometric weights cost
at most one common coefficient per budget level. -/
theorem budget_average_cost {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (N : ℕ) (cost : Fin (N + 1) → ℝ)
    (hcost : ∀ j, cost j ≤ C / r ^ j.val) :
    (∑ j, budgetWeight r N j * cost j) ≤ (N + 1 : ℕ) * C := by
  have hd : 1 ≤ budgetNormalizer r N := budgetNormalizer_one_le hr.le N
  have hdpos : 0 < budgetNormalizer r N := by linarith
  calc
    _ ≤ ∑ j : Fin (N + 1), C := by
      apply Finset.sum_le_sum
      intro j _
      calc
        budgetWeight r N j * cost j ≤ budgetWeight r N j * (C / r ^ j.val) :=
          mul_le_mul_of_nonneg_left (hcost j) (budgetWeight_nonneg hr.le N j)
        _ = C / budgetNormalizer r N := by
          unfold budgetWeight
          field_simp
        _ ≤ C := (div_le_iff₀ hdpos).mpr (by nlinarith)
    _ = _ := by simp

/-- An actual finite mixture of public volume guesses. It does not impose a
volume promise on inputs in branches where that promise may fail. -/
noncomputable def volumeMixture {ι σ O : Type} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype O] [DecidableEq O]
    (r : ℝ) (hr : 0 ≤ r) (N : ℕ)
    (P : Fin (N + 1) → Preparation ι σ O) : Preparation ι σ O :=
  Preparation.mixture (budgetWeight r N) (budgetWeight_nonneg hr N) (budgetWeight_sum hr N) P

/-- The query work of the real preparation is the full weighted branch work. -/
theorem volumeMixture_cost {ι σ O : Type} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype O] [DecidableEq O]
    (r : ℝ) (hr : 0 ≤ r) (N : ℕ) (P : Fin (N + 1) → Preparation ι σ O)
    (x : ι → σ) :
    (volumeMixture r hr N P).cost x = ∑ j, budgetWeight r N j * (P j).cost x := by
  exact Preparation.mixture_cost _ _ _ _ _

/-- The output law keeps every erroneous and off-promise branch in the mixture. -/
theorem volumeMixture_prob {ι σ O : Type} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype O] [DecidableEq O]
    (r : ℝ) (hr : 0 ≤ r) (N : ℕ) (P : Fin (N + 1) → Preparation ι σ O)
    (x : ι → σ) (o : O) :
    (volumeMixture r hr N P).prob x o = ∑ j, budgetWeight r N j * (P j).prob x o := by
  exact Preparation.mixture_prob _ _ _ _ _ _

end MonoidProduct.FixedHeight
