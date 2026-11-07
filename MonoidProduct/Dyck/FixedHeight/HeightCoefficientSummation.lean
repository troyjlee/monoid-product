import MonoidProduct.Dyck.M2.ScalarThresholdSchedule
import MonoidProduct.Dyck.FixedHeight.HeightExponents

set_option linter.style.header false

/-! # Explicit polynomial-geometric summation losses -/
namespace MonoidProduct.FixedHeight
open scoped BigOperators

/-- A geometric decay split into `p+1` equal factors absorbs a degree-`p`
polynomial, uniformly over finite schedules, with explicit gap dependence. -/
theorem polynomial_geometric_sum_le {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (p N : ℕ) :
    (∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ p * (r ^ j) ^ (p + 1)) ≤
      (1 / (1 - r)) ^ (2 * p + 1) := by
  have hterm (j : ℕ) : ((j : ℝ) + 1) * r ^ j ≤ (1 / (1 - r)) ^ 2 := by
    have h := (Finset.single_le_sum (a := j) (s := Finset.range (j + 1))
      (f := fun h : ℕ => ((h : ℝ) + 1) * r ^ h)
      (fun h _ => by positivity) (by simp)).trans
        (M2.threshold_arithmetic_geometric_sum_le r hr hr1 (j + 1))
    simpa only [div_pow, one_pow] using h
  have hs : (∑ j ∈ Finset.range N, r ^ j) ≤ 1 / (1 - r) := by
    have h := hasSum_geometric_of_lt_one hr hr1
    rw [one_div, ← h.tsum_eq]
    exact h.summable.sum_le_tsum _ (fun j _ => pow_nonneg hr j)
  calc
    _ ≤ ∑ j ∈ Finset.range N, ((1 / (1 - r)) ^ 2) ^ p * r ^ j := by
      apply Finset.sum_le_sum
      intro j _
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ ((j : ℝ) + 1) * r ^ j)
        (hterm j) p
      have hm := mul_le_mul_of_nonneg_right hh (pow_nonneg hr j)
      simpa only [mul_pow, pow_succ, mul_assoc] using hm
    _ = ((1 / (1 - r)) ^ 2) ^ p * ∑ j ∈ Finset.range N, r ^ j := by
      rw [Finset.mul_sum]
    _ ≤ ((1 / (1 - r)) ^ 2) ^ p * (1 / (1 - r)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [← pow_mul, pow_succ]

/-- A dyadic upper bound for the inverse gap produces an explicit dyadic
bound for polynomial-geometric summation, with exponent `a*(2p+1)`. -/
theorem polynomial_geometric_sum_le_dyadic {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (a p N : ℕ) (hgap : 1 / (1 - r) ≤ (2 : ℝ) ^ a) :
    (∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ p * (r ^ j) ^ (p + 1)) ≤
      (2 : ℝ) ^ (a * (2 * p + 1)) := by
  apply (polynomial_geometric_sum_le hr hr1 p N).trans
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) hgap _

end MonoidProduct.FixedHeight
