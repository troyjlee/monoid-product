import MonoidProduct.Dyck.FixedHeight.EligibleTwoPhysicalStageUniform

set_option linter.style.header false

/-! # Summing the squared-logarithmic level-two physical scale costs -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 EligibleOneIsolation

/-- A cubic geometric decay absorbs a squared linear amplification factor,
uniformly over every finite schedule. -/
theorem quadratic_cubic_geometric_sum_le {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (t : ℕ) :
    (∑ j ∈ Finset.range t, ((j : ℝ) + 1) ^ 2 * (r ^ j) ^ 3) ≤
      1 / (1 - r) ^ 5 := by
  have hterm (j : ℕ) : ((j : ℝ) + 1) * r ^ j ≤ 1 / (1 - r) ^ 2 := by
    exact (Finset.single_le_sum (s := Finset.range (j + 1))
      (f := fun h : ℕ => ((h : ℝ) + 1) * r ^ h)
      (fun h _ => by positivity) (by simp)).trans
        (threshold_arithmetic_geometric_sum_le r hr hr1 (j + 1))
  have hs : (∑ j ∈ Finset.range t, r ^ j) ≤ 1 / (1 - r) := by
    have h := hasSum_geometric_of_lt_one hr hr1
    rw [one_div, ← h.tsum_eq]
    exact h.summable.sum_le_tsum _ (fun j _ => pow_nonneg hr j)
  calc
    _ ≤ ∑ j ∈ Finset.range t, (1 / (1 - r) ^ 2) ^ 2 * r ^ j := by
      apply Finset.sum_le_sum
      intro j _
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ ((j : ℝ) + 1) * r ^ j) (hterm j) 2
      have hm := mul_le_mul_of_nonneg_right hh (pow_nonneg hr j)
      convert hm using 1 <;> ring
    _ = (1 / (1 - r) ^ 2) ^ 2 * ∑ j ∈ Finset.range t, r ^ j := by rw [Finset.mul_sum]
    _ ≤ (1 / (1 - r) ^ 2) ^ 2 * (1 / (1 - r)) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := by field_simp

/-- At dyadic physical scale the residual three-thirty-seconds power pays
both explicit logarithmic factors, with a constant independent of the depth. -/
theorem twoScale_log_sum_le (t : ℕ) :
    (∑ i : Fin t, levelTwoLog (2 ^ i.val) *
      ((2 ^ i.val : ℕ) : ℝ) ^ (-3 / 32 : ℝ)) ≤
        1 / (1 - twoStageEnvelopeRatio) ^ 5 := by
  have he (j : ℕ) : levelTwoLog (2 ^ j) * ((2 ^ j : ℕ) : ℝ) ^ (-3 / 32 : ℝ) =
      ((j : ℝ) + 1) ^ 2 * (twoStageEnvelopeRatio ^ j) ^ 3 := by
    unfold levelTwoLog
    rw [Nat.log_pow (by decide : 1 < 2)]
    push_cast
    congr 1
    unfold twoStageEnvelopeRatio
    rw [Real.rpow_pow_comm (by norm_num)]
    conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num

  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((j : ℝ) + 1) ^ 2 *
    (twoStageEnvelopeRatio ^ j) ^ 3) t]
  exact quadratic_cubic_geometric_sum_le twoStageEnvelopeRatio_mem.1.le
    twoStageEnvelopeRatio_mem.2 t

end MonoidProduct.FixedHeight
