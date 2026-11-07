import MonoidProduct.Dyck.FixedHeight.EligibleLiftDetectorCaps
import MonoidProduct.Dyck.M2.StratifiedStageScalar

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # A summable count envelope for level-two physical detectors -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2

/-- The slower geometric ratio that absorbs the threshold amplification factor. -/
noncomputable def twoStageEnvelopeRatio : ℝ := (2 : ℝ) ^ (-1 / 32 : ℝ)

/-- The envelope ratio is strictly between zero and one. -/
theorem twoStageEnvelopeRatio_mem : 0 < twoStageEnvelopeRatio ∧ twoStageEnvelopeRatio < 1 := by
  constructor
  · exact Real.rpow_pos_of_pos (by norm_num) _
  · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-- Two envelope factors give the one-sixteenth-power threshold factor. -/
theorem twoStageEnvelopeRatio_sq : twoStageEnvelopeRatio ^ 2 = (liftThresholdRatio (1 / 8)) := by
  unfold twoStageEnvelopeRatio liftThresholdRatio
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The linear amplification factor is absorbed into one slower geometric factor. -/
theorem twoThreshold_linear_le_envelope (j : ℕ) :
    ((j : ℝ) + 1) * (liftThresholdRatio (1 / 8)) ^ j ≤
      twoStageEnvelopeRatio ^ j / (1 - twoStageEnvelopeRatio) ^ 2 := by
  have h := threshold_arithmetic_geometric_sum_le twoStageEnvelopeRatio
    twoStageEnvelopeRatio_mem.1.le twoStageEnvelopeRatio_mem.2 (j + 1)
  have hsingle := Finset.single_le_sum (s := Finset.range (j + 1))
    (f := fun h : ℕ => ((h : ℝ) + 1) * twoStageEnvelopeRatio ^ h)
    (fun h _ => by have := twoStageEnvelopeRatio_mem.1.le; positivity)
    (show j ∈ Finset.range (j + 1) by simp)
  have hm := mul_le_mul_of_nonneg_right (hsingle.trans h)
    (pow_nonneg twoStageEnvelopeRatio_mem.1.le j)
  rw [← twoStageEnvelopeRatio_sq, ← pow_mul, Nat.mul_comm 2 j, pow_mul]
  convert hm using 1 <;> ring

/-- A useful threshold's slower geometric factor is bounded by the physical density envelope. -/
theorem twoUseful_density_envelope {μ : ℝ} (hμ : 0 < μ) (j : ℕ)
    (hj : μ / 4 < ((2 ^ j : ℕ) : ℝ)) :
    twoStageEnvelopeRatio ^ j ≤ 4 * μ ^ (-1 / 32 : ℝ) := by
  have h := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < μ / 4 by positivity)
    hj.le (by norm_num : (-1 / 32 : ℝ) ≤ 0)
  have hc : (4 : ℝ) ^ (1 / 32 : ℝ) ≤ 4 := by
    calc
      _ ≤ (4 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  have he : (μ / 4) ^ (-1 / 32 : ℝ) = μ ^ (-1 / 32 : ℝ) * (4 : ℝ) ^ (1 / 32 : ℝ) := by
    rw [Real.div_rpow hμ.le (by norm_num)]
    have hi : (4 : ℝ) ^ (-1 / 32 : ℝ) = ((4 : ℝ) ^ (1 / 32 : ℝ))⁻¹ := by
      rw [show (-1 / 32 : ℝ) = -(1 / 32) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    rw [hi, div_inv_eq_mul]
  rw [he] at h
  unfold twoStageEnvelopeRatio
  rw [Real.rpow_pow_comm (by norm_num)]
  push_cast at h
  exact h.trans (by nlinarith [Real.rpow_nonneg hμ.le (-1 / 32 : ℝ)])

/-- The input-sensitive stage expression admits a simple summable power envelope. -/
theorem twoUseful_density_cost_envelope {μ : ℝ} (hμ : 1 ≤ μ) {a : ℕ} (ha : 0 < a)
    (e j : ℕ) (hj : μ / 4 < ((2 ^ j : ℕ) : ℝ)) :
    4 / μ + ((j : ℝ) + 1) * (liftThresholdRatio (1 / 8)) ^ j + eligibleTargetError e a (2 ^ j) ≤
      (8 + 4 / (1 - twoStageEnvelopeRatio) ^ 2) * μ ^ (-1 / 32 : ℝ) := by
  have hμ0 : 0 < μ := by linarith
  have hn := useful_density_no_tail hμ0 ha e j hj
  have he := (twoThreshold_linear_le_envelope j).trans
    (div_le_div_of_nonneg_right (twoUseful_density_envelope hμ0 j hj) (sq_nonneg _))
  have hr : 1 / μ ≤ μ ^ (-1 / 32 : ℝ) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hμ (by norm_num)
  simp only [div_eq_mul_inv] at hn he hr ⊢
  nlinarith

end MonoidProduct.FixedHeight
