import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostStage
import MonoidProduct.Dyck.M2.StratifiedStageScalar

set_option linter.style.header false

/-! # Count-logarithm bounds for actual arbitrary-exponent sampler stages -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2

/-- A useful threshold transfers any reciprocal power of exponent at most
one to the actual density, with the absolute factor four. -/
theorem useful_density_power_envelope {μ ν : ℝ} (hμ : 0 < μ)
    (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (j : ℕ)
    (hj : μ / 4 < ((2 ^ j : ℕ) : ℝ)) :
    ((2 : ℝ) ^ (-ν)) ^ j ≤ 4 * μ ^ (-ν) := by
  have h := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < μ / 4 by positivity)
    hj.le (by linarith : -ν ≤ 0)
  have hc : (4 : ℝ) ^ ν ≤ 4 := by
    calc
      _ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hν1
      _ = _ := Real.rpow_one _
  have he : (μ / 4) ^ (-ν) = μ ^ (-ν) * (4 : ℝ) ^ ν := by
    rw [Real.div_rpow hμ.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
      div_inv_eq_mul]
  rw [he] at h
  rw [Real.rpow_pow_comm (by norm_num)]
  push_cast at h
  exact h.trans (by nlinarith [Real.rpow_nonneg hμ.le (-ν)])

/-- A useful threshold's binary index costs at most twice the natural-log
count factor. The constant comes from `log 2 ≥ 1/2`. -/
theorem useful_density_log_index {μ : ℝ} (j : ℕ)
    (hj : ((2 ^ j : ℕ) : ℝ) ≤ μ) :
    (j : ℝ) + 1 ≤ 2 * (1 + Real.log μ) := by
  have hp : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
  have h := Real.log_le_log hp hj
  push_cast at h
  rw [Real.log_pow] at h
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh ⊢
    exact hh
  have hm := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (α := ℝ) j)
  nlinarith

/-- The count-sensitive stage expression retains only one natural logarithm
and the original half-multiplicity exponent. Chebyshev pays bad masks; no
Jensen inequality or monotonicity of the whole log-power profile is assumed. -/
theorem useful_density_count_log {μ ν : ℝ} (hμ : 1 ≤ μ)
    (hν : 0 ≤ ν) (hν1 : ν ≤ 1) {a : ℕ} (ha : 0 < a) (e j : ℕ)
    (hjlow : μ / 4 < ((2 ^ j : ℕ) : ℝ))
    (hjhigh : ((2 ^ j : ℕ) : ℝ) ≤ μ) :
    4 / μ + ((j : ℝ) + 1) * ((2 : ℝ) ^ (-ν)) ^ j +
      eligibleTargetError e a (2 ^ j) ≤
        16 * (1 + Real.log μ) * μ ^ (-ν) := by
  have hμ0 : 0 < μ := by linarith
  have hn := useful_density_no_tail hμ0 ha e j hjlow
  have he := useful_density_power_envelope hμ0 hν hν1 j hjlow
  have hj := useful_density_log_index j hjhigh
  have hr : 1 / μ ≤ μ ^ (-ν) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hμ (by linarith)
  have hl := Real.log_nonneg hμ
  have hpow := Real.rpow_nonneg hμ0.le (-ν)
  have hindex := mul_le_mul_of_nonneg_right hj hpow
  have hgeometric := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (j : ℝ) + 1 by positivity)
  have hrec := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 8)
  have hlogprod := mul_nonneg hl hpow
  simp only [div_eq_mul_inv] at hn hrec ⊢
  nlinarith

namespace GeneralSamplerStage
open CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
variable {q G D : ℕ}

/-- An actual fresh-mask stage has the full count-log profile whenever its
mean selected count is at least two. The only randomness used is the existing
physical mask distribution, and all bad/error branches are included. -/
theorem preparation_cost_count_log (F : DetectorFamily q (4 * G) (D + 2))
    {n : ℕ} (p : Parameters G D n) (ha : 0 < p.a) (x : M2Word n)
    (hμ : 2 ≤ (liftCount q p.J p.S x : ℝ) / p.B) :
    (preparation F p).cost x ≤ capBound F p * 16 *
      (1 + Real.log ((liftCount q p.J p.S x : ℝ) / p.B)) *
      ((liftCount q p.J p.S x : ℝ) / p.B) ^ (-F.exponent / 2) := by
  let μ : ℝ := (liftCount q p.J p.S x : ℝ) / p.B
  have hB : (1 : ℝ) ≤ p.B := by exact_mod_cast p.thinning_pos
  have hμk : μ ≤ p.k := by
    calc
      μ ≤ (liftCount q p.J p.S x : ℝ) := div_le_self (by positivity) hB
      _ ≤ p.k := by exact_mod_cast liftCount_le_carrierSize (q := q) p.J p.S x
  obtain ⟨j, _, hjhigh, hjlow⟩ := exists_useful_density_threshold hμ hμk
  have hs : 0 < liftCount q p.J p.S x := by
    by_contra hh
    have hz : liftCount q p.J p.S x = 0 := by omega
    simp [hz] at hμ
    linarith
  have hcost := preparation_cost_count F p x hs j hjhigh
  have hscalar := useful_density_count_log (by linarith : 1 ≤ μ)
    (show 0 ≤ F.exponent / 2 by linarith [F.exponent_pos])
    (show F.exponent / 2 ≤ 1 by linarith [F.exponent_half_le]) ha p.e j hjlow
    (show ((2 ^ j : ℕ) : ℝ) ≤ μ by linarith)
  have he : -(F.exponent / 2) = -F.exponent / 2 := by ring
  rw [he] at hscalar
  apply hcost.trans
  have hm := mul_le_mul_of_nonneg_left hscalar (capBound_nonneg F p)
  unfold thresholdFactor liftThresholdRatio
  convert hm using 1 <;> dsimp [μ] <;> ring

end GeneralSamplerStage
end MonoidProduct.FixedHeight
