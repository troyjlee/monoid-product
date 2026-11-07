import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostConfigured
import MonoidProduct.Dyck.FixedHeight.HeightCoefficientProduct
import MonoidProduct.Dyck.FixedHeight.HeightCoefficientLogarithms

set_option linter.style.header false

/-! # Quadratic binary exponent for the configured physical sampler coefficient -/
namespace MonoidProduct.FixedHeight

/-- The scheduled thinning exponent has an exact dyadic reciprocal. -/
theorem samplerAlpha_inv (t : ℕ) : (samplerAlpha t)⁻¹ = (2 : ℝ) ^ (t + 1) := by
  simp [samplerAlpha, inv_pow]

/-- The late-scale factorial moment at any degree at most `2t` has an
explicit quadratic binary exponent. -/
theorem sampler_factorial_moment_dyadic (t d : ℕ) (hd : d ≤ 2 * t) :
    (d.factorial : ℝ) * (4 / samplerAlpha t) ^ (d + 1) ≤
      (2 : ℝ) ^ (10 * (t + 1) ^ 2) := by
  have hf : (d.factorial : ℝ) ≤ (2 : ℝ) ^ (d ^ 2) := by
    exact_mod_cast factorial_le_dyadic_square d
  have hbase : 4 / samplerAlpha t = (2 : ℝ) ^ (t + 3) := by
    rw [div_eq_mul_inv, samplerAlpha_inv]
    calc
      _ = (2 : ℝ) ^ 2 * 2 ^ (t + 1) := by norm_num
      _ = _ := by rw [← pow_add]; congr 1; omega
  rw [hbase]
  calc
    _ ≤ (2 : ℝ) ^ (d ^ 2) * (2 ^ (t + 3)) ^ (d + 1) :=
      mul_le_mul_of_nonneg_right hf (by positivity)
    _ = 2 ^ (d ^ 2 + (t + 3) * (d + 1)) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      have hs := Nat.pow_le_pow_left hd 2
      have hm := Nat.mul_le_mul_left (t + 3) (Nat.add_le_add_right hd 1)
      nlinarith

/-- All early/late summation losses fit a quadratic binary exponent. -/
theorem samplerScaleSumCoefficient_dyadic (t d : ℕ) (hd : d ≤ 2 * t) :
    samplerScaleSumCoefficient t d ≤ (2 : ℝ) ^ (10 * (t + 1) ^ 2 + 2) := by
  let E := 10 * (t + 1) ^ 2
  have hQ := sampler_factorial_moment_dyadic t d hd
  have h32 : (32 : ℝ) ≤ 2 ^ E := by
    calc
      _ = (2 : ℝ) ^ 5 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by dsimp [E]; nlinarith)
  have hrec : 128 / samplerAlpha t ≤ (2 : ℝ) ^ E := by
    rw [div_eq_mul_inv, samplerAlpha_inv]
    calc
      _ = (2 : ℝ) ^ (t + 8) := by
        rw [show (128 : ℝ) = 2 ^ 7 by norm_num, ← pow_add]
        congr 1
        omega
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by dsimp [E]; nlinarith)
  have he : (2 : ℝ) ^ (E + 2) = 4 * 2 ^ E := by rw [pow_add]; norm_num; ring
  change samplerScaleSumCoefficient t d ≤ (2 : ℝ) ^ (E + 2)
  rw [he]
  unfold samplerScaleSumCoefficient
  change _ ≤ 4 * (2 : ℝ) ^ (10 * (t + 1) ^ 2)
  dsimp [E] at h32 hrec
  linarith

/-- The residual count exponent used by the potential is the next height's
margin, exactly half of the current sampler count exponent. -/
theorem samplerNu_half_eq_next_delta (t : ℕ) :
    samplerNu t / 2 = heightDelta (t + 1) := by
  rw [heightDelta_succ, samplerNu_eq_half_delta]
  ring

/-- Count-log absorption retains half of the sampler exponent and costs an
explicit quadratic dyadic factor, uniformly including the shifted zero count. -/
theorem sampler_count_log_absorb {z : ℝ} (hz : 1 ≤ z) (t d : ℕ) (hd : d ≤ 2 * t) :
    (1 + Real.log z) ^ (d + 2) * z ^ (-samplerNu t) ≤
      (2 : ℝ) ^ (6 * (t + 2) ^ 2) * z ^ (-(samplerNu t / 2)) := by
  have he : samplerNu t = 2 * heightDelta (t + 1) := by
    have := samplerNu_half_eq_next_delta t
    linarith
  have hp : z ^ (-samplerNu t) = z ^ (-heightDelta (t + 1)) *
      z ^ (-heightDelta (t + 1)) := by
    rw [← Real.rpow_add (by linarith : 0 < z)]
    congr 1
    linarith
  have hh := height_logarithm_absorption hz (t + 1) (d + 2) (by omega) (by omega)
  have hm := mul_le_mul_of_nonneg_right hh
    (Real.rpow_nonneg (show 0 ≤ z by linarith) (-heightDelta (t + 1)))
  rw [hp, samplerNu_half_eq_next_delta]
  convert hm using 1 <;> ring

namespace GeneralSamplerStage

/-- The actual configured estimator's entire explicit coefficient costs at
most `2^(64(t+1)^2)` for logarithm degree at most `2t`. No physical query-cost
hypothesis is used in proving this scalar coefficient bound. -/
theorem configuredSamplerCostCoefficient_dyadic (t d : ℕ) (hd : d ≤ 2 * t) :
    configuredSamplerCostCoefficient t d ≤ (2 : ℝ) ^ (64 * (t + 1) ^ 2) := by
  have hconst : (32768 : ℝ) * 20 * stageRoundingCoefficient 64 2048 * 64 * 2 ≤
      (2 : ℝ) ^ 52 := by norm_num [stageRoundingCoefficient]
  have hdelta : 1 / (heightDelta t) ^ 2 ≤ (2 : ℝ) ^ (4 * t) := by
    have hp : (heightDelta t)⁻¹ ≤ (4 : ℝ) ^ t := by
      rw [heightDelta_inv]
      exact div_le_self (by positivity) (by norm_num)
    have hs := pow_le_pow_left₀ (by have := heightDelta_pos t; positivity) hp 2
    calc
      _ = ((heightDelta t)⁻¹) ^ 2 := by simp [inv_pow, one_div]
      _ ≤ ((4 : ℝ) ^ t) ^ 2 := hs
      _ = _ := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
        congr 1
        ring
  have hsum := samplerScaleSumCoefficient_dyadic t d hd
  have hprod := mul_le_mul
    (mul_le_mul hconst hdelta (by positivity) (by positivity)) hsum
    (samplerScaleSumCoefficient_nonneg t d) (by positivity)
  calc
    configuredSamplerCostCoefficient t d ≤
        (2 : ℝ) ^ 52 * 2 ^ (4 * t) * 2 ^ (10 * (t + 1) ^ 2 + 2) := by
      convert hprod using 1 <;> unfold configuredSamplerCostCoefficient <;> ring
    _ = 2 ^ (52 + 4 * t + (10 * (t + 1) ^ 2 + 2)) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      nlinarith

/-- Configured physical scale-estimation losses and count-log absorption
together have a quadratic binary exponent and leave the half-count margin. -/
theorem configured_sampler_count_profile_dyadic {z : ℝ} (hz : 1 ≤ z)
    (t d : ℕ) (hd : d ≤ 2 * t) :
    configuredSamplerCostCoefficient t d *
      ((1 + Real.log z) ^ (d + 2) * z ^ (-samplerNu t)) ≤
      (2 : ℝ) ^ (88 * (t + 1) ^ 2) * z ^ (-(samplerNu t / 2)) := by
  have hh := mul_le_mul (configuredSamplerCostCoefficient_dyadic t d hd)
    (sampler_count_log_absorb hz t d hd)
    (by have := Real.log_nonneg hz; positivity) (by positivity)
  apply hh.trans
  rw [← mul_assoc, ← pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith

end GeneralSamplerStage
end MonoidProduct.FixedHeight
