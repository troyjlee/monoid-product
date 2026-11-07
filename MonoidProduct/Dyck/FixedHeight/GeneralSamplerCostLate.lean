import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostScales

set_option linter.style.header false

/-! # Shifted late-scale tails with an explicit count profile -/
namespace MonoidProduct.FixedHeight
open scoped BigOperators

/-- A late dyadic tail retains its starting-scale decay and logarithm.
The factorial constant is independent of both its starting index and depth. -/
theorem sampler_late_shifted_log_sum_le {A b : ℝ} (hA : 0 ≤ A) (hb : 1 ≤ b)
    (t d J N : ℕ) :
    (∑ j ∈ Finset.range N, A * (1 + Real.log (b * (2 : ℝ) ^ (J + j))) ^ d *
      ((2 : ℝ) ^ (-samplerAlpha t)) ^ (J + j)) ≤
      A * ((2 : ℝ) ^ (-samplerAlpha t)) ^ J *
        (1 + Real.log (b * (2 : ℝ) ^ J)) ^ d *
        ((d.factorial : ℝ) * (4 / samplerAlpha t) ^ (d + 1)) := by
  have hx : 1 ≤ b * (2 : ℝ) ^ J :=
    one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ (by norm_num))
  have hh := sampler_late_log_cost_factorial_sum_le
    (show 0 ≤ A * ((2 : ℝ) ^ (-samplerAlpha t)) ^ J by positivity) hx t d N
  apply le_trans _ hh
  apply Finset.sum_le_sum
  intro j _
  rw [pow_add, pow_add]
  have he : b * ((2 : ℝ) ^ J * 2 ^ j) = (b * 2 ^ J) * 2 ^ j := by ring
  rw [he]
  exact le_of_eq (by ring)

/-- Choosing the first late scale in `[s/2,s]` costs only a factor two in
count decay. This handles the transition band without assuming large mean. -/
theorem late_scale_count_factor_le {b s B α ν : ℝ} (hb : 1 ≤ b) (hB : 1 ≤ B)
    (hBs : B ≤ s) (hsB : s ≤ 2 * B) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hνα : ν ≤ α) (d : ℕ) :
    (1 + Real.log (b * B)) ^ d * B ^ (-α) ≤
      2 * (1 + Real.log b) ^ d * (1 + Real.log s) ^ d * s ^ (-ν) := by
  have hs : 1 ≤ s := hB.trans hBs
  have hs0 : 0 < s := by linarith
  have hB0 : 0 < B := by linarith
  have hlogB := Real.log_le_log hB0 hBs
  have hlb := Real.log_nonneg hb
  have hls := Real.log_nonneg hs
  have hlog : 1 + Real.log (b * B) ≤ (1 + Real.log b) * (1 + Real.log s) :=
    (one_add_log_mul_le hb hB).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hbB : 1 ≤ b * B := one_le_mul_of_one_le_of_one_le hb hB
  have hp := pow_le_pow_left₀ (by linarith [Real.log_nonneg hbB]) hlog d
  have hsmall := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < s / 2 by positivity)
    (show s / 2 ≤ B by linarith) (show -α ≤ 0 by linarith)
  have htwo : (2 : ℝ) ^ α ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
      _ = _ := Real.rpow_one _
  have hsnu : s ^ (-α) ≤ s ^ (-ν) :=
    Real.rpow_le_rpow_of_exponent_le hs (by linarith)
  have he : (s / 2) ^ (-α) = s ^ (-α) * (2 : ℝ) ^ α := by
    rw [Real.div_rpow hs0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul]
  rw [he] at hsmall
  have hpow : B ^ (-α) ≤ 2 * s ^ (-ν) := by
    calc
      _ ≤ s ^ (-α) * (2 : ℝ) ^ α := hsmall
      _ ≤ s ^ (-ν) * 2 := mul_le_mul hsnu htwo (by positivity) (by positivity)
      _ = _ := by ring
  have hm := mul_le_mul hp hpow (by positivity)
    (show 0 ≤ ((1 + Real.log b) * (1 + Real.log s)) ^ d by positivity)
  rw [mul_pow] at hm
  convert hm using 1 <;> ring

end MonoidProduct.FixedHeight
