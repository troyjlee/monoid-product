import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostScales

set_option linter.style.header false

/-! # Early-scale count-logarithm normalization -/
namespace MonoidProduct.FixedHeight
open scoped BigOperators

/-- Combining public-thinning decay with the mean-count profile produces
the exact early-scale exponent `ν-α`, without losing the old coefficient. -/
theorem thinning_count_power_factor {s B : ℝ} (hs : 0 < s) (hB : 0 < B) (α ν : ℝ) :
    B ^ (-α) * (s / B) ^ (-ν) = s ^ (-ν) * B ^ (ν - α) := by
  have he : (s / B) ^ (-ν) = s ^ (-ν) * B ^ ν := by
    rw [Real.div_rpow hs.le hB.le, Real.rpow_neg hB.le, div_inv_eq_mul]
  rw [he]
  have hp : B ^ (ν - α) = B ^ (-α) * B ^ ν := by
    rw [← Real.rpow_add hB]
    congr 1
    ring
  rw [hp]
  ring

/-- Before the thinning factor reaches the count, all scale logarithms fit
one explicit count-log degree. This statement does not assume monotonicity of
the product of the logarithm and reciprocal-count power. -/
theorem early_scale_log_factor_le {b s B : ℝ} (hb : 1 ≤ b) (hB : 1 ≤ B)
    (hBs : B ≤ s) (α ν : ℝ) (d : ℕ) :
    (1 + Real.log (b * B)) ^ d * B ^ (-α) *
      (1 + Real.log (s / B)) * (s / B) ^ (-ν) ≤
        (1 + Real.log b) ^ d * (1 + Real.log s) ^ (d + 1) *
          s ^ (-ν) * B ^ (ν - α) := by
  have hs : 1 ≤ s := hB.trans hBs
  have hB0 : 0 < B := by linarith
  have hs0 : 0 < s := by linarith
  have hquot : 1 ≤ s / B := (one_le_div hB0).2 hBs
  have hquotle : s / B ≤ s := div_le_self hs0.le hB
  have hlb := Real.log_nonneg hb
  have hls := Real.log_nonneg hs
  have hlB := Real.log_nonneg hB
  have hlquot := Real.log_nonneg hquot
  have hlogB := Real.log_le_log hB0 hBs
  have hlogquot := Real.log_le_log (by positivity : 0 < s / B) hquotle
  have hlog : 1 + Real.log (b * B) ≤ (1 + Real.log b) * (1 + Real.log s) :=
    (one_add_log_mul_le hb hB).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hbB : 1 ≤ b * B := one_le_mul_of_one_le_of_one_le hb hB
  have hpow := pow_le_pow_left₀ (by linarith [Real.log_nonneg hbB]) hlog d
  calc
    _ ≤ ((1 + Real.log b) * (1 + Real.log s)) ^ d * B ^ (-α) *
        (1 + Real.log s) * (s / B) ^ (-ν) := by
      gcongr
    _ = _ := by
      rw [mul_pow, pow_succ]
      have hf := thinning_count_power_factor hs0 hB0 α ν
      calc
        _ = (1 + Real.log b) ^ d * (1 + Real.log s) ^ d *
            (1 + Real.log s) * (B ^ (-α) * (s / B) ^ (-ν)) := by ring
        _ = _ := by rw [hf]; ring

/-- A finite early-stage cost contract has an explicit total preserving
linearity in the physical coefficient. The geometric exceptional case at
`t=1` is deliberately excluded and handled by the separate exact sum. -/
theorem early_scale_cost_sum_le {t : ℕ} (ht : 2 ≤ t) (N : ℕ)
    (cost : ℕ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hcost : ∀ i < N, cost i ≤ A *
      ((2 : ℝ) ^ (samplerNu t - samplerAlpha t)) ^ i) :
    (∑ i ∈ Finset.range N, cost i) ≤ A * (8 / samplerAlpha t) := by
  calc
    _ ≤ ∑ i ∈ Finset.range N, A *
        ((2 : ℝ) ^ (samplerNu t - samplerAlpha t)) ^ i :=
      Finset.sum_le_sum (fun i hi => hcost i (Finset.mem_range.mp hi))
    _ = A * ∑ i ∈ Finset.range N,
        ((2 : ℝ) ^ (samplerNu t - samplerAlpha t)) ^ i := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sampler_early_scale_sum_le ht N) hA

/-- At the first level the same early cost contract loses exactly the
number of tested scales, accounting for the additional count logarithm. -/
theorem first_early_scale_cost_sum_le (N : ℕ) (cost : ℕ → ℝ) (A : ℝ)
    (hcost : ∀ i < N, cost i ≤ A *
      ((2 : ℝ) ^ (samplerNu 1 - samplerAlpha 1)) ^ i) :
    (∑ i ∈ Finset.range N, cost i) ≤ A * N := by
  calc
    _ ≤ ∑ i ∈ Finset.range N, A *
        ((2 : ℝ) ^ (samplerNu 1 - samplerAlpha 1)) ^ i :=
      Finset.sum_le_sum (fun i hi => hcost i (Finset.mem_range.mp hi))
    _ = A * ∑ i ∈ Finset.range N,
        ((2 : ℝ) ^ (samplerNu 1 - samplerAlpha 1)) ^ i := by rw [Finset.mul_sum]
    _ = _ := by rw [sampler_first_early_scale_sum]

end MonoidProduct.FixedHeight
