import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostExponents
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic

set_option linter.style.header false

/-! # Sharp factorial bounds for public-scale logarithmic moments -/
namespace MonoidProduct.FixedHeight
open scoped BigOperators

/-- A polynomial-geometric moment costs `p!` times the inverse gap to
power `p+1`. The binomial-series proof avoids unspecified integral constants. -/
theorem polynomial_geometric_factorial_sum_le {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (p N : ℕ) :
    (∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ p * r ^ j) ≤
      (p.factorial : ℝ) / (1 - r) ^ (p + 1) := by
  have hnorm : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hr1
  have hs := hasSum_choose_mul_geometric_of_norm_lt_one p hnorm
  have hsum : (∑ j ∈ Finset.range N, ((j + p).choose p : ℝ) * r ^ j) ≤
      1 / (1 - r) ^ (p + 1) := by
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun j _ => by positivity)
  calc
    _ ≤ ∑ j ∈ Finset.range N, (p.factorial : ℝ) * (((j + p).choose p : ℝ) * r ^ j) := by
      apply Finset.sum_le_sum
      intro j _
      have hn := Nat.pow_succ_le_ascFactorial (j + 1) p
      rw [Nat.ascFactorial_eq_factorial_mul_choose] at hn
      have hh : ((j : ℝ) + 1) ^ p ≤ (p.factorial : ℝ) * ((j + p).choose p : ℝ) := by
        exact_mod_cast hn
      have hm := mul_le_mul_of_nonneg_right hh (pow_nonneg hr j)
      simpa only [mul_assoc] using hm
    _ = (p.factorial : ℝ) * ∑ j ∈ Finset.range N, ((j + p).choose p : ℝ) * r ^ j := by
      rw [Finset.mul_sum]
    _ ≤ (p.factorial : ℝ) * (1 / (1 - r) ^ (p + 1)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- The late-scale dyadic logarithmic moment has the source's factorial
and inverse-exponent dependence, with the explicit absolute base four. -/
theorem dyadic_polynomial_factorial_sum_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (p N : ℕ) :
    (∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ p * ((2 : ℝ) ^ (-α)) ^ j) ≤
      (p.factorial : ℝ) * (4 / α) ^ (p + 1) := by
  have hr : 0 ≤ (2 : ℝ) ^ (-α) := Real.rpow_nonneg (by norm_num) _
  have hr1 : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  apply (polynomial_geometric_factorial_sum_le hr hr1 p N).trans
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (1 - (2 : ℝ) ^ (-α)))
    (dyadic_geometric_gap_inv_le hα hα1) (p + 1)
  have hm := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ p.factorial by positivity)
  simpa only [div_pow, one_pow, mul_one_div] using hm

/-- Specialization to the scheduled public-thinning exponent. -/
theorem sampler_late_factorial_sum_le (t p N : ℕ) :
    (∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ p *
      ((2 : ℝ) ^ (-samplerAlpha t)) ^ j) ≤
        (p.factorial : ℝ) * (4 / samplerAlpha t) ^ (p + 1) :=
  dyadic_polynomial_factorial_sum_le (samplerAlpha_pos t) (samplerAlpha_le_one t) p N

end MonoidProduct.FixedHeight
