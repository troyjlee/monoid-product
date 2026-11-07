import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostMoments

set_option linter.style.header false

/-! # Explicit finite sums over public-thinning scales

These are analytic estimates for a supplied per-scale cost contract. They do
not construct the measured sampler or assert its per-scale cost contract.
-/
namespace MonoidProduct.FixedHeight
open scoped BigOperators

/-- Early dyadic scales at event levels at least two have total geometric
weight at most `8/α_t`, independent of the number of scales. -/
theorem sampler_early_scale_sum_le {t : ℕ} (ht : 2 ≤ t) (N : ℕ) :
    (∑ j ∈ Finset.range N, ((2 : ℝ) ^ (samplerNu t - samplerAlpha t)) ^ j) ≤
      8 / samplerAlpha t := by
  let a := samplerAlpha t - samplerNu t
  have ha : 0 < a := by
    have := sampler_early_gap ht
    have := samplerAlpha_pos t
    dsimp [a]
    linarith
  have ha1 : a ≤ 1 := by
    have := samplerAlpha_le_one t
    have := samplerNu_pos t
    dsimp [a]
    linarith
  have hr : 0 ≤ (2 : ℝ) ^ (-a) := Real.rpow_nonneg (by norm_num) _
  have hr1 : (2 : ℝ) ^ (-a) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hs := hasSum_geometric_of_lt_one hr hr1
  have hsum : (∑ j ∈ Finset.range N, ((2 : ℝ) ^ (-a)) ^ j) ≤
      1 / (1 - (2 : ℝ) ^ (-a)) := by
    rw [one_div, ← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun j _ => pow_nonneg hr j)
  have hgap : 4 / a ≤ 8 / samplerAlpha t := by
    apply (div_le_div_iff₀ ha (samplerAlpha_pos t)).2
    have := sampler_early_gap ht
    dsimp [a]
    linarith
  have he : samplerNu t - samplerAlpha t = -a := by dsimp [a]; ring
  rw [he]
  exact hsum.trans ((dyadic_geometric_gap_inv_le ha ha1).trans hgap)

/-- At the exceptional first level, every early-scale weight equals one;
the loss is exactly the number of scales, not a divergent geometric constant. -/
theorem sampler_first_early_scale_sum (N : ℕ) :
    (∑ j ∈ Finset.range N, ((2 : ℝ) ^ (samplerNu 1 - samplerAlpha 1)) ^ j) = N := by
  simp [sampler_first_exponents.1, sampler_first_exponents.2]

/-- Late dyadic scales absorb any explicit logarithm degree with a public
coefficient, independent of the finite schedule depth. -/
theorem sampler_late_scale_sum_le (t p N : ℕ) :
    (∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ p *
      ((2 : ℝ) ^ (-samplerAlpha t)) ^ j) ≤
        (4 * ((p : ℝ) + 1) / samplerAlpha t) ^ (2 * p + 1) :=
  dyadic_polynomial_geometric_sum_le (samplerAlpha_pos t) (samplerAlpha_le_one t) p N

/-- The logarithm convention is submultiplicative for scales at least one. -/
theorem one_add_log_mul_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    1 + Real.log (x * y) ≤ (1 + Real.log x) * (1 + Real.log y) := by
  rw [Real.log_mul (by linarith : x ≠ 0) (by linarith : y ≠ 0)]
  have hxlog := Real.log_nonneg hx
  have hylog := Real.log_nonneg hy
  nlinarith

/-- A dyadic scale adds at most its index to the logarithmic factor. -/
theorem one_add_log_mul_dyadic_le {x : ℝ} (hx : 1 ≤ x) (j : ℕ) :
    1 + Real.log (x * (2 : ℝ) ^ j) ≤ (1 + Real.log x) * ((j : ℝ) + 1) := by
  have h := one_add_log_mul_le hx (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ j)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by linarith [Real.log_nonneg hx])
  rw [Real.log_pow]
  have hl : Real.log 2 ≤ (1 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

/-- An actual logarithmic late-scale schedule has a finite cap linear in
its preceding coefficient `H`, with all degree and exponent losses explicit. -/
theorem sampler_late_log_cost_sum_le {H x : ℝ} (hH : 0 ≤ H) (hx : 1 ≤ x)
    (t p N : ℕ) :
    (∑ j ∈ Finset.range N, H * (1 + Real.log (x * (2 : ℝ) ^ j)) ^ p *
      ((2 : ℝ) ^ (-samplerAlpha t)) ^ j) ≤
        H * (1 + Real.log x) ^ p *
          (4 * ((p : ℝ) + 1) / samplerAlpha t) ^ (2 * p + 1) := by
  calc
    _ ≤ ∑ j ∈ Finset.range N, H * (1 + Real.log x) ^ p *
        (((j : ℝ) + 1) ^ p * ((2 : ℝ) ^ (-samplerAlpha t)) ^ j) := by
      apply Finset.sum_le_sum
      intro j _
      have hxj : 1 ≤ x * (2 : ℝ) ^ j :=
        one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ (by norm_num))
      have hp := pow_le_pow_left₀ (by linarith [Real.log_nonneg hxj])
        (one_add_log_mul_dyadic_le hx j) p
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hH)
        (show 0 ≤ ((2 : ℝ) ^ (-samplerAlpha t)) ^ j by positivity)
      simpa only [mul_pow, mul_assoc] using hm
    _ = H * (1 + Real.log x) ^ p *
        ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ p *
          ((2 : ℝ) ^ (-samplerAlpha t)) ^ j := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sampler_late_scale_sum_le t p N)
      (by have := Real.log_nonneg hx; positivity)

/-- An actual logarithmic late-scale schedule has a finite cap linear in
its preceding coefficient `H`, with all degree and exponent losses explicit. -/
theorem sampler_late_log_cost_factorial_sum_le {H x : ℝ} (hH : 0 ≤ H) (hx : 1 ≤ x)
    (t p N : ℕ) :
    (∑ j ∈ Finset.range N, H * (1 + Real.log (x * (2 : ℝ) ^ j)) ^ p *
      ((2 : ℝ) ^ (-samplerAlpha t)) ^ j) ≤
        H * (1 + Real.log x) ^ p *
          ((p.factorial : ℝ) * (4 / samplerAlpha t) ^ (p + 1)) := by
  calc
    _ ≤ ∑ j ∈ Finset.range N, H * (1 + Real.log x) ^ p *
        (((j : ℝ) + 1) ^ p * ((2 : ℝ) ^ (-samplerAlpha t)) ^ j) := by
      apply Finset.sum_le_sum
      intro j _
      have hxj : 1 ≤ x * (2 : ℝ) ^ j :=
        one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ (by norm_num))
      have hp := pow_le_pow_left₀ (by linarith [Real.log_nonneg hxj])
        (one_add_log_mul_dyadic_le hx j) p
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hH)
        (show 0 ≤ ((2 : ℝ) ^ (-samplerAlpha t)) ^ j by positivity)
      simpa only [mul_pow, mul_assoc] using hm
    _ = H * (1 + Real.log x) ^ p *
        ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ p *
          ((2 : ℝ) ^ (-samplerAlpha t)) ^ j := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sampler_late_factorial_sum_le t p N)
      (by have := Real.log_nonneg hx; positivity)

end MonoidProduct.FixedHeight
