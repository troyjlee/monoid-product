import MonoidProduct.Dyck.FixedHeight.HeightCoefficientGeometricGap

set_option linter.style.header false

/-! # Scheduled thinning and multiplicity exponents -/
namespace MonoidProduct.FixedHeight

/-- The public-thinning decay at event level `t` is `2^(-t-1)`. -/
noncomputable def samplerAlpha (t : ℕ) : ℝ := (1 / 2 : ℝ) ^ (t + 1)

/-- The threshold multiplicity decay at event level `t` is `4^(-t)`. -/
noncomputable def samplerNu (t : ℕ) : ℝ := (1 / 4 : ℝ) ^ t

/-- Thinning decay is strictly positive at every finite level. -/
theorem samplerAlpha_pos (t : ℕ) : 0 < samplerAlpha t := by
  unfold samplerAlpha
  positivity

/-- Thinning decay never exceeds one. -/
theorem samplerAlpha_le_one (t : ℕ) : samplerAlpha t ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Threshold multiplicity decay is strictly positive. -/
theorem samplerNu_pos (t : ℕ) : 0 < samplerNu t := by
  unfold samplerNu
  positivity

/-- Threshold balancing halves the eligible-dual count exponent. -/
theorem samplerNu_eq_half_delta (t : ℕ) : samplerNu t = heightDelta t / 2 := by
  unfold samplerNu heightDelta
  ring

/-- Public thinning decay is half the remaining volume-exponent margin. -/
theorem samplerAlpha_eq_theta_margin (t : ℕ) :
    samplerAlpha t = (1 / 2 - heightTheta t) / 2 := by
  unfold samplerAlpha heightTheta
  rw [pow_succ]
  ring

/-- The first event level is precisely the equal-exponent exceptional case. -/
theorem sampler_first_exponents : samplerAlpha 1 = 1 / 4 ∧ samplerNu 1 = 1 / 4 := by
  norm_num [samplerAlpha, samplerNu]

/-- At every level at least two, multiplicity decay is at most half the
public-thinning decay. Thus the early-scale geometric loss is controlled. -/
theorem samplerNu_le_half_alpha {t : ℕ} (ht : 2 ≤ t) :
    samplerNu t ≤ samplerAlpha t / 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction n with
  | zero => norm_num [samplerNu, samplerAlpha]
  | succ n ih =>
    have ih := ih (by omega)
    have hp := samplerAlpha_pos (2 + n)
    have hn : samplerNu (2 + (n + 1)) = samplerNu (2 + n) / 4 := by
      unfold samplerNu
      rw [show 2 + (n + 1) = (2 + n) + 1 by omega, pow_succ]
      ring
    have ha : samplerAlpha (2 + (n + 1)) = samplerAlpha (2 + n) / 2 := by
      unfold samplerAlpha
      rw [show 2 + (n + 1) + 1 = (2 + n + 1) + 1 by omega, pow_succ]
      ring
    rw [hn, ha]
    linarith

/-- The early-scale geometric exponent has a definite fraction of the
thinning exponent, uniformly over all event levels at least two. -/
theorem sampler_early_gap {t : ℕ} (ht : 2 ≤ t) :
    samplerAlpha t / 2 ≤ samplerAlpha t - samplerNu t := by
  linarith [samplerNu_le_half_alpha ht]

end MonoidProduct.FixedHeight
