import MonoidProduct.Dyck.M2.StratifiedMaskIsolation

set_option linter.style.header false

/-!
# A sufficient polynomial lower tail for stratified reset counts

The source argument uses Chernoff bounds, but a second-moment bound suffices:
`Var(r) ≤ μ` gives `Pr[r < μ/2] ≤ 4/μ`. Across geometrically spaced scales
this is summable, including after multiplication by the erroneous-finder cost
factor `μ^(1/4)`. Every estimate is for the actual finite uniform mask space.
-/

namespace MonoidProduct.M2
open scoped BigOperators

/-- The second moment of the eligible reset count is at most `μ²+μ`.
Only the proved single-site and distinct-pair inclusion bounds are used. -/
theorem stratified_reset_second_moment {k b : ℕ} (hb : 0 < b)
    (R : Finset (StratifiedSite k b)) :
    stratifiedAverage (fun σ => (stratifiedResetCount R σ : ℝ) ^ 2) ≤
      ((R.card : ℝ) / b) ^ 2 + (R.card : ℝ) / b := by
  classical
  have he (σ : StratifiedMask k b) : (stratifiedResetCount R σ : ℝ) ^ 2 =
      ∑ e ∈ R, ∑ f ∈ R, if σ.Selects e ∧ σ.Selects f then (1 : ℝ) else 0 := by
    rw [stratifiedResetCount_eq_sum, pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    by_cases he : σ.Selects e <;> by_cases hf : σ.Selects f <;> simp [he, hf]
  simp_rw [he, stratifiedAverage_sum]
  have hpair (e f : StratifiedSite k b) :
      stratifiedAverage (fun σ => if σ.Selects e ∧ σ.Selects f then (1 : ℝ) else 0) ≤
        1 / (b : ℝ) ^ 2 + if f = e then 1 / (b : ℝ) else 0 := by
    by_cases hfe : f = e
    · subst f
      simp only [and_self, stratified_select_probability hb, ite_true]
      have : 0 ≤ 1 / (b : ℝ) ^ 2 := by positivity
      linarith
    · simpa only [hfe, ite_false, add_zero] using stratified_pair_probability_le hb e f hfe
  calc
    _ ≤ ∑ e ∈ R, ∑ f ∈ R, (1 / (b : ℝ) ^ 2 + if f = e then 1 / (b : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro e _
      exact Finset.sum_le_sum (fun f _ => hpair e f)
    _ = ((R.card : ℝ) / b) ^ 2 + (R.card : ℝ) / b := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      simp only [Finset.sum_ite_eq']
      have hdiag : (∑ e ∈ R, if e ∈ R then 1 / (b : ℝ) else 0) = R.card / (b : ℝ) := by
        simp [div_eq_mul_inv]
      rw [hdiag]
      ring

/-- The actual finite-mask variance is at most the exact mean `μ=m/b`. -/
theorem stratified_reset_variance {k b : ℕ} (hb : 0 < b)
    (R : Finset (StratifiedSite k b)) :
    stratifiedAverage (fun σ => ((stratifiedResetCount R σ : ℝ) - R.card / (b : ℝ)) ^ 2) ≤
      (R.card : ℝ) / b := by
  let μ : ℝ := R.card / (b : ℝ)
  have he (σ : StratifiedMask k b) : ((stratifiedResetCount R σ : ℝ) - μ) ^ 2 =
      (stratifiedResetCount R σ : ℝ) ^ 2 - 2 * μ * (stratifiedResetCount R σ : ℝ) + μ ^ 2 := by
    ring
  change stratifiedAverage (fun σ => ((stratifiedResetCount R σ : ℝ) - μ) ^ 2) ≤ μ
  simp_rw [he]
  rw [stratifiedAverage_add, stratifiedAverage_sub, stratifiedAverage_mul,
    stratifiedAverage_const hb, stratified_average_resetCount hb]
  have hm := stratified_reset_second_moment hb R
  change stratifiedAverage (fun σ => (stratifiedResetCount R σ : ℝ) ^ 2) ≤ μ ^ 2 + μ at hm
  change stratifiedAverage (fun σ => (stratifiedResetCount R σ : ℝ) ^ 2) - 2 * μ * μ + μ ^ 2 ≤ μ
  linarith

/-- Polynomial lower tail sufficient for both scale selection and wrong-scale
finder costs: the probability of fewer than half the mean resets is `≤4/μ`. -/
theorem stratified_reset_lower_tail {k b : ℕ} (hb : 0 < b)
    (R : Finset (StratifiedSite k b)) (hR : 0 < R.card) :
    stratifiedAverage (fun σ => if (stratifiedResetCount R σ : ℝ) <
      ((R.card : ℝ) / b) / 2 then 1 else 0) ≤ 4 / ((R.card : ℝ) / b) := by
  classical
  let μ : ℝ := R.card / (b : ℝ)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hR0 : (0 : ℝ) < R.card := by exact_mod_cast hR
  have hμ : 0 < μ := div_pos hR0 hb0
  have hpoint (σ : StratifiedMask k b) :
      (if (stratifiedResetCount R σ : ℝ) < μ / 2 then (1 : ℝ) else 0) ≤
        if μ ^ 2 / 4 < ((stratifiedResetCount R σ : ℝ) - μ) ^ 2 then 1 else 0 := by
    by_cases h : (stratifiedResetCount R σ : ℝ) < μ / 2
    · have hs : μ ^ 2 / 4 < ((stratifiedResetCount R σ : ℝ) - μ) ^ 2 := by
        have hn : 0 ≤ (stratifiedResetCount R σ : ℝ) := by positivity
        nlinarith
      simp only [h, hs, ite_true, le_refl]
    · simp only [h, ite_false]
      positivity
  have hmarkov := stratified_markov
    (fun σ => ((stratifiedResetCount R σ : ℝ) - μ) ^ 2)
    (fun _ => sq_nonneg _) (μ ^ 2 / 4) (by positivity)
  have hvariance := stratified_reset_variance hb R
  change stratifiedAverage (fun σ => ((stratifiedResetCount R σ : ℝ) - μ) ^ 2) ≤ μ
    at hvariance
  calc
    _ ≤ stratifiedAverage (fun σ =>
      if μ ^ 2 / 4 < ((stratifiedResetCount R σ : ℝ) - μ) ^ 2 then 1 else 0) :=
        stratifiedAverage_mono hpoint
    _ ≤ _ := hmarkov
    _ ≤ μ / (μ ^ 2 / 4) := div_le_div_of_nonneg_right hvariance (by positivity)
    _ = 4 / μ := by field_simp

/-- The mean alone bounds the probability of any eligible reset by `μ=m/b`.
This is the late-stage bound even on masks violating a volume promise. -/
theorem stratified_reset_positive_probability {k b : ℕ} (hb : 0 < b)
    (R : Finset (StratifiedSite k b)) :
    stratifiedAverage (fun σ => if 0 < stratifiedResetCount R σ then 1 else 0) ≤
      (R.card : ℝ) / b := by
  classical
  rw [← stratified_average_resetCount hb R]
  apply stratifiedAverage_mono
  intro σ
  by_cases h : 0 < stratifiedResetCount R σ
  · simp only [h, ite_true]
    exact_mod_cast h
  · simp only [h, ite_false]
    positivity

end MonoidProduct.M2
