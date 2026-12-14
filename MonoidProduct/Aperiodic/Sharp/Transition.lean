import MonoidProduct.Aperiodic.Sharp.Envelope
import MonoidProduct.Aperiodic.Sharp.Estimate

set_option linter.style.header false

/-!
# The square-root transition for the worst-case aperiodic product

Divide the logarithmic bounds by `log₂ n`. If the normalized overhead tends to
zero, the minimum in the lower bound is eventually attained by the cube root.
-/

namespace MonoidProduct.Sharp
open Filter Topology

/-- For any sufficiently large size budgets, the worst-case query cost is
`n^(1/2 + o(1))` precisely when `N n = o((log₂ n)³)`. -/
theorem envelope_transition {N : ℕ → ℕ} (hN : ∀ᶠ n in atTop, 2 ^ 27 ≤ N n) :
    Tendsto (fun n => Real.logb 2 (aperiodicEnvelope (N n) n / Real.sqrt n) / Real.logb 2 n)
      atTop (𝓝 0) ↔
    Tendsto (fun n => (N n : ℝ) / (Real.logb 2 n) ^ 3) atTop (𝓝 0) := by
  let F (n : ℕ) := Real.logb 2 (aperiodicEnvelope (N n) n / Real.sqrt n) / Real.logb 2 n
  let R (n : ℕ) := (N n : ℝ) ^ (1 / 3 : ℝ) / Real.logb 2 n
  have hpow (n : ℕ) : (N n : ℝ) / (Real.logb 2 n) ^ 3 = R n ^ 3 := by
    unfold R
    rw [div_pow, show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.rpow_inv_natCast_pow (by positivity) (by norm_num)]
  have hb : ∀ᶠ n in atTop, 0 ≤ R n ∧ min (R n) 1 ≤ 160 * F n ∧
      F n ≤ exponentConst 16 * R n := by
    filter_upwards [hN, eventually_ge_atTop (2 ^ 2048), eventually_gt_atTop 1] with n hN hn hn'
    have hl := Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hn' : (1 : ℝ) < n)
    obtain ⟨ha, hb⟩ := envelope_log_bounds ideal_estimate hN hn
    unfold F R
    refine ⟨by positivity, ?_, ?_⟩
    · nth_rw 2 [← div_self hl.ne']
      rw [min_div_div_right hl.le, ← mul_div_assoc, div_le_div_iff_of_pos_right hl, mul_comm]
      exact (div_le_iff₀ (by norm_num)).mp ha
    · rw [← mul_div_assoc, div_le_div_iff_of_pos_right hl]
      exact hb.trans (mul_le_mul_of_nonneg_left (min_le_left _ _)
        (by unfold exponentConst; positivity))
  simp only [hpow]
  constructor
  · intro h
    have ht : Tendsto (fun n => 160 * F n) atTop (𝓝 0) := by simpa using h.const_mul 160
    have hr : Tendsto R atTop (𝓝 0) := by
      refine tendsto_const_nhds.squeeze' ht (hb.mono fun _ h => h.1) ?_
      filter_upwards [hb, ht.eventually_lt_const zero_lt_one] with n h hn
      exact (min_le_iff.mp h.2.1).resolve_right hn.not_ge
    simpa using hr.pow 3
  · intro h
    have hr : Tendsto R atTop (𝓝 0) := by
      have ht := h.rpow_const (p := ((3 : ℕ) : ℝ)⁻¹) (Or.inr (by positivity))
      rw [Real.zero_rpow (by norm_num)] at ht
      exact ht.congr' (hb.mono fun _ h => Real.pow_rpow_inv_natCast h.1 (by norm_num))
    have ht : Tendsto (fun n => exponentConst 16 * R n) atTop (𝓝 0) := by
      simpa using hr.const_mul (exponentConst 16)
    refine tendsto_const_nhds.squeeze' ht ?_ (hb.mono fun _ h => h.2.2)
    filter_upwards [hb] with n h
    change 0 ≤ F n
    linarith [(le_min h.1 zero_le_one).trans h.2.1]

end MonoidProduct.Sharp
