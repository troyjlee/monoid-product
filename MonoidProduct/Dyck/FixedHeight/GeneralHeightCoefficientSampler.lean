import MonoidProduct.Dyck.FixedHeight.GeneralHeightCoefficientFinder

set_option linter.style.header false
set_option maxRecDepth 4000

/-! # Quadratic per-level bounds for actual normalized sampler coefficients -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 GeneralSamplerStage GeneralIsolation

/-- A fixed physical enlargement contributes at most ten binary bits. -/
theorem stronger_scale_power_le (t : ℕ) :
    (1024 : ℝ) ^ (heightTheta t / 2) ≤ (2 : ℝ) ^ 10 := by
  have hh := heightTheta_lt_half t
  calc
    _ ≤ (1024 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by norm_num

/-- The fixed enlargement's logarithm contributes at most ten bits per degree. -/
theorem stronger_scale_log_le (d : ℕ) :
    (1 + Real.log (1024 : ℝ)) ^ d ≤ (2 : ℝ) ^ (10 * d) := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1024)
  have hl := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1024)
  have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.log (1024 : ℝ))
    (show 1 + Real.log (1024 : ℝ) ≤ (2 : ℝ) ^ 10 by norm_num; linarith) d
  simpa only [← pow_mul] using hpow

/-- The actual fresh finder/isolation coefficient fits a quadratic level
exponent plus a linear target-horizon exponent on the stated public tiers. -/
theorem freshChargeCoefficient_dyadic (h q G D t d : ℕ)
    (hqt : q ≤ t) (hth : t ≤ h) (hD : D ≤ 16 + 2 * h)
    (hG : G ≤ 2 ^ (2 * h + 4)) (hd : d ≤ 2 * t) :
    GeneralFinish.freshChargeCoefficient q G D t d ≤
      (2 : ℝ) ^ (256 * (h + (t + 1) ^ 2)) := by
  have hf := inheritedFinderCoefficient_dyadic h q D (hqt.trans hth) hD
  have hr := finderRounds_dyadic h q D (hqt.trans hth) hD
  have ha := sampler_allowance_dyadic h G hG
  have hs := stronger_scale_power_le t
  have hl := stronger_scale_log_le d
  have hm := sampler_factorial_moment_dyadic (t + 1) d (by omega)
  have hn : 0 ≤ inheritedFinderCoefficient q D 1 := by
    unfold inheritedFinderCoefficient
    have := finderRoot_nonneg (2 * (D + 2)) 2
    positivity
  have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1024)
  have hα := samplerAlpha_pos (t + 1)
  unfold GeneralFinish.freshChargeCoefficient
  calc
    _ ≤ 32 * (2 : ℝ) ^ (2 * h + 32 + 6 * q) * 2 ^ (h + 8) *
        2 ^ (2 * h + 36) * 2 ^ 10 * 2 ^ (10 * d) * 2 ^ (10 * (t + 2) ^ 2) := by
      gcongr
    _ = 2 ^ (5 + (2 * h + 32 + 6 * q) + (h + 8) + (2 * h + 36) + 10 +
        10 * d + 10 * (t + 2) ^ 2) := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num]
      simp only [← pow_add]
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      nlinarith

/-- The fixed successor decay gap has inverse at most32. -/
theorem stageEnvelope_inverse_gap_le : 1 / (1 - stageEnvelopeRatio) ≤ (32 : ℝ) := by
  have hh := dyadic_geometric_gap_inv_le (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (1 : ℝ) / 8 ≤ 1)
  norm_num at hh
  simpa only [stageEnvelopeRatio, one_div, neg_div] using hh

/-- The actual successor/verifier coefficient has only linear horizon loss. -/
theorem successorChargeCoefficient_dyadic (h G : ℕ) (hG : G ≤ 2 ^ (2 * h + 4)) :
    GeneralFinish.successorChargeCoefficient G ≤ (2 : ℝ) ^ (2 * h + 59) := by
  have ha := sampler_allowance_dyadic h G hG
  have hgap := stageEnvelope_inverse_gap_le
  have hden : 0 < 1 - stageEnvelopeRatio := by linarith [stageEnvelopeRatio_mem.2]
  unfold GeneralFinish.successorChargeCoefficient
  rw [div_eq_mul_one_div]
  calc
    _ ≤ (2 : ℝ) ^ 18 * 2 ^ (2 * h + 36) * 2 ^ 5 := by
      apply mul_le_mul _ (by norm_num at hgap ⊢; exact hgap) (by positivity) (by positivity)
      exact mul_le_mul (by norm_num) ha (by positivity) (by positivity)
    _ = _ := by simp only [← pow_add]; congr 1; omega

/-- The implemented total normalized nonempty sampler coefficient has an
absolute quadratic per-level exponent, rather than an unspecified height constant. -/
theorem samplerChargeCoefficient_dyadic (h q G D t d : ℕ)
    (hqt : q ≤ t) (hth : t ≤ h) (hD : D ≤ 16 + 2 * h)
    (hG : G ≤ 2 ^ (2 * h + 4)) (hd : d ≤ 2 * t) :
    GeneralFinish.samplerChargeCoefficient q G D t d ≤
      (2 : ℝ) ^ (512 * (h + (t + 1) ^ 2)) := by
  let E := 256 * (h + (t + 1) ^ 2)
  have hf := freshChargeCoefficient_dyadic h q G D t d hqt hth hD hG hd
  have hs : GeneralFinish.successorChargeCoefficient G ≤ (2 : ℝ) ^ E := by
    apply (successorChargeCoefficient_dyadic h G hG).trans
    apply pow_le_pow_right₀ (by norm_num)
    dsimp [E]
    nlinarith
  have hb : (2 : ℝ) ^ (88 * (t + 1) ^ 2) ≤ (2 : ℝ) ^ E := by
    apply pow_le_pow_right₀ (by norm_num)
    dsimp [E]
    nlinarith
  have hsum : GeneralFinish.samplerChargeCoefficient q G D t d ≤ 4 * (2 : ℝ) ^ E := by
    unfold GeneralFinish.samplerChargeCoefficient
    change GeneralFinish.freshChargeCoefficient q G D t d ≤ (2 : ℝ) ^ E at hf
    linarith
  apply hsum.trans
  calc
    4 * (2 : ℝ) ^ E = 2 ^ (E + 2) := by rw [pow_add]; norm_num; ring
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      dsimp [E]
      nlinarith

/-- Instantiation on the nested gap and density tiers used by the physical induction. -/
theorem samplerChargeCoefficient_tier_bound (h t d : ℕ) (ht : t ≤ h) (hd : d ≤ 2 * t) :
    GeneralFinish.samplerChargeCoefficient t (generalHeightGapTier h t)
      (generalHeightDensityTier h t) t d ≤ (2 : ℝ) ^ (512 * (h + (t + 1) ^ 2)) :=
  samplerChargeCoefficient_dyadic h t _ _ t d le_rfl ht
    (generalHeightDensityTier_le h t) (generalHeightGapTier_le h t) hd

end MonoidProduct.FixedHeight
