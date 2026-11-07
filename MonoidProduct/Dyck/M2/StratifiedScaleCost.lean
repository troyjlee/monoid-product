import MonoidProduct.Dyck.M2.StratifiedStageEnvelope
import MonoidProduct.Dyck.M2.StratifiedScalePreparation

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Summable physical cost of the concrete dyadic estimator -/
namespace MonoidProduct.M2

/-- Public constant for a stage whose padding length is at most `(D+1)n`. -/
noncomputable def stageCapCoefficient (F : StratifiedDetectorFamily) (C D e a : ℕ) : ℝ :=
  65536 * (e + a : ℕ) * F.coefficient * ((C : ℝ) + 1) * Real.sqrt ((D : ℝ) + 1) /
    (1 - thresholdRatio) ^ 2

/-- Every public stage coefficient is nonnegative. -/
theorem stageCapCoefficient_nonneg (F : StratifiedDetectorFamily) (C D e a : ℕ) :
    0 ≤ stageCapCoefficient F C D e a := by
  have := F.coefficient_ge_one
  unfold stageCapCoefficient
  positivity

/-- The actual stage's full cap has a quarter-power block-size saving. -/
theorem stage_cost_cap_physical (F : StratifiedDetectorFamily)
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b) (C D e a : ℕ) (hcap : b ≤ D * n)
    (x : M2Word n) :
    (stratifiedDetectorStage F hn hb C e a).cost x ≤
      stageCapCoefficient F C D e a * Real.sqrt (n : ℝ) * (b : ℝ) ^ (-1 / 4 : ℝ) := by
  have h := stratifiedDetectorStage_cost_cap F hn hb C e a x
  have hs := eligibleDetectorScale_padded_le (K := F.coefficient) (by linarith [F.coefficient_ge_one]) hb C D hcap
  unfold eligibleScheduleConstant at h
  have hm := mul_le_mul_of_nonneg_left hs
    (show (0 : ℝ) ≤ 32768 * (e + a : ℕ) by positivity)
  have hd := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hm (sq_nonneg (1 - thresholdRatio)))
    (by norm_num : (0 : ℝ) ≤ 2)
  apply h.trans
  convert hd using 1 <;> unfold stageCapCoefficient <;> ring

/-- At early scales the true expected cost has an additional density power saving. -/
theorem stage_cost_early_physical (F : StratifiedDetectorFamily)
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b) (C D e : ℕ) {a : ℕ} (ha : 0 < a)
    (hcap : b ≤ D * n) (x : M2Word n) (hμ : 2 ≤ (resetCount x : ℝ) / b) :
    (stratifiedDetectorStage F hn hb C e a).cost x ≤
      stageCapCoefficient F C D e a * Real.sqrt (n : ℝ) * (b : ℝ) ^ (-1 / 4 : ℝ) *
        ((8 + 4 / (1 - stageEnvelopeRatio) ^ 2) *
          ((resetCount x : ℝ) / b) ^ (-1 / 8 : ℝ)) := by
  have h := stratifiedDetectorStage_cost_envelope F hn hb C e ha x hμ
  have hs := eligibleDetectorScale_padded_le (K := F.coefficient) (by linarith [F.coefficient_ge_one]) hb C D hcap
  unfold eligibleScheduleConstant at h
  have hm := mul_le_mul_of_nonneg_left hs
    (show (0 : ℝ) ≤ 32768 * (e + a : ℕ) by positivity)
  have he : 0 ≤ (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) *
      ((resetCount x : ℝ) / b) ^ (-1 / 8 : ℝ) := by positivity
  have hd := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm he)
      (sq_nonneg (1 - thresholdRatio))) (by norm_num : (0 : ℝ) ≤ 2)
  apply h.trans
  convert hd using 1 <;> unfold stageCapCoefficient <;> ring

/-- A factor-`c` comparison of positive scales controls their reciprocal eighth powers. -/
theorem reciprocal_eighth_compare {u v c : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hc : 1 ≤ c) (h : v ≤ c * u) : u ^ (-1 / 8 : ℝ) ≤ c * v ^ (-1 / 8 : ℝ) := by
  have hc0 : 0 < c := by linarith
  have hd : v / c ≤ u := (div_le_iff₀ hc0).mpr (by nlinarith)
  have hr := Real.rpow_le_rpow_of_nonpos (show 0 < v / c by positivity) hd
    (by norm_num : (-1 / 8 : ℝ) ≤ 0)
  have hpow : c ^ (-1 / 8 : ℝ) = (c ^ (1 / 8 : ℝ))⁻¹ := by
    rw [show (-1 / 8 : ℝ) = -(1 / 8) by ring, Real.rpow_neg hc0.le]
  rw [Real.div_rpow hv.le hc0.le, hpow, div_inv_eq_mul] at hr
  have hp : c ^ (1 / 8 : ℝ) ≤ c := by
    calc
      _ ≤ c ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
      _ = _ := Real.rpow_one _
  exact hr.trans (by nlinarith [Real.rpow_nonneg hv.le (-1 / 8 : ℝ)])

/-- The block-size and density powers separate into two summable eighth powers. -/
theorem stage_density_power_factor {m b : ℝ} (hm : 0 < m) (hb : 0 < b) :
    b ^ (-1 / 4 : ℝ) * (m / b) ^ (-1 / 8 : ℝ) =
      m ^ (-1 / 8 : ℝ) * b ^ (-1 / 8 : ℝ) := by
  rw [Real.div_rpow hm.le hb.le]
  have he : b ^ (-1 / 4 : ℝ) / b ^ (-1 / 8 : ℝ) = b ^ (-1 / 8 : ℝ) := by
    rw [← Real.rpow_sub hb]
    norm_num
  calc
    _ = m ^ (-1 / 8 : ℝ) * (b ^ (-1 / 4 : ℝ) / b ^ (-1 / 8 : ℝ)) := by ring
    _ = _ := by rw [he]

/-- Every early or late stage has one common envelope, including zero-reset inputs. -/
theorem stage_cost_uniform_envelope (F : StratifiedDetectorFamily)
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b) (C D e : ℕ) {a : ℕ} (ha : 0 < a)
    (hcap : b ≤ D * n) (x : M2Word n) :
    (stratifiedDetectorStage F hn hb C e a).cost x ≤
      (3 * (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) * stageCapCoefficient F C D e a) *
        Real.sqrt (n : ℝ) * rootEnvelope (resetCount x) * (b : ℝ) ^ (-1 / 8 : ℝ) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hA := stageCapCoefficient_nonneg F C D e a
  have hn0 := Real.sqrt_nonneg (n : ℝ)
  have hd : 1 ≤ 8 + 4 / (1 - stageEnvelopeRatio) ^ 2 := by
    have hh : 0 ≤ (4 : ℝ) / (1 - stageEnvelopeRatio) ^ 2 := by positivity
    linarith
  have hpow := Real.rpow_nonneg hb0.le (-1 / 8 : ℝ)
  by_cases hμ : 2 ≤ (resetCount x : ℝ) / b
  · have hm0 : (0 : ℝ) < resetCount x := by
      have hh := (le_div_iff₀ hb0).mp hμ
      nlinarith
    have hm1 : (1 : ℝ) ≤ resetCount x := by exact_mod_cast (show 0 < resetCount x by exact_mod_cast hm0)
    have he := reciprocal_eighth_compare hm0
      (show (0 : ℝ) < (resetCount x : ℝ) + 1 by positivity) (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : (resetCount x : ℝ) + 1 ≤ 2 * resetCount x)
    have h := stage_cost_early_physical F hn hb C D e ha hcap x hμ
    have hf := stage_density_power_factor hm0 hb0
    have hre : (resetCount x : ℝ) ^ (-1 / 8 : ℝ) ≤ 2 * rootEnvelope (resetCount x) := he
    have hr := rootEnvelope_pos (resetCount x)
    calc
      _ ≤ _ := h
      _ = stageCapCoefficient F C D e a * Real.sqrt (n : ℝ) *
          (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) *
          ((resetCount x : ℝ) ^ (-1 / 8 : ℝ) * (b : ℝ) ^ (-1 / 8 : ℝ)) := by
        rw [← hf]
        ring
      _ ≤ _ := by
        have h3 : (resetCount x : ℝ) ^ (-1 / 8 : ℝ) ≤
            3 * rootEnvelope (resetCount x) := by linarith
        have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hpow)
          (show 0 ≤ stageCapCoefficient F C D e a * Real.sqrt (n : ℝ) *
            (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) by positivity)
        convert hh using 1 <;> ring
  · have hm : (resetCount x : ℝ) + 1 ≤ 3 * b := by
      have hh := (div_lt_iff₀ hb0).mp (lt_of_not_ge hμ)
      linarith
    have he := reciprocal_eighth_compare hb0
      (show (0 : ℝ) < (resetCount x : ℝ) + 1 by positivity) (by norm_num : (1 : ℝ) ≤ 3) hm
    have hre : (b : ℝ) ^ (-1 / 8 : ℝ) ≤ 3 * rootEnvelope (resetCount x) := he
    have hbq : (b : ℝ) ^ (-1 / 4 : ℝ) =
        (b : ℝ) ^ (-1 / 8 : ℝ) * (b : ℝ) ^ (-1 / 8 : ℝ) := by
      rw [← Real.rpow_add hb0]
      norm_num
    have h := stage_cost_cap_physical F hn hb C D e a hcap x
    rw [hbq] at h
    have hr := rootEnvelope_pos (resetCount x)
    calc
      _ ≤ _ := h
      _ ≤ _ := by
        have h3 : (b : ℝ) ^ (-1 / 8 : ℝ) ≤
            3 * (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) * rootEnvelope (resetCount x) := by
          nlinarith
        have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hpow)
          (mul_nonneg hA hn0)
        convert hh using 1 <;> ring

/-- The dyadic eighth-power stage weights have a uniform finite geometric sum. -/
theorem scale_eighth_sum_le (t : ℕ) :
    (∑ i : Fin t, ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 8 : ℝ)) ≤
      1 / (1 - stageEnvelopeRatio) := by
  have he (i : ℕ) : ((2 ^ i : ℕ) : ℝ) ^ (-1 / 8 : ℝ) = stageEnvelopeRatio ^ i := by
    unfold stageEnvelopeRatio
    rw [Real.rpow_pow_comm (by norm_num)]
    norm_cast
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => stageEnvelopeRatio ^ i) t]
  have hs := hasSum_geometric_of_lt_one stageEnvelopeRatio_mem.1.le stageEnvelopeRatio_mem.2
  rw [one_div, ← hs.tsum_eq]
  exact hs.summable.sum_le_tsum _ (fun i _ => pow_nonneg stageEnvelopeRatio_mem.1.le i)

/-- The complete actual scale estimator has the desired inputwise summable
envelope. This includes every mask and every erroneous detector branch. -/
theorem stratifiedScalePreparation_cost_envelope (F : StratifiedDetectorFamily)
    {n : ℕ} (hn : 0 < n) (C D e : ℕ) {a : ℕ} (ha : 0 < a) (t : ℕ)
    (hcap : ∀ i : Fin t, 2 ^ i.val ≤ D * n) (x : M2Word n) :
    (stratifiedScalePreparation F hn C e a t).cost x ≤
      (3 * (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) * stageCapCoefficient F C D e a /
        (1 - stageEnvelopeRatio)) * Real.sqrt (n : ℝ) * rootEnvelope (resetCount x) := by
  have hA := stageCapCoefficient_nonneg F C D e a
  have hr := rootEnvelope_pos (resetCount x)
  have hc : 0 ≤ (3 * (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) *
      stageCapCoefficient F C D e a) * Real.sqrt (n : ℝ) * rootEnvelope (resetCount x) := by
    positivity
  calc
    _ ≤ ∑ i : Fin t, (stratifiedDetectorStage F hn (Nat.two_pow_pos i.val) C e a).cost x :=
      firstNoPreparation_cost_le t _ x
    _ ≤ ∑ i : Fin t,
        (3 * (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) * stageCapCoefficient F C D e a) *
        Real.sqrt (n : ℝ) * rootEnvelope (resetCount x) *
          ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 8 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact stage_cost_uniform_envelope F hn (Nat.two_pow_pos i.val) C D e ha (hcap i) x
    _ = ((3 * (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) * stageCapCoefficient F C D e a) *
        Real.sqrt (n : ℝ) * rootEnvelope (resetCount x)) *
        ∑ i : Fin t, ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 8 : ℝ) := by rw [Finset.mul_sum]
    _ ≤ ((3 * (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) * stageCapCoefficient F C D e a) *
        Real.sqrt (n : ℝ) * rootEnvelope (resetCount x)) *
        (1 / (1 - stageEnvelopeRatio)) := mul_le_mul_of_nonneg_left (scale_eighth_sum_le t) hc
    _ = _ := by ring

end MonoidProduct.M2
