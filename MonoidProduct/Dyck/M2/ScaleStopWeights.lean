import MonoidProduct.Dyck.M2.StratifiedScaleSuccess

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # All-error-path cost of the scale-selected isolation call -/
namespace MonoidProduct.M2

/-- A stopped scale's reciprocal quarter-power charge has a common eighth-power envelope.
The only probability assumption is the proved early stopping tail. -/
theorem stopping_weight_envelope (m b : ℕ) (hb : 0 < b) (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hearly : 2 ≤ (m : ℝ) / b → p ≤ 8 / ((m : ℝ) / b)) :
    p * (b : ℝ) ^ (-1 / 4 : ℝ) ≤
      24 * rootEnvelope m * (b : ℝ) ^ (-1 / 8 : ℝ) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hr := rootEnvelope_pos m
  have hpow := Real.rpow_nonneg hb0.le (-1 / 8 : ℝ)
  by_cases hμ : 2 ≤ (m : ℝ) / b
  · have hm0 : (0 : ℝ) < m := by
      have hh := (le_div_iff₀ hb0).mp hμ
      nlinarith
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 0 < m by exact_mod_cast hm0)
    have hμ1 : 1 ≤ (m : ℝ) / b := by linarith
    have hi : 1 / ((m : ℝ) / b) ≤ ((m : ℝ) / b) ^ (-1 / 8 : ℝ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hμ1 (by norm_num)
    have hpe : p ≤ 8 * ((m : ℝ) / b) ^ (-1 / 8 : ℝ) := by
      calc
        p ≤ 8 / ((m : ℝ) / b) := hearly hμ
        _ = 8 * (1 / ((m : ℝ) / b)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hi (by norm_num)
    have he := reciprocal_eighth_compare hm0 (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
      (by norm_num : (1 : ℝ) ≤ 2) (by linarith : (m : ℝ) + 1 ≤ 2 * m)
    have henv : (m : ℝ) ^ (-1 / 8 : ℝ) ≤ 2 * rootEnvelope m := he
    calc
      _ ≤ (8 * ((m : ℝ) / b) ^ (-1 / 8 : ℝ)) * (b : ℝ) ^ (-1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hpe (by positivity)
      _ = 8 * ((m : ℝ) ^ (-1 / 8 : ℝ) * (b : ℝ) ^ (-1 / 8 : ℝ)) := by
        rw [← stage_density_power_factor hm0 hb0]
        ring
      _ ≤ _ := by
        have h3 : (m : ℝ) ^ (-1 / 8 : ℝ) ≤ 3 * rootEnvelope m := by linarith
        have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hpow)
          (by norm_num : (0 : ℝ) ≤ 8)
        convert hh using 1 <;> ring
  · have hm : (m : ℝ) + 1 ≤ 3 * b := by
      have hh := (div_lt_iff₀ hb0).mp (lt_of_not_ge hμ)
      linarith
    have he := reciprocal_eighth_compare hb0 (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
      (by norm_num : (1 : ℝ) ≤ 3) hm
    have henv : (b : ℝ) ^ (-1 / 8 : ℝ) ≤ 3 * rootEnvelope m := he
    have hbq : (b : ℝ) ^ (-1 / 4 : ℝ) =
        (b : ℝ) ^ (-1 / 8 : ℝ) * (b : ℝ) ^ (-1 / 8 : ℝ) := by
      rw [← Real.rpow_add hb0]
      norm_num
    calc
      _ ≤ (b : ℝ) ^ (-1 / 4 : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right hp1 (show 0 ≤ (b : ℝ) ^ (-1 / 4 : ℝ) by positivity)
      _ = _ := hbq
      _ ≤ 24 * rootEnvelope m * (b : ℝ) ^ (-1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hpow

/-- Every actual finite stopping label, including the initial terminal branch,
satisfies the expected selected-isolation cost envelope. -/
theorem stratifiedScale_stop_weight (F : StratifiedDetectorFamily)
    {n : ℕ} (hn : 0 < n) (N : ℕ) (x : M2Word n) (i : Fin N) :
    (stratifiedScalePreparation F hn 64 8 4 N).prob x i.castSucc *
        ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 4 : ℝ) ≤
      24 * rootEnvelope (resetCount x) * ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 8 : ℝ) := by
  apply stopping_weight_envelope (resetCount x) (2 ^ i.val) (Nat.two_pow_pos i.val)
    _ ((stratifiedScalePreparation F hn 64 8 4 N).prob_nonneg x i.castSucc)
    ((stratifiedScalePreparation F hn 64 8 4 N).prob_le_one x i.castSucc)
  intro hμ
  exact (firstNoPreparation_stop_le N _ x i).trans
    (stratifiedDetectorStage_no_envelope F hn (Nat.two_pow_pos i.val) 64 8
      (by norm_num : 0 < 4) x hμ)

/-- Summing the selected-call charge is uniform in the public finite schedule length.
Wrong early estimates and every erroneous finder output remain included. -/
theorem stratifiedScale_stop_weight_sum (F : StratifiedDetectorFamily)
    {n : ℕ} (hn : 0 < n) (N : ℕ) (x : M2Word n) :
    (∑ i : Fin N, (stratifiedScalePreparation F hn 64 8 4 N).prob x i.castSucc *
        ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 4 : ℝ)) ≤
      24 * rootEnvelope (resetCount x) / (1 - stageEnvelopeRatio) := by
  have hr := rootEnvelope_pos (resetCount x)
  calc
    _ ≤ ∑ i : Fin N, 24 * rootEnvelope (resetCount x) *
        ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 8 : ℝ) :=
      Finset.sum_le_sum (fun i _ => stratifiedScale_stop_weight F hn N x i)
    _ = (24 * rootEnvelope (resetCount x)) *
        ∑ i : Fin N, ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 8 : ℝ) := by rw [Finset.mul_sum]
    _ ≤ (24 * rootEnvelope (resetCount x)) * (1 / (1 - stageEnvelopeRatio)) :=
      mul_le_mul_of_nonneg_left (scale_eighth_sum_le N) (by positivity)
    _ = _ := by ring

end MonoidProduct.M2
