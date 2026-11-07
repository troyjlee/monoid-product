import MonoidProduct.Dyck.FixedHeight.EligibleTwoScaleCostScalar

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # One all-input power envelope for every actual E₂ physical stage -/
namespace MonoidProduct.FixedHeight.EligibleTwoPhysicalStage
open MonoidProduct.M2 CarrierBase CarrierThinning EligibleOneIsolation
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- The actual stage has a common all-input count envelope at every public scale. -/
theorem preparation_cost_uniform (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (D : ℕ) (ha : 0 < p.a) (hcap : p.B ≤ D * p.k) (x : M2Word n) :
    (preparation F p).cost x ≤
      (3 * (8 + 4 / (1 - twoStageEnvelopeRatio) ^ 2) * capCoefficient F p.C D p.e p.a) *
        (((p.k : ℝ) * (p.k + p.W)) ^ (1 / 4 : ℝ) * levelTwoLog p.B) * countEnvelope (1 / 32) (liftCount 2 p.J (denseMask p.J) x) *
          (p.B : ℝ) ^ (-3 / 32 : ℝ) := by
  have hb0 : (0 : ℝ) < p.B := by exact_mod_cast p.thinning_pos
  have hb1 : (1 : ℝ) ≤ p.B := by exact_mod_cast p.thinning_pos
  have hA := capCoefficient_nonneg F p.C D p.e p.a
  have hn0 := show 0 ≤ (((p.k : ℝ) * (p.k + p.W)) ^ (1 / 4 : ℝ) * levelTwoLog p.B) by have := (levelTwoLog_pos p.B).le; positivity
  have hd : 1 ≤ 8 + 4 / (1 - twoStageEnvelopeRatio) ^ 2 := by
    have hh : 0 ≤ (4 : ℝ) / (1 - twoStageEnvelopeRatio) ^ 2 := by positivity
    linarith
  have hpow := Real.rpow_nonneg hb0.le (-3 / 32 : ℝ)
  by_cases hμ : 2 ≤ (liftCount 2 p.J (denseMask p.J) x : ℝ) / p.B
  · have hm0 : (0 : ℝ) < liftCount 2 p.J (denseMask p.J) x := by
      have hh := (le_div_iff₀ hb0).mp hμ
      nlinarith
    have hm1 : (1 : ℝ) ≤ liftCount 2 p.J (denseMask p.J) x := by
      exact_mod_cast (show 0 < liftCount 2 p.J (denseMask p.J) x by exact_mod_cast hm0)
    have he := reciprocal_thirtySecond_compare hm0
      (show (0 : ℝ) < (liftCount 2 p.J (denseMask p.J) x : ℝ) + 1 by positivity)
      (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : (liftCount 2 p.J (denseMask p.J) x : ℝ) + 1 ≤
        2 * liftCount 2 p.J (denseMask p.J) x)
    have hcap' : capBound F p ≤ capCoefficient F p.C D p.e p.a *
        (((p.k : ℝ) * (p.k + p.W)) ^ (1 / 4 : ℝ) * levelTwoLog p.B) *
          (p.B : ℝ) ^ (-1 / 8 : ℝ) := by
      convert capBound_volumeScale F p D hcap using 1 <;> ring
    have h := (preparation_cost_envelope F p ha x hμ).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcap'
          (show 0 ≤ 8 + 4 / (1 - twoStageEnvelopeRatio) ^ 2 by positivity))
        (show 0 ≤ ((liftCount 2 p.J (denseMask p.J) x : ℝ) / p.B) ^
          (-1 / 32 : ℝ) by positivity))
    have hf := twoStage_density_power_factor hm0 hb0
    have hre : (liftCount 2 p.J (denseMask p.J) x : ℝ) ^ (-1 / 32 : ℝ) ≤
        2 * countEnvelope (1 / 32) (liftCount 2 p.J (denseMask p.J) x) := by simpa only [countEnvelope, neg_div] using he
    have hr := countEnvelope_pos (1 / 32) (liftCount 2 p.J (denseMask p.J) x)
    calc
      _ ≤ _ := h
      _ = capCoefficient F p.C D p.e p.a * (((p.k : ℝ) * (p.k + p.W)) ^ (1 / 4 : ℝ) * levelTwoLog p.B) *
          (8 + 4 / (1 - twoStageEnvelopeRatio) ^ 2) *
          ((liftCount 2 p.J (denseMask p.J) x : ℝ) ^ (-1 / 32 : ℝ) *
            (p.B : ℝ) ^ (-3 / 32 : ℝ)) := by rw [← hf]; ring
      _ ≤ _ := by
        have h3 : (liftCount 2 p.J (denseMask p.J) x : ℝ) ^ (-1 / 32 : ℝ) ≤
            3 * countEnvelope (1 / 32) (liftCount 2 p.J (denseMask p.J) x) := by linarith
        have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hpow)
          (show 0 ≤ capCoefficient F p.C D p.e p.a * (((p.k : ℝ) * (p.k + p.W)) ^ (1 / 4 : ℝ) * levelTwoLog p.B) *
            (8 + 4 / (1 - twoStageEnvelopeRatio) ^ 2) by positivity)
        convert hh using 1 <;> ring
  · have hm : (liftCount 2 p.J (denseMask p.J) x : ℝ) + 1 ≤ 3 * p.B := by
      have hh := (div_lt_iff₀ hb0).mp (lt_of_not_ge hμ)
      linarith
    have he := reciprocal_thirtySecond_compare hb0
      (show (0 : ℝ) < (liftCount 2 p.J (denseMask p.J) x : ℝ) + 1 by positivity)
      (by norm_num : (1 : ℝ) ≤ 3) hm
    have hre : (p.B : ℝ) ^ (-1 / 32 : ℝ) ≤
        3 * countEnvelope (1 / 32) (liftCount 2 p.J (denseMask p.J) x) := by simpa only [countEnvelope, neg_div] using he
    have hbq : (p.B : ℝ) ^ (-1 / 8 : ℝ) =
        (p.B : ℝ) ^ (-1 / 32 : ℝ) * (p.B : ℝ) ^ (-3 / 32 : ℝ) := by
      rw [← Real.rpow_add hb0]
      norm_num
    have hcap' : capBound F p ≤ capCoefficient F p.C D p.e p.a *
        (((p.k : ℝ) * (p.k + p.W)) ^ (1 / 4 : ℝ) * levelTwoLog p.B) *
          (p.B : ℝ) ^ (-1 / 8 : ℝ) := by
      convert capBound_volumeScale F p D hcap using 1 <;> ring
    have h := (preparation_cost_cap F p x).trans hcap' 
    rw [hbq] at h
    have hr := countEnvelope_pos (1 / 32) (liftCount 2 p.J (denseMask p.J) x)
    calc
      _ ≤ _ := h
      _ ≤ _ := by
        have h3 : (p.B : ℝ) ^ (-1 / 32 : ℝ) ≤
            3 * (8 + 4 / (1 - twoStageEnvelopeRatio) ^ 2) *
              countEnvelope (1 / 32) (liftCount 2 p.J (denseMask p.J) x) := by nlinarith
        have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hpow)
          (mul_nonneg hA hn0)
        convert hh using 1 <;> ring

end MonoidProduct.FixedHeight.EligibleTwoPhysicalStage
