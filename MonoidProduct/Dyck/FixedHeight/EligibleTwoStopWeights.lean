import MonoidProduct.Dyck.FixedHeight.EligibleTwoScaleRoot

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # All-error-path cost of the scale-selected isolation call -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2

/-- A stopped scale's reciprocal eighth-power charge has a common thirty-second-power envelope.
The only probability assumption is the proved early stopping tail. -/
theorem twoStopping_weight_envelope (m b : ℕ) (hb : 0 < b) (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hearly : 2 ≤ (m : ℝ) / b → p ≤ 8 / ((m : ℝ) / b)) :
    p * (b : ℝ) ^ (-1 / 8 : ℝ) ≤
      24 * countEnvelope (1 / 32) m * (b : ℝ) ^ (-3 / 32 : ℝ) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hr := countEnvelope_pos (1 / 32) m
  have hpow := Real.rpow_nonneg hb0.le (-3 / 32 : ℝ)
  by_cases hμ : 2 ≤ (m : ℝ) / b
  · have hm0 : (0 : ℝ) < m := by
      have hh := (le_div_iff₀ hb0).mp hμ
      nlinarith
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 0 < m by exact_mod_cast hm0)
    have hμ1 : 1 ≤ (m : ℝ) / b := by linarith
    have hi : 1 / ((m : ℝ) / b) ≤ ((m : ℝ) / b) ^ (-1 / 32 : ℝ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hμ1 (by norm_num)
    have hpe : p ≤ 8 * ((m : ℝ) / b) ^ (-1 / 32 : ℝ) := by
      calc
        p ≤ 8 / ((m : ℝ) / b) := by simpa only [countEnvelope, neg_div] using hearly hμ
        _ = 8 * (1 / ((m : ℝ) / b)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hi (by norm_num)
    have he := reciprocal_thirtySecond_compare hm0 (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
      (by norm_num : (1 : ℝ) ≤ 2) (by linarith : (m : ℝ) + 1 ≤ 2 * m)
    have henv : (m : ℝ) ^ (-1 / 32 : ℝ) ≤ 2 * countEnvelope (1 / 32) m := by simpa only [countEnvelope, neg_div] using he
    calc
      _ ≤ (8 * ((m : ℝ) / b) ^ (-1 / 32 : ℝ)) * (b : ℝ) ^ (-1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right hpe (by positivity)
      _ = 8 * ((m : ℝ) ^ (-1 / 32 : ℝ) * (b : ℝ) ^ (-3 / 32 : ℝ)) := by
        rw [← twoStage_density_power_factor hm0 hb0]
        ring
      _ ≤ _ := by
        have h3 : (m : ℝ) ^ (-1 / 32 : ℝ) ≤ 3 * countEnvelope (1 / 32) m := by linarith
        have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hpow)
          (by norm_num : (0 : ℝ) ≤ 8)
        convert hh using 1 <;> ring
  · have hm : (m : ℝ) + 1 ≤ 3 * b := by
      have hh := (div_lt_iff₀ hb0).mp (lt_of_not_ge hμ)
      linarith
    have he := reciprocal_thirtySecond_compare hb0 (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
      (by norm_num : (1 : ℝ) ≤ 3) hm
    have henv : (b : ℝ) ^ (-1 / 32 : ℝ) ≤ 3 * countEnvelope (1 / 32) m := by simpa only [countEnvelope, neg_div] using he
    have hbq : (b : ℝ) ^ (-1 / 8 : ℝ) =
        (b : ℝ) ^ (-1 / 32 : ℝ) * (b : ℝ) ^ (-3 / 32 : ℝ) := by
      rw [← Real.rpow_add hb0]
      norm_num
    calc
      _ ≤ (b : ℝ) ^ (-1 / 8 : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right hp1 (show 0 ≤ (b : ℝ) ^ (-1 / 8 : ℝ) by positivity)
      _ = _ := hbq
      _ ≤ 24 * countEnvelope (1 / 32) m * (b : ℝ) ^ (-3 / 32 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hpow

namespace EligibleTwoPhysicalStage
open CarrierBase CarrierThinning EligibleOneIsolation
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- Each actual stopping history pays the eighth-power fresh-hull cap, including
all premature stops, with a common thirty-second-power count saving. -/
theorem scale_stop_weight (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (ha : 0 < p.a) (N : ℕ) (x : M2Word n) (i : Fin N) :
    (scalePreparation F p N).prob x i.castSucc * ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 8 : ℝ) ≤
      24 * countEnvelope (1 / 32) (liftCount 2 p.J (denseMask p.J) x) *
        ((2 ^ i.val : ℕ) : ℝ) ^ (-3 / 32 : ℝ) := by
  apply twoStopping_weight_envelope (liftCount 2 p.J (denseMask p.J) x)
    (2 ^ i.val) (Nat.two_pow_pos i.val) _
    ((scalePreparation F p N).prob_nonneg x i.castSucc)
    ((scalePreparation F p N).prob_le_one x i.castSucc)
  exact fun hμ => scalePreparation_stop_le F p N x ha i hμ

/-- The exact adaptive stopping law pays a squared logarithm in every fresh hull
cap, with no logarithm of physical length or schedule depth in the total. -/
theorem scale_stop_log_weight_sum (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (ha : 0 < p.a) (N : ℕ) (x : M2Word n) :
    (∑ i : Fin N, (scalePreparation F p N).prob x i.castSucc *
      (levelTwoLog (2 ^ i.val) * ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 8 : ℝ))) ≤
        24 * countEnvelope (1 / 32) (liftCount 2 p.J (denseMask p.J) x) /
          (1 - twoStageEnvelopeRatio) ^ 5 := by
  have hr := countEnvelope_pos (1 / 32) (liftCount 2 p.J (denseMask p.J) x)
  calc
    _ ≤ ∑ i : Fin N, 24 * countEnvelope (1 / 32) (liftCount 2 p.J (denseMask p.J) x) *
        (levelTwoLog (2 ^ i.val) * ((2 ^ i.val : ℕ) : ℝ) ^ (-3 / 32 : ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_right (scale_stop_weight F p ha N x i)
        (levelTwoLog_pos (2 ^ i.val)).le
      convert h using 1 <;> ring
    _ = (24 * countEnvelope (1 / 32) (liftCount 2 p.J (denseMask p.J) x)) *
        ∑ i : Fin N, (levelTwoLog (2 ^ i.val) * ((2 ^ i.val : ℕ) : ℝ) ^ (-3 / 32 : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ (24 * countEnvelope (1 / 32) (liftCount 2 p.J (denseMask p.J) x)) *
        (1 / (1 - twoStageEnvelopeRatio) ^ 5) :=
      mul_le_mul_of_nonneg_left (twoScale_log_sum_le N) (by positivity)
    _ = _ := by ring

end EligibleTwoPhysicalStage
end MonoidProduct.FixedHeight
