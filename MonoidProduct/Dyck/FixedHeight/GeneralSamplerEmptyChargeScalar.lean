import MonoidProduct.Dyck.FixedHeight.GeneralSamplerEmptyChargeProbability
import MonoidProduct.Dyck.FixedHeight.EligibleOneEmptyCharge
import MonoidProduct.Dyck.FixedHeight.EligibleOneSamplerChargeProfiles

set_option linter.style.header false

/-! # Funding the original EMPTY verifier on positive-source inputs -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase

/-- The inverse-square precision pays the original positive EMPTY verifier
with an inverse original-scale saving left over. The load may be that of a
separate original witness; it is not replaced by a dense-branch verifier. -/
theorem original_empty_charge_scalar {prob H b k load δ ν : ℝ} {s d : ℕ}
    (hp : 0 ≤ prob) (hH : 0 ≤ H) (hb : 1 ≤ b) (hk : 0 ≤ k) (hs : 0 < s)
    (hδ : 0 ≤ δ) (hν : ν ≤ 8)
    (hprob : prob ≤ 4 / (b ^ 2 * ((s : ℝ) + 1) ^ 8))
    (hload : load ≤ H * (1 + Real.log b) ^ d * Real.sqrt (b * k) * (s : ℝ) ^ (-δ)) :
    prob * (2 * load) ≤
      (8 * H / b) * (1 + Real.log b) ^ d * Real.sqrt k * countEnvelope ν s := by
  have hb0 : 0 < b := by linarith
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hlog := Real.log_nonneg hb
  have hK : 0 ≤ H * (1 + Real.log b) ^ d := by positivity
  have hdecay : (s : ℝ) ^ (-δ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
  have hl : load ≤ H * (1 + Real.log b) ^ d * Real.sqrt (b * k) :=
    hload.trans (by
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left hdecay
        (show 0 ≤ H * (1 + Real.log b) ^ d * Real.sqrt (b * k) by positivity)))
  have hp' : prob ≤ (4 / b ^ 2) * countEnvelope ν s := by
    apply hprob.trans
    have hh := mul_le_mul_of_nonneg_left (inverse_count_pow_le (s := s) (a := 8) hν)
      (show 0 ≤ 4 / b ^ 2 by positivity)
    convert hh using 1 <;> field_simp <;> ring
  have hsb : Real.sqrt b ≤ b := by
    have hh := Real.sq_sqrt hb0.le
    have hn := Real.sqrt_nonneg b
    nlinarith
  have hscale : Real.sqrt (b * k) ≤ b * Real.sqrt k := by
    rw [Real.sqrt_mul hb0.le]
    exact mul_le_mul_of_nonneg_right hsb (Real.sqrt_nonneg k)
  have henv := (countEnvelope_pos ν s).le
  calc
    prob * (2 * load) ≤ prob * (2 * (H * (1 + Real.log b) ^ d * Real.sqrt (b * k))) :=
      mul_le_mul_of_nonneg_left (by linarith) hp
    _ ≤ ((4 / b ^ 2) * countEnvelope ν s) *
        (2 * (H * (1 + Real.log b) ^ d * Real.sqrt (b * k))) :=
      mul_le_mul_of_nonneg_right hp' (by positivity)
    _ ≤ ((4 / b ^ 2) * countEnvelope ν s) *
        (2 * (H * (1 + Real.log b) ^ d * (b * Real.sqrt k))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscale hK) (by norm_num)
    _ = _ := by field_simp; ring

/-- The original positive EMPTY load embeds in the full per-volume raw
profile. The factor `1/b` is deliberately retained for dense-branch weighting. -/
theorem original_empty_charge_profile {prob H load : ℝ} {b k W s t d : ℕ}
    (hp : 0 ≤ prob) (hH : 0 ≤ H) (hb : 0 < b) (hs : 0 < s) (ht : 1 ≤ t)
    (hprob : prob ≤ 4 / ((b : ℝ) ^ 2 * ((s : ℝ) + 1) ^ 8))
    (hload : load ≤ H * (1 + Real.log (b : ℝ)) ^ d *
      Real.sqrt ((b : ℝ) * k) * (s : ℝ) ^ (-heightDelta t)) :
    prob * (2 * load) ≤ (8 * H / (b : ℝ)) *
      (b : ℝ) ^ (heightTheta t / 2 + 1 / 4) *
      ((k : ℝ) * (k + W)) ^ (1 / 4 : ℝ) *
      (1 + Real.log (b : ℝ)) ^ (d + 1) *
      (1 + Real.log ((s : ℝ) + 1)) ^ (d + 2) * countEnvelope (samplerNu t) s := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hlb := Real.log_nonneg hb1
  have hls := Real.log_nonneg (show (1 : ℝ) ≤ (s : ℝ) + 1 by
    have := Nat.cast_nonneg (α := ℝ) s; linarith)
  have hν : samplerNu t ≤ 8 := by
    have := samplerNu_le_alpha ht
    have := samplerAlpha_le_one t
    linarith
  have hc := original_empty_charge_scalar hp hH hb1 (by positivity) hs
    (heightDelta_pos t).le hν hprob hload
  have hscale : Real.sqrt (k : ℝ) ≤ GeneralSamplerStage.samplerPhysicalScale (heightTheta t) b k W := by
    have hh := EligibleOneIsolation.sqrt_carrier_le_volumeScale (show 1 ≤ b by omega) k W
    have hpow : 1 ≤ (b : ℝ) ^ (heightTheta t / 2) :=
      Real.one_le_rpow hb1 (by linarith [heightTheta_nonneg ht])
    exact hh.trans (le_mul_of_one_le_left
      (CarrierDetectorStage.volumeScale_nonneg b k W) hpow)
  have hlogpow : (1 + Real.log (b : ℝ)) ^ d ≤ (1 + Real.log (b : ℝ)) ^ (d + 1) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hcountpow : 1 ≤ (1 + Real.log ((s : ℝ) + 1)) ^ (d + 2) :=
    one_le_pow₀ (by linarith)
  have hnon := (countEnvelope_pos (samplerNu t) s).le
  have hcoef : 0 ≤ 8 * H / (b : ℝ) := by positivity
  have hbase : (1 + Real.log (b : ℝ)) ^ d * Real.sqrt (k : ℝ) ≤
      GeneralSamplerStage.samplerPhysicalScale (heightTheta t) b k W *
        (1 + Real.log (b : ℝ)) ^ (d + 1) *
        (1 + Real.log ((s : ℝ) + 1)) ^ (d + 2) := by
    calc
      _ ≤ (1 + Real.log (b : ℝ)) ^ (d + 1) *
          GeneralSamplerStage.samplerPhysicalScale (heightTheta t) b k W :=
        mul_le_mul hlogpow hscale (by positivity) (by positivity)
      _ ≤ _ := by
        have hh := le_mul_of_one_le_right
          (mul_nonneg (GeneralSamplerStage.samplerPhysicalScale_nonneg (heightTheta t) b k W)
            (show 0 ≤ (1 + Real.log (b : ℝ)) ^ (d + 1) by positivity)) hcountpow
        convert hh using 1 <;> ring
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase hcoef) hnon
  apply hc.trans
  rw [GeneralSamplerStage.samplerPhysicalScale_eq _ _ _ _ hb] at hm
  convert hm using 1 <;> ring

end MonoidProduct.FixedHeight
