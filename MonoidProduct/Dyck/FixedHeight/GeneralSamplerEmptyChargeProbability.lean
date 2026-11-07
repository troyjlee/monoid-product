import MonoidProduct.Dyck.FixedHeight.GeneralSamplerFinishHistory
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostConfigured

set_option linter.style.header false

/-! # Original-scale inverse-square precision of the actual EMPTY branch -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2

/-- Squared logarithmic precision saves two powers of the original scale. -/
theorem samplerAccuracy_error_le (b : ℕ) (hb : 0 < b) :
    (1 / 2 : ℝ) ^ samplerAccuracy b ≤ 1 / (64 * (b : ℝ) ^ 2) := by
  have hh := GeneralSamplerStage.log_accuracy_error hb 0
  simp only [Nat.add_zero, pow_zero, mul_one] at hh
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (1 / 2 : ℝ) ^ Nat.log 2 b) hh 2
  unfold samplerAccuracy
  rw [max_eq_right (show 1 ≤ b by omega), pow_add]
  have hp : (1 / 2 : ℝ) ^ (2 * Nat.log 2 b) = ((1 / 2 : ℝ) ^ Nat.log 2 b) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm]
  rw [hp]
  have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ (1 / 2 : ℝ) ^ 8 by positivity)
  convert hm using 1 <;> field_simp <;> ring

namespace GeneralSamplerStage
open CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
variable {q G D : ℕ}

/-- The actual bounded estimator's false EMPTY mass saves `b⁻²(s+1)⁻⁸`.
Here `b` is the precision's original outer scale, not necessarily its physical
scale. A larger detector source count may fund an original smaller count. -/
theorem boundedScalePreparation_false_empty
    (A : DetectorFamily q (4 * G) (D + 2)) {n : ℕ} (p : Parameters G D n)
    (cap b s : ℕ) (hb : 0 < b) (hs : 0 < s)
    (he : p.e = samplerAccuracy b) (ha : p.a = 8) (x : M2Word n)
    (hsource : s ≤ liftCount q p.J p.S x) :
    (boundedScalePreparation A p cap).prob x 0 ≤
      4 / ((b : ℝ) ^ 2 * ((s : ℝ) + 1) ^ 8) := by
  rw [boundedScalePreparation_first_prob]
  have hh := first_stage_no A p x (hs.trans_le hsource)
  rw [he, ha] at hh
  unfold eligibleTargetError at hh
  have hcount : ((s : ℝ) + 1) ^ 8 ≤
      ((liftCount q p.J p.S x : ℝ) + 1) ^ 8 := by
    gcongr
  have hee := samplerAccuracy_error_le b hb
  have hquot := div_le_div₀ (by positivity : (0 : ℝ) ≤ 1 / (64 * (b : ℝ) ^ 2))
    hee (by positivity : (0 : ℝ) < ((s : ℝ) + 1) ^ 8) hcount
  have hm := mul_le_mul_of_nonneg_left hquot (show 0 ≤ (2 : ℝ) ^ 8 by positivity)
  apply hh.trans
  convert hm using 1 <;> field_simp <;> ring

end GeneralSamplerStage

namespace GeneralFinish
open CarrierBase CarrierThinning GeneralSamplerStage GeneralIsolation
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
variable {q G D n : ℕ}

/-- The complete actual sampler retains the original outer-scale false EMPTY
suppression exactly, including a dense physical branch using outer precision. -/
theorem sampler_false_empty_probability
    (A : DetectorFamily q (4 * G) (D + 2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4 * G) (D + 2))
    (p : Parameters G D n) (hJ : p.J.lo ≤ p.J.hi) (cap b s : ℕ)
    (hb : 0 < b) (hs : 0 < s) (he : p.e = samplerAccuracy b) (ha : p.a = 8)
    (x : M2Word n) (hsource : s ≤ liftCount q p.J p.S x) :
    (sampler A B F p hJ cap).prob x .empty ≤
      4 / ((b : ℝ) ^ 2 * ((s : ℝ) + 1) ^ 8) := by
  rw [sampler_empty_probability]
  exact boundedScalePreparation_false_empty A p cap b s hb hs he ha x hsource

end GeneralFinish
end MonoidProduct.FixedHeight
