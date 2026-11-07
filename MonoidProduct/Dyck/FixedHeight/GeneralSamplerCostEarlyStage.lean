import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostCount
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostCap
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostEarly

set_option linter.style.header false

/-! # Actual stage cost in the early-scale count-log normal form -/
namespace MonoidProduct.FixedHeight.GeneralSamplerStage
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
variable {q G D : ℕ}

/-- An actual early stage obeys the precise `B^(ν_t-α_t)` summation contract.
It has count-log degree `d+1`, one common old coefficient, and no omitted
bad-mask or erroneous-detector contribution. The first-level geometric sum
adds the additional logarithm only when these actual stage costs are summed. -/
theorem preparation_cost_early_normalized (F : DetectorFamily q (4 * G) (D + 2))
    {n : ℕ} (p : Parameters G D n) (L t d : ℕ) (hcap : p.B ≤ L * p.k)
    (H : ℝ) (hH : 0 ≤ H) (ha : 0 < p.a) (hδ : F.exponent = heightDelta t)
    (hneg : F.negative p.scale ≤ H * (1 + Real.log (p.scale : ℝ)) ^ d *
      (p.scale : ℝ) ^ heightTheta t)
    (hpos : F.positive p.scale ≤ H * (1 + Real.log (p.scale : ℝ)) ^ d)
    (x : M2Word n) (hμ : 2 ≤ (liftCount q p.J p.S x : ℝ) / p.B) :
    (preparation F p).cost x ≤
      stageCostCoefficient p.C L p.e p.a F.exponent H *
        samplerPhysicalScale (heightTheta t) p.b p.k p.W * 16 *
        (1 + Real.log (p.b : ℝ)) ^ d *
        (1 + Real.log (liftCount q p.J p.S x : ℝ)) ^ (d + 1) *
        (liftCount q p.J p.S x : ℝ) ^ (-samplerNu t) *
        (p.B : ℝ) ^ (samplerNu t - samplerAlpha t) := by
  let s : ℝ := liftCount q p.J p.S x
  let B : ℝ := p.B
  let A := stageCostCoefficient p.C L p.e p.a F.exponent H *
    samplerPhysicalScale (heightTheta t) p.b p.k p.W
  have hA : 0 ≤ A := mul_nonneg (stageCostCoefficient_nonneg _ _ _ _ _ _ hH)
    (samplerPhysicalScale_nonneg _ _ _ _)
  have hB : 1 ≤ B := by
    dsimp [B]
    exact_mod_cast p.thinning_pos
  have hB0 : 0 < B := by linarith
  have hBs : B ≤ s := by
    have hh := (le_div_iff₀ hB0).1 hμ
    dsimp [s, B] at hh ⊢
    nlinarith
  have hb : (1 : ℝ) ≤ p.b := by exact_mod_cast p.density.scale_pos
  have hα : heightTheta t / 2 - 1 / 4 = -samplerAlpha t := by
    linarith [samplerAlpha_eq_theta_margin t]
  have hν : -F.exponent / 2 = -samplerNu t := by
    rw [hδ, samplerNu_eq_half_delta]
    ring
  have hc := capBound_asymmetric_scale F p L hcap H (heightTheta t) hH d hneg hpos
  rw [hα] at hc
  have he : capBound F p ≤ A * B ^ (-samplerAlpha t) *
      (1 + Real.log ((p.b : ℝ) * B)) ^ d := by
    simpa only [A, B, stageCostCoefficient, samplerPhysicalScale, Parameters.scale,
      Nat.cast_mul] using hc
  have hcost := preparation_cost_count_log F p ha x hμ
  rw [hν] at hcost
  have hlogμ : 0 ≤ 1 + Real.log (s / B) := by
    have hh : 1 ≤ s / B := by linarith
    have := Real.log_nonneg hh
    linarith
  have hbound : (preparation F p).cost x ≤
      (A * B ^ (-samplerAlpha t) * (1 + Real.log ((p.b : ℝ) * B)) ^ d) *
        16 * (1 + Real.log (s / B)) * (s / B) ^ (-samplerNu t) := by
    apply hcost.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hlogμ
    exact mul_le_mul_of_nonneg_right he (by norm_num)
  have hs := early_scale_log_factor_le hb hB hBs (samplerAlpha t) (samplerNu t) d
  have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ A * 16 by positivity)
  apply hbound.trans
  convert hm using 1 <;> dsimp [A, B, s] <;> ring

end MonoidProduct.FixedHeight.GeneralSamplerStage
