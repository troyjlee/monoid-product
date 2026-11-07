import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostStage
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostScales
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerScale

set_option linter.style.header false

/-! # Explicit all-input cap of the actual arbitrary-height scale estimator -/
namespace MonoidProduct.FixedHeight.GeneralSamplerStage
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
open scoped BigOperators
variable {q G D : ℕ}

/-- Public stage coefficient, with linear old-coefficient dependence and
explicit amplification, rounding, and threshold-exponent losses. -/
noncomputable def stageCostCoefficient (C L e a : ℕ) (δ H : ℝ) : ℝ :=
  32768 * (e + a : ℕ) * H * stageRoundingCoefficient C L * (64 / δ ^ 2)

/-- The explicit stage coefficient is nonnegative for nonnegative old cost. -/
theorem stageCostCoefficient_nonneg (C L e a : ℕ) (δ H : ℝ) (hH : 0 ≤ H) :
    0 ≤ stageCostCoefficient C L e a δ H := by
  unfold stageCostCoefficient
  have := stageRoundingCoefficient_one_le C L
  positivity

/-- Physical input-size factor of the arbitrary-height asymmetric detector. -/
noncomputable def samplerPhysicalScale (θ : ℝ) (b k W : ℕ) : ℝ :=
  (b : ℝ) ^ (θ / 2) * CarrierDetectorStage.volumeScale b k W

/-- Physical size factors are nonnegative, even when the carrier is empty. -/
theorem samplerPhysicalScale_nonneg (θ : ℝ) (b k W : ℕ) :
    0 ≤ samplerPhysicalScale θ b k W := by
  unfold samplerPhysicalScale
  have := CarrierDetectorStage.volumeScale_nonneg b k W
  positivity

/-- At dyadic public scale, the actual stage cap has the scheduled geometric
decay and exactly the supplied logarithm degree. -/
theorem capBound_atScale_scheduled (F : DetectorFamily q (4 * G) (D + 2))
    {n : ℕ} (p : Parameters G D n) (L t d i : ℕ) (hcap : 2 ^ i ≤ L * p.k)
    (H : ℝ) (hH : 0 ≤ H)
    (hneg : F.negative (p.atScale i).scale ≤
      H * (1 + Real.log ((p.atScale i).scale : ℝ)) ^ d *
        ((p.atScale i).scale : ℝ) ^ heightTheta t)
    (hpos : F.positive (p.atScale i).scale ≤
      H * (1 + Real.log ((p.atScale i).scale : ℝ)) ^ d) :
    capBound F (p.atScale i) ≤ stageCostCoefficient p.C L p.e p.a F.exponent H *
      samplerPhysicalScale (heightTheta t) p.b p.k p.W *
      (1 + Real.log ((p.b : ℝ) * (2 : ℝ) ^ i)) ^ d *
      ((2 : ℝ) ^ (-samplerAlpha t)) ^ i := by
  have hh := capBound_asymmetric_scale F (p.atScale i) L hcap H (heightTheta t) hH d hneg hpos
  have he : heightTheta t / 2 - 1 / 4 = -samplerAlpha t := by
    linarith [samplerAlpha_eq_theta_margin t]
  rw [he] at hh
  have hp : (((2 ^ i : ℕ) : ℝ)) ^ (-samplerAlpha t) =
      ((2 : ℝ) ^ (-samplerAlpha t)) ^ i := by
    push_cast
    rw [Real.rpow_pow_comm (by norm_num)]
  change capBound F (p.atScale i) ≤
    stageCostCoefficient p.C L p.e p.a F.exponent H *
      samplerPhysicalScale (heightTheta t) p.b p.k p.W *
      (((2 ^ i : ℕ) : ℝ)) ^ (-samplerAlpha t) *
      (1 + Real.log ((p.b * 2 ^ i : ℕ) : ℝ)) ^ d at hh
  rw [hp] at hh
  push_cast at hh
  convert hh using 1 <;> ring

/-- The actual finite first-NO estimator has an explicit all-input cap,
linear in the old exact-dual coefficient. The factorial moment pays every
public scale, including all false-positive and off-promise branches. -/
theorem scalePreparation_cost_scheduled (F : DetectorFamily q (4 * G) (D + 2))
    {n : ℕ} (p : Parameters G D n) (L t d N : ℕ)
    (hcap : ∀ i < N, 2 ^ i ≤ L * p.k) (H : ℝ) (hH : 0 ≤ H)
    (hneg : ∀ i < N, F.negative (p.atScale i).scale ≤
      H * (1 + Real.log ((p.atScale i).scale : ℝ)) ^ d *
        ((p.atScale i).scale : ℝ) ^ heightTheta t)
    (hpos : ∀ i < N, F.positive (p.atScale i).scale ≤
      H * (1 + Real.log ((p.atScale i).scale : ℝ)) ^ d) (x : M2Word n) :
    (scalePreparation F p N).cost x ≤
      stageCostCoefficient p.C L p.e p.a F.exponent H *
        samplerPhysicalScale (heightTheta t) p.b p.k p.W *
        (1 + Real.log (p.b : ℝ)) ^ d *
        ((d.factorial : ℝ) * (4 / samplerAlpha t) ^ (d + 1)) := by
  apply (scalePreparation_cost_cap F p N x).trans
  calc
    _ ≤ ∑ i : Fin N, stageCostCoefficient p.C L p.e p.a F.exponent H *
        samplerPhysicalScale (heightTheta t) p.b p.k p.W *
        (1 + Real.log ((p.b : ℝ) * (2 : ℝ) ^ i.val)) ^ d *
        ((2 : ℝ) ^ (-samplerAlpha t)) ^ i.val := by
      apply Finset.sum_le_sum
      intro i _
      exact capBound_atScale_scheduled F p L t d i.val (hcap _ i.isLt) H hH
        (hneg _ i.isLt) (hpos _ i.isLt)
    _ = ∑ i ∈ Finset.range N, stageCostCoefficient p.C L p.e p.a F.exponent H *
        samplerPhysicalScale (heightTheta t) p.b p.k p.W *
        (1 + Real.log ((p.b : ℝ) * (2 : ℝ) ^ i)) ^ d *
        ((2 : ℝ) ^ (-samplerAlpha t)) ^ i := by
      exact Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        stageCostCoefficient p.C L p.e p.a F.exponent H *
          samplerPhysicalScale (heightTheta t) p.b p.k p.W *
          (1 + Real.log ((p.b : ℝ) * (2 : ℝ) ^ i)) ^ d *
          ((2 : ℝ) ^ (-samplerAlpha t)) ^ i) N
    _ ≤ _ := sampler_late_log_cost_factorial_sum_le
      (mul_nonneg (stageCostCoefficient_nonneg _ _ _ _ _ _ hH)
        (samplerPhysicalScale_nonneg _ _ _ _))
      (by exact_mod_cast p.density.scale_pos) t d N

end MonoidProduct.FixedHeight.GeneralSamplerStage
