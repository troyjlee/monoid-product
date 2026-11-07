import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostConfigured

set_option linter.style.header false

/-! # Dense physical stages retaining the original sparse-scale precision -/
namespace MonoidProduct.FixedHeight.GeneralSamplerStage
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
variable {q G D : ℕ}

/-- The actual dense bounded estimator uses physical scale one but retains
precision from the original outer scale. Its cost has one outer logarithm,
no outer volume power, and the same explicit configured coefficient. Keeping
this precision is necessary for the original-scale false-EMPTY error budget. -/
theorem boundedScalePreparation_cost_dense
    (F : DetectorFamily q (4 * G) (D + 2)) {n : ℕ} (p : Parameters G D n)
    (outer_b t d : ℕ) (hb : 0 < outer_b) (ht : 1 ≤ t)
    (H : ℝ) (hH : 0 ≤ H) (hk : 0 < p.k)
    (hphysical : p.b = 1) (hC : p.C = 64)
    (he : p.e = samplerAccuracy outer_b) (ha : p.a = 8)
    (hδ : F.exponent = heightDelta t)
    (hnegative : ∀ b, 0 < b → F.negative b =
      H * (b : ℝ) ^ heightTheta t * (1 + Real.log (b : ℝ)) ^ d)
    (hpositive : ∀ b, 0 < b → F.positive b = H * (1 + Real.log (b : ℝ)) ^ d)
    (x : M2Word n) :
    (boundedScalePreparation F p 1024).cost x ≤
      configuredSamplerCostCoefficient t d * H *
        ((p.k : ℝ) * (p.k + p.W)) ^ (1 / 4 : ℝ) *
        (1 + Real.log (outer_b : ℝ)) *
        (1 + Real.log ((liftCount q p.J p.S x : ℝ) + 1)) ^ (d + 2) *
        ((liftCount q p.J p.S x : ℝ) + 1) ^ (-samplerNu t) := by
  have hneg : ∀ i < p.scaleDepth 1024, F.negative (p.atScale i).scale ≤
      H * (1 + Real.log ((p.atScale i).scale : ℝ)) ^ d *
        ((p.atScale i).scale : ℝ) ^ heightTheta t := by
    intro i _
    rw [hnegative _ (p.atScale i).scale_pos]
    exact le_of_eq (by ring)
  have hpos : ∀ i < p.scaleDepth 1024, F.positive (p.atScale i).scale ≤
      H * (1 + Real.log ((p.atScale i).scale : ℝ)) ^ d := by
    intro i _
    rw [hpositive _ (p.atScale i).scale_pos]
  have hh := boundedScalePreparation_cost_count F p 1024 t d (by decide) hk ht
    H hH (by omega) hδ hneg hpos x
  have hround : ((p.e + p.a : ℕ) : ℝ) ≤ 20 * (1 + Real.log (outer_b : ℝ)) := by
    rw [he, ha]
    exact samplerAccuracy_add_eight_le outer_b hb
  have hfactor : stageCostCoefficient p.C (2 * 1024) p.e p.a F.exponent H ≤
      (32768 * 20 * stageRoundingCoefficient 64 2048 * (64 / (heightDelta t) ^ 2)) *
        H * (1 + Real.log (outer_b : ℝ)) := by
    unfold stageCostCoefficient
    rw [hC, hδ]
    norm_num only [show 2 * 1024 = 2048 by decide]
    have hm := mul_le_mul_of_nonneg_left hround
      (show 0 ≤ 32768 * H * stageRoundingCoefficient 64 2048 *
        (64 / (heightDelta t) ^ 2) by
        have := stageRoundingCoefficient_one_le 64 2048
        positivity)
    convert hm using 1 <;> ring
  have hsLog := Real.log_nonneg
    (show (1 : ℝ) ≤ (liftCount q p.J p.S x : ℝ) + 1 by
      have := Nat.cast_nonneg (α := ℝ) (liftCount q p.J p.S x)
      linarith)
  have hcoef := samplerScaleSumCoefficient_nonneg t d
  rw [samplerPhysicalScale_eq _ _ _ _ p.density.scale_pos, hphysical] at hh
  simp only [Nat.cast_one, Real.one_rpow, one_mul, Real.log_one, add_zero, one_pow,
    mul_one] at hh
  have hrest : 0 ≤ ((p.k : ℝ) * (p.k + p.W)) ^ (1 / 4 : ℝ) *
      (1 + Real.log ((liftCount q p.J p.S x : ℝ) + 1)) ^ (d + 2) *
      ((liftCount q p.J p.S x : ℝ) + 1) ^ (-samplerNu t) *
      (2 * samplerScaleSumCoefficient t d) := by positivity
  have hm := mul_le_mul_of_nonneg_right hfactor hrest
  apply hh.trans
  dsimp [configuredSamplerCostCoefficient]
  convert hm using 1 <;> ring

end MonoidProduct.FixedHeight.GeneralSamplerStage
