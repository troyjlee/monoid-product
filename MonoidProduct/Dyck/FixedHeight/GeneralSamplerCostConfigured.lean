import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostBounded

set_option linter.style.header false

/-! # Configured physical sampler cost with one extra scale logarithm -/
namespace MonoidProduct.FixedHeight

/-- Public precision used at every thinning scale: `8+2 floor(log₂ b)`.
The maximum with one makes the definition total at a zero scale. -/
def samplerAccuracy (b : ℕ) : ℕ := 8 + 2 * Nat.log 2 (max 1 b)

/-- Public precision and tail exponent eight cost at most twenty times
`1+log b`, uniformly at all positive physical scales. -/
theorem samplerAccuracy_add_eight_le (b : ℕ) (hb : 0 < b) :
    ((samplerAccuracy b + 8 : ℕ) : ℝ) ≤ 20 * (1 + Real.log (b : ℝ)) := by
  have hlog := useful_density_log_index (Nat.log 2 b)
    (show ((2 ^ Nat.log 2 b : ℕ) : ℝ) ≤ b by exact_mod_cast Nat.pow_log_le_self 2 hb.ne')
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ b by exact_mod_cast hb)
  unfold samplerAccuracy
  rw [max_eq_right (show 1 ≤ b by omega)]
  push_cast
  nlinarith

namespace GeneralSamplerStage
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
variable {q G D : ℕ}

/-- An explicit coefficient for precision `samplerAccuracy b`, tail eight,
volume allowance64 and public cutoff1024. It is independent of physical input
length, public scale, unknown count, and the old dual coefficient H. -/
noncomputable def configuredSamplerCostCoefficient (t d : ℕ) : ℝ :=
  32768 * 20 * stageRoundingCoefficient 64 2048 *
    (64 / (heightDelta t) ^ 2) * (2 * samplerScaleSumCoefficient t d)

/-- The configured public coefficient is nonnegative. -/
theorem configuredSamplerCostCoefficient_nonneg (t d : ℕ) :
    0 ≤ configuredSamplerCostCoefficient t d := by
  unfold configuredSamplerCostCoefficient
  have := stageRoundingCoefficient_one_le 64 2048
  have := samplerScaleSumCoefficient_nonneg t d
  positivity

/-- The physical fourth-root scale has precisely the scheduled volume power. -/
theorem samplerPhysicalScale_eq (θ : ℝ) (b k W : ℕ) (hb : 0 < b) :
    samplerPhysicalScale θ b k W =
      (b : ℝ) ^ (θ / 2 + 1 / 4) * ((k : ℝ) * (k + W)) ^ (1 / 4 : ℝ) := by
  unfold samplerPhysicalScale CarrierDetectorStage.volumeScale
  rw [← mul_assoc, ← Real.rpow_add (by exact_mod_cast hb : (0 : ℝ) < b)]

/-- The actual complete configured first-NO estimator obeys the source's
per-volume cost envelope, uniformly including zero-event inputs. The supplied
exact dual has the advertised two prefactors; no stage-cost, stopping-law,
or sampler-complexity premise appears in this theorem. -/
theorem boundedScalePreparation_cost_configured
    (F : DetectorFamily q (4 * G) (D + 2)) {n : ℕ} (p : Parameters G D n)
    (t d : ℕ) (ht : 1 ≤ t) (H : ℝ) (hH : 0 ≤ H) (hk : 0 < p.k)
    (hC : p.C = 64) (he : p.e = samplerAccuracy p.b) (ha : p.a = 8)
    (hδ : F.exponent = heightDelta t)
    (hnegative : ∀ b, 0 < b → F.negative b =
      H * (b : ℝ) ^ heightTheta t * (1 + Real.log (b : ℝ)) ^ d)
    (hpositive : ∀ b, 0 < b → F.positive b = H * (1 + Real.log (b : ℝ)) ^ d)
    (x : M2Word n) :
    (boundedScalePreparation F p 1024).cost x ≤
      configuredSamplerCostCoefficient t d * H *
        (p.b : ℝ) ^ (heightTheta t / 2 + 1 / 4) *
        ((p.k : ℝ) * (p.k + p.W)) ^ (1 / 4 : ℝ) *
        (1 + Real.log (p.b : ℝ)) ^ (d + 1) *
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
  have hb := p.density.scale_pos
  have hround : ((p.e + p.a : ℕ) : ℝ) ≤ 20 * (1 + Real.log (p.b : ℝ)) := by
    rw [he, ha]
    exact samplerAccuracy_add_eight_le p.b hb
  have hfactor : stageCostCoefficient p.C (2 * 1024) p.e p.a F.exponent H ≤
      (32768 * 20 * stageRoundingCoefficient 64 2048 * (64 / (heightDelta t) ^ 2)) *
        H * (1 + Real.log (p.b : ℝ)) := by
    unfold stageCostCoefficient
    rw [hC, hδ]
    norm_num only [show 2 * 1024 = 2048 by decide]
    have hm := mul_le_mul_of_nonneg_left hround
      (show 0 ≤ 32768 * H * stageRoundingCoefficient 64 2048 *
        (64 / (heightDelta t) ^ 2) by
        have := stageRoundingCoefficient_one_le 64 2048
        positivity)
    convert hm using 1 <;> ring
  have hbLog := Real.log_nonneg (show (1 : ℝ) ≤ p.b by exact_mod_cast hb)
  have hsLog := Real.log_nonneg
    (show (1 : ℝ) ≤ (liftCount q p.J p.S x : ℝ) + 1 by
      have := Nat.cast_nonneg (α := ℝ) (liftCount q p.J p.S x)
      linarith)
  have hsc := samplerPhysicalScale_nonneg (heightTheta t) p.b p.k p.W
  have hcoef := samplerScaleSumCoefficient_nonneg t d
  have hrest : 0 ≤ samplerPhysicalScale (heightTheta t) p.b p.k p.W *
      (1 + Real.log (p.b : ℝ)) ^ d *
      (1 + Real.log ((liftCount q p.J p.S x : ℝ) + 1)) ^ (d + 2) *
      ((liftCount q p.J p.S x : ℝ) + 1) ^ (-samplerNu t) *
      (2 * samplerScaleSumCoefficient t d) := by positivity
  have hm := mul_le_mul_of_nonneg_right hfactor hrest
  apply hh.trans
  rw [samplerPhysicalScale_eq _ _ _ _ hb] at hm ⊢
  dsimp [configuredSamplerCostCoefficient]
  rw [pow_succ]
  convert hm using 1 <;> ring

end GeneralSamplerStage
end MonoidProduct.FixedHeight
