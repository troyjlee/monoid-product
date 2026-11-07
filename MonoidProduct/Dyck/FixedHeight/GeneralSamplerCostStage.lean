import MonoidProduct.Dyck.FixedHeight.GeneralSamplerStageBounds
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostThreshold
import MonoidProduct.Dyck.FixedHeight.CarrierDetectorStageCost

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Physical stage caps with arbitrary asymmetric exponents

The only cost premises are upper bounds on the exact family's two prefactors.
The detector, mask distribution, query cost, rounding, and thinning scale are
those of the actual general sampler stage.
-/
namespace MonoidProduct.FixedHeight.GeneralSamplerStage
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
variable {q G D : ℕ}

/-- Original-carrier normalization for a thinned selected-size cap. -/
theorem Parameters.sizeCap_mul_le {n : ℕ} (p : Parameters G D n) (L : ℕ)
    (hcap : p.B ≤ L * p.k) : p.B * p.sizeCap ≤ (1 + 2 * L) * p.k := by
  have h := Nat.div_mul_le_self p.k p.B
  unfold Parameters.sizeCap
  nlinarith

/-- The volume-budget ceiling has the same inverse-thinning scale as size. -/
theorem Parameters.totalCap_mul_le {n : ℕ} (p : Parameters G D n) (L : ℕ)
    (hcap : p.B ≤ L * p.k) :
    p.B * (p.sizeCap + p.volumeBudget) ≤ (1 + p.C + 3 * L) * (p.k + p.W) := by
  have h := Nat.div_mul_le_self p.k p.B
  have hv := Nat.div_mul_le_self (p.C * (p.k + p.W)) p.B
  unfold Parameters.sizeCap Parameters.volumeBudget
  nlinarith

/-- Explicit rounding coefficient for any public last-scale multiple `L`. -/
def stageRoundingCoefficient (C L : ℕ) : ℝ :=
  (1 + 2 * (L : ℝ)) * (1 + C + 3 * L)

/-- Public rounding coefficients are at least one. -/
theorem stageRoundingCoefficient_one_le (C L : ℕ) : 1 ≤ stageRoundingCoefficient C L := by
  unfold stageRoundingCoefficient
  have := Nat.cast_nonneg (α := ℝ) C
  have := Nat.cast_nonneg (α := ℝ) L
  nlinarith

/-- Exact scale `bB` and explicit count/volume rounding yield a quarter-power
saving in `B` in the balanced detector's physical size term. -/
theorem Parameters.quarter_scale_le {n : ℕ} (p : Parameters G D n) (L : ℕ)
    (hcap : p.B ≤ L * p.k) :
    ((p.scale : ℝ) * p.sizeCap * (p.sizeCap + p.volumeBudget)) ^ (1 / 4 : ℝ) ≤
      stageRoundingCoefficient p.C L * CarrierDetectorStage.volumeScale p.b p.k p.W *
        (p.B : ℝ) ^ (-1 / 4 : ℝ) := by
  have hB : (0 : ℝ) < p.B := by exact_mod_cast p.thinning_pos
  let R := stageRoundingCoefficient p.C L
  have hR : 1 ≤ R := stageRoundingCoefficient_one_le p.C L
  have hk : (p.sizeCap : ℝ) ≤ (1 + 2 * (L : ℝ)) * p.k / p.B := by
    apply (le_div_iff₀ hB).2
    have h := p.sizeCap_mul_le L hcap
    exact_mod_cast (by nlinarith : p.sizeCap * p.B ≤ (1 + 2 * L) * p.k)
  have hv : (p.sizeCap : ℝ) + p.volumeBudget ≤
      (1 + (p.C : ℝ) + 3 * L) * (p.k + p.W) / p.B := by
    apply (le_div_iff₀ hB).2
    have h := p.totalCap_mul_le L hcap
    exact_mod_cast (by nlinarith : (p.sizeCap + p.volumeBudget) * p.B ≤
      (1 + p.C + 3 * L) * (p.k + p.W))
  have hprod : (p.scale : ℝ) * p.sizeCap * (p.sizeCap + p.volumeBudget) ≤
      R * ((p.b : ℝ) * p.k * (p.k + p.W)) / p.B := by
    calc
      _ ≤ (p.scale : ℝ) * ((1 + 2 * (L : ℝ)) * p.k / p.B) *
          ((1 + (p.C : ℝ) + 3 * L) * (p.k + p.W) / p.B) := by gcongr
      _ = _ := by dsimp [Parameters.scale, R, stageRoundingCoefficient]; push_cast; field_simp
  have hroot := Real.rpow_le_rpow (by positivity) hprod (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hRroot : R ^ (1 / 4 : ℝ) ≤ R := by
    calc
      _ ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
      _ = _ := Real.rpow_one _
  have heq : (R * ((p.b : ℝ) * p.k * (p.k + p.W)) / p.B) ^ (1 / 4 : ℝ) =
      R ^ (1 / 4 : ℝ) * CarrierDetectorStage.volumeScale p.b p.k p.W *
        (p.B : ℝ) ^ (-1 / 4 : ℝ) := by
    have hbase : ((p.b : ℝ) * p.k * (p.k + p.W)) ^ (1 / 4 : ℝ) =
        CarrierDetectorStage.volumeScale p.b p.k p.W := by
      unfold CarrierDetectorStage.volumeScale
      rw [mul_assoc, Real.mul_rpow (by positivity) (by positivity)]
    rw [Real.div_rpow (by positivity) hB.le,
      Real.mul_rpow (x := R) (by positivity) (by positivity), hbase,
      show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.rpow_neg hB.le]
    ring
  rw [heq] at hroot
  apply hroot.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right hRroot (CarrierDetectorStage.volumeScale_nonneg _ _ _)

/-- Asymmetric volume and positive prefactors retain one common old
coefficient and contribute half the volume exponent after balancing. -/
theorem asymmetric_detectorScale {H : ℝ} (hH : 0 ≤ H) (θ : ℝ) (b k W : ℕ) :
    liftDetectorScale (H * (b : ℝ) ^ θ) H b k W =
      H * (b : ℝ) ^ (θ / 2) * ((b : ℝ) * k * (k + W)) ^ (1 / 4 : ℝ) := by
  have he : liftDetectorScale (H * (b : ℝ) ^ θ) H b k W =
      Real.sqrt ((b : ℝ) ^ θ) * liftDetectorScale H H b k W := by
    unfold liftDetectorScale
    rw [show (H * Real.sqrt ((b : ℝ) * k)) *
        (H * (b : ℝ) ^ θ * Real.sqrt ((k : ℝ) + W)) =
        (b : ℝ) ^ θ * ((H * Real.sqrt ((b : ℝ) * k)) *
          (H * Real.sqrt ((k : ℝ) + W))) by ring,
      Real.sqrt_mul (Real.rpow_nonneg (by positivity) _)]
  rw [he]
  have hsym : liftDetectorScale H H b k W =
      H * ((b : ℝ) * k * (k + W)) ^ (1 / 4 : ℝ) := by
    exact CarrierDetectorStage.detectorScale_quarter hH b k W
  rw [hsym, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  have hexp : θ * (1 / 2 : ℝ) = θ / 2 := by ring
  rw [hexp]
  ring

/-- A concrete actual stage cap with arbitrary volume exponent and logarithm
factor. All old coefficient dependence is linear; thinning contributes exactly
`B^(θ/2-1/4)`. The cost premises concern only the supplied exact dual's loads. -/
theorem capBound_asymmetric_scale (F : DetectorFamily q (4*G) (D+2))
    {n : ℕ} (p : Parameters G D n) (L : ℕ) (hcap : p.B ≤ L * p.k)
    (H θ : ℝ) (hH : 0 ≤ H) (d : ℕ)
    (hneg : F.negative p.scale ≤ H * (1 + Real.log (p.scale : ℝ)) ^ d * (p.scale : ℝ) ^ θ)
    (hpos : F.positive p.scale ≤ H * (1 + Real.log (p.scale : ℝ)) ^ d) :
    capBound F p ≤
      (32768 * (p.e + p.a : ℕ) * H * stageRoundingCoefficient p.C L *
        (64 / F.exponent ^ 2)) *
      ((p.b : ℝ) ^ (θ / 2) * CarrierDetectorStage.volumeScale p.b p.k p.W) *
      (p.B : ℝ) ^ (θ / 2 - 1 / 4) * (1 + Real.log (p.scale : ℝ)) ^ d := by
  let T := H * (1 + Real.log (p.scale : ℝ)) ^ d
  have hscale : (1 : ℝ) ≤ p.scale := by exact_mod_cast p.scale_pos
  have hT : 0 ≤ T := by dsimp [T]; have := Real.log_nonneg hscale; positivity
  have hs : liftDetectorScale (F.negative p.scale) (F.positive p.scale)
      p.scale p.sizeCap p.volumeBudget ≤
      T * (p.scale : ℝ) ^ (θ / 2) *
        ((p.scale : ℝ) * p.sizeCap * (p.sizeCap + p.volumeBudget)) ^ (1 / 4 : ℝ) := by
    rw [← asymmetric_detectorScale hT]
    unfold liftDetectorScale
    gcongr
    have := F.negative_pos p.scale
    positivity
  have hs' := hs.trans (mul_le_mul_of_nonneg_left (p.quarter_scale_le L hcap)
    (show 0 ≤ T * (p.scale : ℝ) ^ (θ / 2) by positivity))
  have hgap := liftThreshold_inverse_square_le F.exponent_pos F.exponent_half_le
  have hbound : capBound F p ≤
      (32768 * (p.e + p.a : ℕ)) *
        (T * (p.scale : ℝ) ^ (θ / 2) *
          (stageRoundingCoefficient p.C L * CarrierDetectorStage.volumeScale p.b p.k p.W *
            (p.B : ℝ) ^ (-1 / 4 : ℝ))) * (64 / F.exponent ^ 2) := by
    unfold capBound scheduleBound liftScheduleConstant
    rw [div_eq_mul_one_div]
    apply mul_le_mul _ hgap (by positivity)
      (by
        have := stageRoundingCoefficient_one_le p.C L
        have := CarrierDetectorStage.volumeScale_nonneg p.b p.k p.W
        positivity)
    exact mul_le_mul_of_nonneg_left hs' (by positivity)
  apply hbound.trans_eq
  have hB : (0 : ℝ) < p.B := by exact_mod_cast p.thinning_pos
  have hb : (0 : ℝ) ≤ p.b := by positivity
  have hscalePow : (p.scale : ℝ) ^ (θ / 2) =
      (p.b : ℝ) ^ (θ / 2) * (p.B : ℝ) ^ (θ / 2) := by
    simp only [Parameters.scale, Nat.cast_mul, Real.mul_rpow hb hB.le]
  have hcombine : (p.B : ℝ) ^ (θ / 2 - 1 / 4) =
      (p.B : ℝ) ^ (θ / 2) * (p.B : ℝ) ^ (-1 / 4 : ℝ) := by
    rw [← Real.rpow_add hB]
    congr 1
    ring
  rw [hscalePow, hcombine]
  dsimp [T]
  ring

end MonoidProduct.FixedHeight.GeneralSamplerStage
