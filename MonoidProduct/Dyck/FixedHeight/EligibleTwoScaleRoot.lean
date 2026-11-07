import MonoidProduct.Dyck.FixedHeight.EligibleTwoScaleAccuracy
import MonoidProduct.Dyck.FixedHeight.DyadicVolumeBudget

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional dense-host level-two scale estimation with a root profile -/
namespace MonoidProduct.FixedHeight.EligibleTwoPhysicalStage
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- The public dense-host volume allowance is five physical lengths. -/
def denseParameters {n : ℕ} (J : Window) (hhi : J.hi ≤ n) (C e a : ℕ) : Parameters n :=
  { J := J, B := 1, C := C, W := 5 * J.length, e := e, a := a,
    hi_le := hhi, thinning_pos := by decide }

/-- The dense-host volume promise is a theorem on every input, not an oracle input. -/
theorem denseParameters_volume {n : ℕ} (J : Window) (hhi : J.hi ≤ n) (C e a : ℕ)
    (x : M2Word n) :
    liftVolume 2 J (denseMask J) x ≤ (denseParameters J hhi C e a).W :=
  lowerEventVolume_two_le (extendWord x) J (denseMask J).starts

/-- A deterministic linear volume allowance yields a root physical-length scale. -/
theorem dense_volumeScale_le (k : ℕ) :
    ((k : ℝ) * (k + 5 * k)) ^ (1 / 4 : ℝ) ≤ 6 * Real.sqrt k := by
  have h6 : (6 : ℝ) ^ (1 / 4 : ℝ) ≤ 6 := by
    calc
      _ ≤ (6 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  have he : ((k : ℝ) * (k + 5 * k)) ^ (1 / 4 : ℝ) =
      (6 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt k := by
    rw [show (k : ℝ) * (k + 5 * k) = 6 * (k : ℝ) ^ 2 by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg _)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k), Real.sqrt_eq_rpow]
    norm_num
  rw [he]
  exact mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg _)

/-- The actual bounded dense-host scale estimator has a root-length,
reciprocal-thirty-second-power expected active-query profile on every input. -/
theorem denseScalePreparation_cost (F : EligibleTwoDetectorFamily) {n : ℕ}
    (J : Window) (hhi : J.hi ≤ n) (C D e a : ℕ) (hD : 0 < D) (ha : 0 < a)
    (x : M2Word n) :
    (boundedScalePreparation F (denseParameters J hhi C e a) D).cost x ≤
      (6 * scaleCoefficient F C (2 * D) e a) * Real.sqrt J.length *
        countEnvelope (1 / 32) (liftCount 2 J (denseMask J) x) := by
  have h := boundedScalePreparation_cost_envelope F (denseParameters J hhi C e a) D hD ha x
  have hc := scaleCoefficient_nonneg F C (2 * D) e a
  have hp := (countEnvelope_pos (1 / 32) (liftCount 2 J (denseMask J) x)).le
  have hs := dense_volumeScale_le J.length
  simp only [denseParameters, Parameters.k, Nat.cast_mul, Nat.cast_ofNat] at h
  apply h.trans
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hc) hp
  convert hh using 1 <;> ring

/-- Every nonempty source set has constant useful nonzero stop mass in the actual
finite estimator; the dense-host volume condition has been discharged. -/
theorem denseScalePreparation_good (F : EligibleTwoDetectorFamily) {n : ℕ}
    (J : Window) (hhi : J.hi ≤ n) (C D e a : ℕ)
    (hD : 1024 ≤ D) (ha : 0 < a) (hC : 64 ≤ C) (he : 8 ≤ e)
    (x : M2Word n) (hm : 0 < liftCount 2 J (denseMask J) x) :
    (4 / 5 : ℝ) ≤ prepEventMass
      (boundedScalePreparation F (denseParameters J hhi C e a) D) x
      (fun i => GoodScale (liftCount 2 J (denseMask J) x) i ∧ 0 < i.val) :=
  boundedScalePreparation_good_nonzero F (denseParameters J hhi C e a) hD ha hC he
    x hm (denseParameters_volume J hhi C e a x)

end MonoidProduct.FixedHeight.EligibleTwoPhysicalStage
