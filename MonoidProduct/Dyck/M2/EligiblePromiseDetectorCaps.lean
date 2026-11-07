import MonoidProduct.Dyck.M2.EligiblePromiseDetectorAccuracy

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Geometric public caps for dyadic eligible promise detectors -/
namespace MonoidProduct.M2

/-- The public balanced scale before dividing by the reset threshold's fourth root. -/
noncomputable def eligibleDetectorScale (K : ℝ) (b k W : ℕ) : ℝ :=
  Real.sqrt ((K * Real.sqrt ((b : ℝ) * k)) * (K * Real.sqrt ((k : ℝ) + W)))

/-- The entire threshold dependence is an explicit reciprocal fourth root. -/
theorem eligibleDetectorDualCap_factor (K : ℝ) (b k R W : ℕ) :
    eligibleDetectorDualCap K b k R W =
      eligibleDetectorScale K b k W / Real.sqrt (Real.sqrt (R : ℝ)) := by
  unfold eligibleDetectorDualCap eligibleDetectorScale
  rw [show K * Real.sqrt ((b : ℝ) * k) / Real.sqrt (R : ℝ) *
      (K * Real.sqrt ((k : ℝ) + W)) =
      ((K * Real.sqrt ((b : ℝ) * k)) * (K * Real.sqrt ((k : ℝ) + W))) /
        Real.sqrt (R : ℝ) by ring, Real.sqrt_div]
  have hs := mul_nonneg (sq_nonneg K)
    (mul_nonneg (Real.sqrt_nonneg ((b : ℝ) * k)) (Real.sqrt_nonneg ((k : ℝ) + W)))
  nlinarith

/-- The exact balanced cap decays geometrically over public dyadic thresholds. -/
theorem eligibleDetectorDualCap_dyadic (K : ℝ) (b k W h : ℕ) :
    eligibleDetectorDualCap K b k (2 ^ h) W =
      eligibleDetectorScale K b k W * thresholdRatio ^ h := by
  rw [eligibleDetectorDualCap_factor, thresholdRatio_pow]
  have hp : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
  have he : (Real.sqrt (Real.sqrt ((2 : ℝ) ^ h)))⁻¹ =
      ((2 : ℝ) ^ h) ^ (-1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
    norm_num
    rw [Real.rpow_neg hp.le]
  simpa only [Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, he]

/-- For useful thresholds the balanced cap is at least one, so extraction's
additive constant is absorbed without a logarithmic schedule penalty. -/
theorem eligibleDetectorDualCap_one_le {K : ℝ} {b k R W : ℕ}
    (hK : 1 ≤ K) (hb : 1 ≤ b) (hR : 1 ≤ R) (hRk : R ≤ k) :
    1 ≤ eligibleDetectorDualCap K b k R W := by
  have hbk : (R : ℝ) ≤ (b : ℝ) * k := by
    have : R ≤ b * k := hRk.trans (by nlinarith)
    exact_mod_cast this
  have hrootR : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hR)
  have hP : 1 ≤ K * Real.sqrt ((b : ℝ) * k) / Real.sqrt (R : ℝ) := by
    apply (one_le_div hrootR).mpr
    have hs := Real.sqrt_le_sqrt hbk
    have hm := mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg ((b : ℝ) * k))
    nlinarith
  have hN : 1 ≤ K * Real.sqrt ((k : ℝ) + W) := by
    have hk : (1 : ℝ) ≤ (k : ℝ) + W := by
      have : 1 ≤ k := hR.trans hRk
      have hc : (1 : ℝ) ≤ k := by exact_mod_cast this
      linarith [Nat.cast_nonneg (α := ℝ) W]
    have hs := Real.one_le_sqrt.mpr hk
    nlinarith
  apply Real.one_le_sqrt.mpr
  nlinarith

/-- Actual native amplified query caps fit the arithmetic-geometric profile. -/
theorem eligibleTargetCircuit_dyadic_cap {n b k W e a h : ℕ} {K : ℝ}
    (D : EligibleBooleanCircuit n) (hK : 1 ≤ K) (hb : 1 ≤ b) (hRk : 2 ^ h ≤ k)
    (hcap : (D.queries : ℝ) ≤ 16384 * eligibleAccuracyRounds e a (2 ^ h) *
      (1 + eligibleDetectorDualCap K b k (2 ^ h) W)) :
    (D.queries : ℝ) ≤
      (32768 * (e + a : ℕ) * eligibleDetectorScale K b k W) *
        ((h : ℝ) + 1) * thresholdRatio ^ h := by
  have hround : (eligibleAccuracyRounds e a (2 ^ h) : ℝ) ≤
      ((e + a : ℕ) : ℝ) * ((h : ℝ) + 1) := by
    have hr := eligibleAccuracyRounds_dyadic e a h
    have hn : eligibleAccuracyRounds e a (2 ^ h) ≤ (e + a) * (h + 1) := by nlinarith
    exact_mod_cast hn
  have hc := eligibleDetectorDualCap_one_le hK hb (Nat.succ_le_of_lt (pow_pos (by decide) h)) hRk (W := W)
  have hnon : 0 ≤ (eligibleAccuracyRounds e a (2 ^ h) : ℝ) := by positivity
  calc
    _ ≤ 16384 * eligibleAccuracyRounds e a (2 ^ h) *
        (1 + eligibleDetectorDualCap K b k (2 ^ h) W) := hcap
    _ ≤ 32768 * eligibleAccuracyRounds e a (2 ^ h) *
        eligibleDetectorDualCap K b k (2 ^ h) W := by nlinarith
    _ ≤ 32768 * (((e + a : ℕ) : ℝ) * ((h : ℝ) + 1)) *
        eligibleDetectorDualCap K b k (2 ^ h) W := by gcongr
    _ = _ := by rw [eligibleDetectorDualCap_dyadic]; ring

end MonoidProduct.M2
