import MonoidProduct.Dyck.FixedHeight.EligibleLiftDetectorNative
import MonoidProduct.Dyck.M2.EligibleThresholdDetector

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Summable native threshold caps for arbitrary eligible multiplicity exponents -/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2

/-- For exponents at most one half, every useful positive threshold has dual
cap at least one. Native extraction's additive constant is therefore harmless. -/
theorem liftDetectorDualCap_one_le {N P ε : ℝ} {b k R W : ℕ}
    (hN : 1 ≤ N) (hP : 1 ≤ P) (hε : ε ≤ 1 / 2)
    (hb : 1 ≤ b) (hR : 1 ≤ R) (hRk : R ≤ k) :
    1 ≤ liftDetectorDualCap N P ε b k R W := by
  have hRreal : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRpos : (0 : ℝ) < R := by linarith
  have hbk : (R : ℝ) ≤ (b : ℝ) * k := by
    have : R ≤ b * k := hRk.trans (by nlinarith)
    exact_mod_cast this
  have henv : (R : ℝ) ^ (-(1 / 2 : ℝ)) ≤ multiplicityEnvelope ε R := by
    exact Real.rpow_le_rpow_of_exponent_le hRreal (by linarith)
  have hprod : 1 ≤ P * Real.sqrt ((b : ℝ) * k) * multiplicityEnvelope ε R := by
    calc
      1 = Real.sqrt (R : ℝ) * (R : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hRpos]
        norm_num
      _ ≤ (P * Real.sqrt ((b : ℝ) * k)) * multiplicityEnvelope ε R := by
        apply mul_le_mul _ henv (by positivity) (by positivity)
        calc
          Real.sqrt (R : ℝ) ≤ Real.sqrt ((b : ℝ) * k) := Real.sqrt_le_sqrt hbk
          _ ≤ P * Real.sqrt ((b : ℝ) * k) := by
            simpa using mul_le_mul_of_nonneg_right hP (Real.sqrt_nonneg ((b : ℝ) * k))
  have hneg : 1 ≤ N * Real.sqrt ((k : ℝ) + W) := by
    have hk : (1 : ℝ) ≤ (k : ℝ) + W := by
      have hc : (1 : ℝ) ≤ k := by exact_mod_cast hR.trans hRk
      linarith [Nat.cast_nonneg (α := ℝ) W]
    have hs := Real.one_le_sqrt.mpr hk
    nlinarith
  exact Real.one_le_sqrt.mpr (by nlinarith)

/-- Native amplified query caps follow the exact geometric ratio belonging to
half the multiplicity exponent, with no factor depending on schedule depth. -/
theorem liftTargetCircuit_dyadic_cap {n b k W e a h : ℕ} {N P ε : ℝ}
    (D : EligibleBooleanCircuit n) (hN : 1 ≤ N) (hP : 1 ≤ P) (hε : ε ≤ 1 / 2)
    (hb : 1 ≤ b) (hRk : 2 ^ h ≤ k)
    (hcap : (D.queries : ℝ) ≤ 16384 * eligibleAccuracyRounds e a (2 ^ h) *
      (1 + liftDetectorDualCap N P ε b k (2 ^ h) W)) :
    (D.queries : ℝ) ≤
      (32768 * (e + a : ℕ) * liftDetectorScale N P b k W) *
        ((h : ℝ) + 1) * liftThresholdRatio ε ^ h := by
  have hround : (eligibleAccuracyRounds e a (2 ^ h) : ℝ) ≤
      ((e + a : ℕ) : ℝ) * ((h : ℝ) + 1) := by
    have hr := eligibleAccuracyRounds_dyadic e a h
    have hn : eligibleAccuracyRounds e a (2 ^ h) ≤ (e + a) * (h + 1) := by nlinarith
    exact_mod_cast hn
  have hc := liftDetectorDualCap_one_le hN hP hε hb
    (Nat.succ_le_of_lt (pow_pos (by decide) h)) hRk (W := W)
  have hnon : 0 ≤ (eligibleAccuracyRounds e a (2 ^ h) : ℝ) := by positivity
  calc
    _ ≤ 16384 * eligibleAccuracyRounds e a (2 ^ h) *
        (1 + liftDetectorDualCap N P ε b k (2 ^ h) W) := hcap
    _ ≤ 32768 * eligibleAccuracyRounds e a (2 ^ h) *
        liftDetectorDualCap N P ε b k (2 ^ h) W := by nlinarith
    _ ≤ 32768 * (((e + a : ℕ) : ℝ) * ((h : ℝ) + 1)) *
        liftDetectorDualCap N P ε b k (2 ^ h) W := by gcongr
    _ = _ := by
      rw [liftDetectorDualCap_dyadic (by linarith) (by linarith)]
      ring

end MonoidProduct.FixedHeight
