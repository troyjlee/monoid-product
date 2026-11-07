import MonoidProduct.Dyck.FixedHeight.EligibleOneEmptyValidity
import MonoidProduct.Dyck.FixedHeight.CarrierScalePreparationAccuracy

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # The actual false-EMPTY branch fits the all-input count envelope -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase CarrierDetectorStage
open QuantumQueryComplexity MonoidProduct.Infix.CappedQueryStopped

/-- Polynomial false-answer tails dominate any smaller positive count envelope. -/
theorem inverse_count_pow_le {a s : ℕ} {ε : ℝ} (ha : ε ≤ a) :
    (1 : ℝ) / ((s : ℝ) + 1) ^ a ≤ countEnvelope ε s := by
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le (by have := Nat.cast_nonneg (α := ℝ) s; linarith : (1 : ℝ) ≤ (s : ℝ) + 1)
  linarith

/-- A public inverse-density false-answer probability pays the positive validity
scale. The bound uses only the source count and applies outside every volume promise. -/
theorem falseEmpty_charge_scalar {p K E b k load : ℝ} {s a : ℕ} {ε : ℝ}
    (hp : 0 ≤ p) (hK : 0 ≤ K) (hE : 0 ≤ E) (hb : 1 ≤ b) (hk : 0 ≤ k)
    (hs : 0 < s) (ha : ε ≤ a)
    (hprob : p ≤ E / (b * ((s : ℝ) + 1) ^ a))
    (hload : load ≤ K * Real.sqrt (b * k) / Real.sqrt (s : ℝ)) :
    p * load ≤ E * K * Real.sqrt k * countEnvelope ε s := by
  have hb0 : 0 < b := by linarith
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsr : 1 ≤ Real.sqrt (s : ℝ) := by
    simpa using Real.sqrt_le_sqrt hs1
  have hl : load ≤ K * Real.sqrt (b * k) :=
    hload.trans (div_le_self (by positivity) hsr)
  have hp' : p ≤ E / b * countEnvelope ε s := by
    apply hprob.trans
    have h := mul_le_mul_of_nonneg_left (inverse_count_pow_le (s := s) ha)
      (div_nonneg hE hb0.le)
    convert h using 1 <;> ring
  have hsb : Real.sqrt b ≤ b := by
    have hh := Real.sq_sqrt hb0.le
    have hn := Real.sqrt_nonneg b
    nlinarith
  have hscale : Real.sqrt (b * k) ≤ b * Real.sqrt k := by
    rw [Real.sqrt_mul hb0.le]
    exact mul_le_mul_of_nonneg_right hsb (Real.sqrt_nonneg k)
  calc
    p * load ≤ p * (K * Real.sqrt (b * k)) := mul_le_mul_of_nonneg_left hl hp
    _ ≤ (E / b * countEnvelope ε s) * (K * Real.sqrt (b * k)) :=
      mul_le_mul_of_nonneg_right hp' (by positivity)
    _ ≤ (E / b * countEnvelope ε s) * (K * (b * Real.sqrt k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscale hK)
        (mul_nonneg (div_nonneg hE hb0.le) (countEnvelope_pos ε s).le)
    _ = _ := by field_simp

/-- The concrete bounded scale estimator pays the original-carrier false-EMPTY
validity load with a reciprocal eighth-power source-count envelope on every input. -/
theorem boundedScalePreparation_falseEmpty_charge (F : DetectorFamily) {n : ℕ}
    (p : Parameters n) (D z : ℕ) (ha : 0 < p.a) (he : p.e = Nat.log 2 p.b + z)
    (x : M2Word n) (hs : 0 < CarrierBase.localResetCount x p.J p.S)
    {K load : ℝ} (hK : 0 ≤ K)
    (hload : load ≤ K * Real.sqrt ((p.b : ℝ) * p.k) /
      Real.sqrt (CarrierBase.localResetCount x p.J p.S : ℝ)) :
    (boundedScalePreparation F p D).prob x 0 * load ≤
      ((2 : ℝ) ^ (p.a + 1) * (1 / 2 : ℝ) ^ z) * K * Real.sqrt p.k *
        countEnvelope (1 / 8) (CarrierBase.localResetCount x p.J p.S) := by
  apply falseEmpty_charge_scalar ((boundedScalePreparation F p D).prob_nonneg x 0)
    hK (by positivity) (by exact_mod_cast p.density.1) (by positivity) hs
    (by
      have hcast : (1 : ℝ) ≤ p.a := by exact_mod_cast ha
      linarith)
    (boundedScalePreparation_first_no_log F p D z he x hs) hload

end MonoidProduct.FixedHeight
