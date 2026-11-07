import MonoidProduct.Dyck.FixedHeight.EligibleLiftRecursionConstants
import MonoidProduct.Dyck.FixedHeight.HeightExponents

set_option linter.style.header false

/-! # Quantitative coefficients of the eligible-lift potential -/
namespace MonoidProduct.FixedHeight

/-- The contraction gain is at least the exponent divided by `M+1`.
This quantifies the strictly positive denominator in the coefficient factory. -/
theorem countEnvelopeGain_lower {ε : ℝ} (hε : 0 ≤ ε) (M : ℕ) (hM : 0 < M) :
    ε / ((M : ℝ) + 1) ≤ countEnvelopeGain ε M := by
  let q := M2.rootCountContraction M
  have hq : 0 < q := (M2.rootCountContraction_mem M hM).1
  have hlog := Real.log_le_sub_one_of_pos hq
  have hp := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq (-ε))
  rw [Real.log_rpow hq] at hp
  have hh := mul_le_mul_of_nonneg_left hlog hε
  have hident : 1 - q = 1 / ((M : ℝ) + 1) := by
    dsimp [q, M2.rootCountContraction]
    field_simp
    ring
  unfold countEnvelopeGain
  change ε / ((M : ℝ) + 1) ≤ q ^ (-ε) - 1
  rw [div_eq_mul_inv, ← one_div, ← hident]
  nlinarith

/-- For exponents at most one the contraction gain is at most one. -/
theorem countEnvelopeGain_le_one {ε : ℝ} (hε : ε ≤ 1) (M : ℕ) (hM : 0 < M) :
    countEnvelopeGain ε M ≤ 1 := by
  obtain ⟨hq, hq1⟩ := M2.rootCountContraction_mem M hM
  have h := Real.rpow_le_rpow_of_exponent_ge hq hq1.le (show -(1 : ℝ) ≤ -ε by linarith)
  rw [Real.rpow_neg_one] at h
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hinv : (M2.rootCountContraction M)⁻¹ ≤ 2 := by
    unfold M2.rootCountContraction
    rw [inv_div]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < M)).2
    linarith
  unfold countEnvelopeGain
  linarith

/-- The actual factory's leading potential coefficient costs at most
`6 * (C * (M+1) / ε + 1)` when `0 < ε ≤ 1/2`. -/
theorem EligibleLiftParameters.ofBudget_coefficient_le
    (b M : ℕ) (N P ε C : ℝ)
    (hM : 4 ≤ M) (hN : 0 ≤ N) (hP : 0 ≤ P) (hε : 0 < ε)
    (hεhalf : ε ≤ 1 / 2) (hC : 0 ≤ C) :
    (EligibleLiftParameters.ofBudget b M N P ε C hM hN hP hε
      (by linarith) hC).A ≤ 6 * (C * ((M : ℝ) + 1) / ε + 1) := by
  let d := countEnvelopeGain ε M
  have hd : 0 < d := countEnvelopeGain_pos hε M (by omega)
  have hd1 : d ≤ 1 := countEnvelopeGain_le_one (by linarith) M (by omega)
  have hdl : ε / ((M : ℝ) + 1) ≤ d := countEnvelopeGain_lower hε.le M (by omega)
  have hquot : C / d ≤ C * ((M : ℝ) + 1) / ε := by
    apply (div_le_iff₀ hd).2
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hε).2
    have hdl' := (div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)).mp hdl
    have := mul_le_mul_of_nonneg_left hdl' hC
    convert this using 1 <;> ring
  have hb : 0 ≤ C / d + 1 := by positivity
  have hk : 0 ≤ (1 + d) * (C / d + 1) := by positivity
  have he : 0 < 1 - ε := by linarith
  have hdiv : (1 + d) * (C / d + 1) / (1 - ε) ≤
      2 * ((1 + d) * (C / d + 1)) := by
    apply (div_le_iff₀ he).2
    nlinarith
  change (1 + d) * (C / d + 1) / (1 - ε) + (1 + d) * (C / d + 1) ≤ _
  have hm := mul_le_mul_of_nonneg_right hd1 hb
  nlinarith

end MonoidProduct.FixedHeight
