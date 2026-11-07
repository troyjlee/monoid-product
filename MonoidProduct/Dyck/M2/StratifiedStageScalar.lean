import MonoidProduct.Dyck.M2.StratifiedDetectorStage

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Power-envelope bounds for a useful stratified detector stage

An eighth-power envelope is deliberately weaker than the source's logarithmic
quarter-power expression, but is enough for the bounded final induction and
turns the total scale-estimation cost into a geometric sum.
-/
namespace MonoidProduct.M2

/-- The slower geometric ratio that absorbs the threshold amplification factor. -/
noncomputable def stageEnvelopeRatio : ℝ := (2 : ℝ) ^ (-1 / 8 : ℝ)

/-- The envelope ratio is strictly between zero and one. -/
theorem stageEnvelopeRatio_mem : 0 < stageEnvelopeRatio ∧ stageEnvelopeRatio < 1 := by
  constructor
  · exact Real.rpow_pos_of_pos (by norm_num) _
  · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-- Two envelope factors give one quarter-power threshold factor. -/
theorem stageEnvelopeRatio_sq : stageEnvelopeRatio ^ 2 = thresholdRatio := by
  unfold stageEnvelopeRatio thresholdRatio
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The linear amplification factor is absorbed into one slower geometric factor. -/
theorem threshold_linear_le_envelope (j : ℕ) :
    ((j : ℝ) + 1) * thresholdRatio ^ j ≤
      stageEnvelopeRatio ^ j / (1 - stageEnvelopeRatio) ^ 2 := by
  have h := threshold_arithmetic_geometric_sum_le stageEnvelopeRatio
    stageEnvelopeRatio_mem.1.le stageEnvelopeRatio_mem.2 (j + 1)
  have hsingle := Finset.single_le_sum (s := Finset.range (j + 1))
    (f := fun h : ℕ => ((h : ℝ) + 1) * stageEnvelopeRatio ^ h)
    (fun h _ => by have := stageEnvelopeRatio_mem.1.le; positivity)
    (show j ∈ Finset.range (j + 1) by simp)
  have hm := mul_le_mul_of_nonneg_right (hsingle.trans h)
    (pow_nonneg stageEnvelopeRatio_mem.1.le j)
  rw [← stageEnvelopeRatio_sq, ← pow_mul, Nat.mul_comm 2 j, pow_mul]
  convert hm using 1 <;> ring

/-- A positive error exponent gives a reciprocal threshold error bound. -/
theorem eligibleTargetError_le_inv {a : ℕ} (ha : 0 < a) (e R : ℕ) (hR : 0 < R) :
    eligibleTargetError e a R ≤ 1 / (R : ℝ) := by
  have hnum : (1 / 2 : ℝ) ^ e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hden : (R : ℝ) ≤ ((R : ℝ) + 1) ^ a := by
    have h := le_self_pow₀ (show (1 : ℝ) ≤ (R : ℝ) + 1 by have := Nat.cast_nonneg (α := ℝ) R; linarith) ha.ne'
    linarith
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  unfold eligibleTargetError
  apply (div_le_div₀ (by norm_num) hnum hRr hden)

/-- The useful dyadic threshold is within a factor four of the physical reset density. -/
theorem exists_useful_density_threshold {k : ℕ} {μ : ℝ} (hμ : 2 ≤ μ) (hk : μ ≤ k) :
    ∃ j : ℕ, j < eligibleThresholdDepth k ∧
      ((2 ^ j : ℕ) : ℝ) ≤ μ / 2 ∧ μ / 4 < ((2 ^ j : ℕ) : ℝ) := by
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ μ / 2 by linarith)
    (show (1 : ℝ) < 2 by norm_num)
  have hpow : 2 ^ j ≤ k := by
    have hc : ((2 ^ j : ℕ) : ℝ) ≤ k := by
      push_cast
      linarith
    exact_mod_cast hc
  refine ⟨j, ?_, ?_, ?_⟩
  · have hlog := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hpow
    unfold eligibleThresholdDepth
    omega
  · simpa using hj
  · rw [pow_succ] at hj'
    push_cast
    linarith

/-- On the useful threshold, both the Chebyshev and detector errors have a reciprocal-density tail. -/
theorem useful_density_no_tail {μ : ℝ} (hμ : 0 < μ) {a : ℕ} (ha : 0 < a)
    (e j : ℕ) (hj : μ / 4 < ((2 ^ j : ℕ) : ℝ)) :
    4 / μ + eligibleTargetError e a (2 ^ j) ≤ 8 / μ := by
  have hp : (0 : ℝ) < (2 ^ j : ℕ) := by positivity
  have h := eligibleTargetError_le_inv ha e (2 ^ j) (Nat.two_pow_pos j)
  have hi : 1 / ((2 ^ j : ℕ) : ℝ) ≤ 4 / μ := by
    apply (div_le_div_iff₀ hp hμ).mpr
    linarith
  calc
    _ ≤ 4 / μ + 4 / μ := add_le_add le_rfl (h.trans hi)
    _ = _ := by ring

/-- A useful threshold's slower geometric factor is bounded by the physical density envelope. -/
theorem useful_density_envelope {μ : ℝ} (hμ : 0 < μ) (j : ℕ)
    (hj : μ / 4 < ((2 ^ j : ℕ) : ℝ)) :
    stageEnvelopeRatio ^ j ≤ 4 * μ ^ (-1 / 8 : ℝ) := by
  have h := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < μ / 4 by positivity)
    hj.le (by norm_num : (-1 / 8 : ℝ) ≤ 0)
  have hc : (4 : ℝ) ^ (1 / 8 : ℝ) ≤ 4 := by
    calc
      _ ≤ (4 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  have he : (μ / 4) ^ (-1 / 8 : ℝ) = μ ^ (-1 / 8 : ℝ) * (4 : ℝ) ^ (1 / 8 : ℝ) := by
    rw [Real.div_rpow hμ.le (by norm_num)]
    have hi : (4 : ℝ) ^ (-1 / 8 : ℝ) = ((4 : ℝ) ^ (1 / 8 : ℝ))⁻¹ := by
      rw [show (-1 / 8 : ℝ) = -(1 / 8) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    rw [hi, div_inv_eq_mul]
  rw [he] at h
  unfold stageEnvelopeRatio
  rw [Real.rpow_pow_comm (by norm_num)]
  push_cast at h
  exact h.trans (by nlinarith [Real.rpow_nonneg hμ.le (-1 / 8 : ℝ)])

/-- The input-sensitive stage expression admits a simple summable power envelope. -/
theorem useful_density_cost_envelope {μ : ℝ} (hμ : 1 ≤ μ) {a : ℕ} (ha : 0 < a)
    (e j : ℕ) (hj : μ / 4 < ((2 ^ j : ℕ) : ℝ)) :
    4 / μ + ((j : ℝ) + 1) * thresholdRatio ^ j + eligibleTargetError e a (2 ^ j) ≤
      (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) * μ ^ (-1 / 8 : ℝ) := by
  have hμ0 : 0 < μ := by linarith
  have hn := useful_density_no_tail hμ0 ha e j hj
  have he := (threshold_linear_le_envelope j).trans
    (div_le_div_of_nonneg_right (useful_density_envelope hμ0 j hj) (sq_nonneg _))
  have hr : 1 / μ ≤ μ ^ (-1 / 8 : ℝ) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hμ (by norm_num)
  simp only [div_eq_mul_inv] at hn he hr ⊢
  nlinarith

end MonoidProduct.M2
