import MonoidProduct.Dyck.M2.StratifiedStageCost

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Uniform density envelopes of the actual physical detector stage -/
namespace MonoidProduct.M2

/-- There is at most one physical reset start per queried coordinate. -/
theorem resetCount_le_length {n : ℕ} (x : M2Word n) : resetCount x ≤ n := by
  have h : (resetCount x : ℝ) ≤ n := by
    rw [resetCount_eq_sum]
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs <;> norm_num
      _ = _ := by simp
  exact_mod_cast h

/-- The physical reset density never exceeds the public number of padded blocks. -/
theorem resetDensity_le_paddingBlocks {n b : ℕ} (hb : 0 < b) (x : M2Word n) :
    (resetCount x : ℝ) / b ≤ paddingBlocks n b := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  apply (div_le_iff₀ hbr).mpr
  exact_mod_cast (resetCount_le_length x).trans (blockPaddedLength_bounds n hb).1

/-- All early scales have the simple reciprocal-density stopping tail. -/
theorem stratifiedDetectorStage_no_envelope (F : StratifiedDetectorFamily)
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b) (C e : ℕ) {a : ℕ} (ha : 0 < a)
    (x : M2Word n) (hμ : 2 ≤ (resetCount x : ℝ) / b) :
    (stratifiedDetectorStage F hn hb C e a).prob x none ≤
      8 / ((resetCount x : ℝ) / b) := by
  have hμ0 : (0 : ℝ) < (resetCount x : ℝ) / b := by linarith
  have hm : 0 < resetCount x := by
    have := (div_pos_iff.mp hμ0)
    rcases this with h | h
    · exact_mod_cast h.1
    · have : (0 : ℝ) ≤ b := by positivity
      linarith [h.2]
  obtain ⟨j, hj, ht, hl⟩ := exists_useful_density_threshold hμ
    (resetDensity_le_paddingBlocks hb x)
  exact (stratifiedDetectorStage_no F hn hb C e a x hm j hj ht).trans
    (useful_density_no_tail hμ0 ha e j hl)

/-- The true expected cost at every early scale has a summable eighth-power envelope. -/
theorem stratifiedDetectorStage_cost_envelope (F : StratifiedDetectorFamily)
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b) (C e : ℕ) {a : ℕ} (ha : 0 < a)
    (x : M2Word n) (hμ : 2 ≤ (resetCount x : ℝ) / b) :
    (stratifiedDetectorStage F hn hb C e a).cost x ≤
      2 * (eligibleScheduleConstant F.coefficient b (paddingBlocks n b)
        (C * paddingBlocks n b) e a *
        ((8 + 4 / (1 - stageEnvelopeRatio) ^ 2) *
          ((resetCount x : ℝ) / b) ^ (-1 / 8 : ℝ)) / (1 - thresholdRatio) ^ 2) := by
  have hμ0 : (0 : ℝ) < (resetCount x : ℝ) / b := by linarith
  have hm : 0 < resetCount x := by
    have := (div_pos_iff.mp hμ0)
    rcases this with h | h
    · exact_mod_cast h.1
    · have : (0 : ℝ) ≤ b := by positivity
      linarith [h.2]
  obtain ⟨j, hj, ht, hl⟩ := exists_useful_density_threshold hμ
    (resetDensity_le_paddingBlocks hb x)
  apply (stratifiedDetectorStage_cost F hn hb C e a x hm j hj ht).trans
  have he := useful_density_cost_envelope (by linarith :
    1 ≤ (resetCount x : ℝ) / b) ha e j hl
  have hA : 0 ≤ eligibleScheduleConstant F.coefficient b (paddingBlocks n b)
      (C * paddingBlocks n b) e a := by
    unfold eligibleScheduleConstant eligibleDetectorScale
    positivity
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hA) (sq_nonneg _))
    (by norm_num)

end MonoidProduct.M2
