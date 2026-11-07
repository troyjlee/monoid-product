import MonoidProduct.Dyck.FixedHeight.EligibleTwoPhysicalStageBounds
import MonoidProduct.Dyck.FixedHeight.EligibleTwoStageScalar

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Volume-free reciprocal-density envelopes for the actual carrier stage -/

namespace MonoidProduct.FixedHeight.EligibleTwoPhysicalStage
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- The fresh selected-event mean never exceeds the original local carrier count. -/
theorem density_le_carrier {n : ℕ} (p : Parameters n) (x : M2Word n) :
    (liftCount 2 p.J (denseMask p.J) x : ℝ) / p.B ≤ p.k := by
  have hB : (1 : ℝ) ≤ p.B := by exact_mod_cast p.thinning_pos
  exact (div_le_self (by positivity) hB).trans
    (by
      have h := liftCount_le_carrierSize (q := 2) p.J (denseMask p.J) x
      rw [carrierSize_denseMask ⟨le_rfl, le_rfl⟩] at h
      exact_mod_cast h)

/-- Positive fresh mean entails a genuinely positive original event count. -/
theorem count_pos_of_density {n : ℕ} (p : Parameters n) (x : M2Word n)
    (hμ : 0 < (liftCount 2 p.J (denseMask p.J) x : ℝ) / p.B) :
    0 < liftCount 2 p.J (denseMask p.J) x := by
  by_contra hn
  have hz : liftCount 2 p.J (denseMask p.J) x = 0 := by omega
  simp only [hz, Nat.cast_zero, zero_div, lt_self_iff_false] at hμ

/-- Every early scale has NO probability at most `8/μ`, without any positive volume promise. -/
theorem preparation_no_envelope (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (ha : 0 < p.a) (x : M2Word n)
    (hμ : 2 ≤ (liftCount 2 p.J (denseMask p.J) x : ℝ) / p.B) :
    (preparation F p).prob x none ≤ 8 / ((liftCount 2 p.J (denseMask p.J) x : ℝ) / p.B) := by
  have hμ0 : 0 < (liftCount 2 p.J (denseMask p.J) x : ℝ) / p.B := by linarith
  obtain ⟨j, _, ht, hl⟩ := exists_useful_density_threshold hμ (density_le_carrier p x)
  exact (preparation_no F p x (count_pos_of_density p x hμ0) j ht).trans
    (useful_density_no_tail hμ0 ha p.e j hl)

/-- Every early scale's actual expected cost has a reciprocal eighth-power
count envelope. Bad masks and all higher-threshold error paths remain included. -/
theorem preparation_cost_envelope (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (ha : 0 < p.a) (x : M2Word n)
    (hμ : 2 ≤ (liftCount 2 p.J (denseMask p.J) x : ℝ) / p.B) :
    (preparation F p).cost x ≤ capBound F p *
      (8 + 4 / (1 - twoStageEnvelopeRatio) ^ 2) *
        ((liftCount 2 p.J (denseMask p.J) x : ℝ) / p.B) ^ (-1 / 32 : ℝ) := by
  have hμ0 : 0 < (liftCount 2 p.J (denseMask p.J) x : ℝ) / p.B := by linarith
  obtain ⟨j, _, ht, hl⟩ := exists_useful_density_threshold hμ (density_le_carrier p x)
  have hcost := preparation_cost_count F p x (count_pos_of_density p x hμ0) j ht
  have henv := twoUseful_density_cost_envelope (by linarith :
    1 ≤ (liftCount 2 p.J (denseMask p.J) x : ℝ) / p.B) ha p.e j hl
  have hmul := mul_le_mul_of_nonneg_left henv (capBound_nonneg F p)
  apply hcost.trans
  convert hmul using 1 <;> (try unfold thresholdFactor) <;> ring

end MonoidProduct.FixedHeight.EligibleTwoPhysicalStage
