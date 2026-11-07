import MonoidProduct.Dyck.FixedHeight.CarrierDetectorStageBounds
import MonoidProduct.Dyck.M2.StratifiedStageScalar

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Volume-free reciprocal-density envelopes for the actual carrier stage -/

namespace MonoidProduct.FixedHeight.CarrierDetectorStage
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- The fresh selected-event mean never exceeds the original local carrier count. -/
theorem density_le_carrier {n : ℕ} (p : Parameters n) (x : M2Word n) :
    (CarrierBase.localResetCount x p.J p.S : ℝ) / p.B ≤ p.k := by
  have hB : (1 : ℝ) ≤ p.B := by exact_mod_cast p.thinning_pos
  exact (div_le_self (by positivity) hB).trans
    (by exact_mod_cast CarrierBase.localResetCount_le_carrierSize x p.J p.S)

/-- Positive fresh mean entails a genuinely positive original event count. -/
theorem count_pos_of_density {n : ℕ} (p : Parameters n) (x : M2Word n)
    (hμ : 0 < (CarrierBase.localResetCount x p.J p.S : ℝ) / p.B) :
    0 < CarrierBase.localResetCount x p.J p.S := by
  by_contra hn
  have hz : CarrierBase.localResetCount x p.J p.S = 0 := by omega
  simp only [hz, Nat.cast_zero, zero_div, lt_self_iff_false] at hμ

/-- Every early scale has NO probability at most `8/μ`, without any positive volume promise. -/
theorem preparation_no_envelope (F : DetectorFamily) {n : ℕ} (p : Parameters n)
    (ha : 0 < p.a) (x : M2Word n)
    (hμ : 2 ≤ (CarrierBase.localResetCount x p.J p.S : ℝ) / p.B) :
    (preparation F p).prob x none ≤ 8 / ((CarrierBase.localResetCount x p.J p.S : ℝ) / p.B) := by
  have hμ0 : 0 < (CarrierBase.localResetCount x p.J p.S : ℝ) / p.B := by linarith
  obtain ⟨j, _, ht, hl⟩ := exists_useful_density_threshold hμ (density_le_carrier p x)
  exact (preparation_no F p x (count_pos_of_density p x hμ0) j ht).trans
    (useful_density_no_tail hμ0 ha p.e j hl)

/-- Every early scale's actual expected cost has a reciprocal eighth-power
count envelope. Bad masks and all higher-threshold error paths remain included. -/
theorem preparation_cost_envelope (F : DetectorFamily) {n : ℕ} (p : Parameters n)
    (ha : 0 < p.a) (x : M2Word n)
    (hμ : 2 ≤ (CarrierBase.localResetCount x p.J p.S : ℝ) / p.B) :
    (preparation F p).cost x ≤ capBound F p *
      (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) *
        ((CarrierBase.localResetCount x p.J p.S : ℝ) / p.B) ^ (-1 / 8 : ℝ) := by
  have hμ0 : 0 < (CarrierBase.localResetCount x p.J p.S : ℝ) / p.B := by linarith
  obtain ⟨j, _, ht, hl⟩ := exists_useful_density_threshold hμ (density_le_carrier p x)
  have hcost := preparation_cost_count F p x (count_pos_of_density p x hμ0) j ht
  have henv := useful_density_cost_envelope (by linarith :
    1 ≤ (CarrierBase.localResetCount x p.J p.S : ℝ) / p.B) ha p.e j hl
  have hmul := mul_le_mul_of_nonneg_left henv (capBound_nonneg F p)
  apply hcost.trans
  convert hmul using 1 <;> (try unfold thresholdFactor) <;> ring

end MonoidProduct.FixedHeight.CarrierDetectorStage
