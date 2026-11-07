import MonoidProduct.Dyck.FixedHeight.GeneralSamplerStageBounds
import MonoidProduct.Dyck.M2.StratifiedStageScalar

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Volume-free reciprocal-density envelopes for the actual carrier stage -/

namespace MonoidProduct.FixedHeight.GeneralSamplerStage
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

variable {q G Δ : ℕ}

/-- The fresh selected-event mean never exceeds the original local carrier count. -/
theorem density_le_carrier (q : ℕ) {n : ℕ} (p : Parameters G Δ n) (x : M2Word n) :
    (liftCount q p.J p.S x : ℝ) / p.B ≤ p.k := by
  have hB : (1 : ℝ) ≤ p.B := by exact_mod_cast p.thinning_pos
  exact (div_le_self (by positivity) hB).trans
    (by exact_mod_cast liftCount_le_carrierSize (q := q) p.J p.S x)

/-- Positive fresh mean entails a genuinely positive original event count. -/
theorem count_pos_of_density {n : ℕ} (p : Parameters G Δ n) (x : M2Word n)
    (hμ : 0 < (liftCount q p.J p.S x : ℝ) / p.B) :
    0 < liftCount q p.J p.S x := by
  by_contra hn
  have hz : liftCount q p.J p.S x = 0 := by omega
  simp only [hz, Nat.cast_zero, zero_div, lt_self_iff_false] at hμ

/-- Every early scale has NO probability at most `8/μ`, without any positive volume promise. -/
theorem preparation_no_envelope (F : DetectorFamily q (4 * G) (Δ + 2)) {n : ℕ} (p : Parameters G Δ n)
    (ha : 0 < p.a) (x : M2Word n)
    (hμ : 2 ≤ (liftCount q p.J p.S x : ℝ) / p.B) :
    (preparation F p).prob x none ≤ 8 / ((liftCount q p.J p.S x : ℝ) / p.B) := by
  have hμ0 : 0 < (liftCount q p.J p.S x : ℝ) / p.B := by linarith
  obtain ⟨j, _, ht, hl⟩ := exists_useful_density_threshold hμ (density_le_carrier q p x)
  exact (preparation_no F p x (count_pos_of_density p x hμ0) j ht).trans
    (useful_density_no_tail hμ0 ha p.e j hl)


end MonoidProduct.FixedHeight.GeneralSamplerStage
