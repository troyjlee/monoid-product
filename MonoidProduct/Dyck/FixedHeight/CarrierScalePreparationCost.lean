import MonoidProduct.Dyck.FixedHeight.CarrierDetectorStageCost

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Uniform all-input cost of the actual finite carrier scale estimator -/
namespace MonoidProduct.FixedHeight.CarrierDetectorStage
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- A common finite-schedule coefficient, independent of word length and input. -/
noncomputable def scaleCoefficient (F : DetectorFamily) (C D e a : ℕ) : ℝ :=
  3 * (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) * capCoefficient F C D e a /
    (1 - stageEnvelopeRatio)

/-- The finite-schedule coefficient is nonnegative. -/
theorem scaleCoefficient_nonneg (F : DetectorFamily) (C D e a : ℕ) :
    0 ≤ scaleCoefficient F C D e a := by
  have := capCoefficient_nonneg F C D e a
  have := stageEnvelopeRatio_mem.2
  unfold scaleCoefficient
  positivity

/-- Every real finite first-NO schedule has a summable all-input count envelope. -/
theorem scalePreparation_cost_envelope (F : DetectorFamily) {n : ℕ} (p : Parameters n)
    (D t : ℕ) (ha : 0 < p.a) (hcap : ∀ i : Fin t, 2 ^ i.val ≤ D * p.k)
    (x : M2Word n) :
    (scalePreparation F p t).cost x ≤
      scaleCoefficient F p.C D p.e p.a * volumeScale p.b p.k p.W *
        rootEnvelope (CarrierBase.localResetCount x p.J p.S) := by
  have hA := capCoefficient_nonneg F p.C D p.e p.a
  have hr := rootEnvelope_pos (CarrierBase.localResetCount x p.J p.S)
  have hv := volumeScale_nonneg p.b p.k p.W
  have hc : 0 ≤ (3 * (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) *
      capCoefficient F p.C D p.e p.a) * volumeScale p.b p.k p.W *
        rootEnvelope (CarrierBase.localResetCount x p.J p.S) := by positivity
  calc
    _ ≤ ∑ i : Fin t, (preparation F (p.atScale i.val)).cost x :=
      firstNoPreparation_cost_le t _ x
    _ ≤ ∑ i : Fin t,
        (3 * (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) * capCoefficient F p.C D p.e p.a) *
          volumeScale p.b p.k p.W * rootEnvelope (CarrierBase.localResetCount x p.J p.S) *
            ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 8 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact preparation_cost_uniform F (p.atScale i.val) D ha (hcap i) x
    _ = ((3 * (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) * capCoefficient F p.C D p.e p.a) *
        volumeScale p.b p.k p.W * rootEnvelope (CarrierBase.localResetCount x p.J p.S)) *
          ∑ i : Fin t, ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 8 : ℝ) := by rw [Finset.mul_sum]
    _ ≤ ((3 * (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) * capCoefficient F p.C D p.e p.a) *
        volumeScale p.b p.k p.W * rootEnvelope (CarrierBase.localResetCount x p.J p.S)) *
          (1 / (1 - stageEnvelopeRatio)) :=
      mul_le_mul_of_nonneg_left (scale_eighth_sum_le t) hc
    _ = _ := by unfold scaleCoefficient; ring

/-- An empty original host carrier stays empty under every actual public mask. -/
theorem Parameters.selected_empty {n : ℕ} (p : Parameters n) (hk : p.k = 0) (σ : p.Seed) :
    carrierSize p.J (p.selected σ) = 0 := by
  have hsub : M2.eligible p.J (p.selected σ).carrier ⊆ M2.eligible p.J p.S.carrier := by
    exact Finset.inter_subset_inter (selectedCarrier_subset _ _ _) (Finset.Subset.refl _)
  have h := Finset.card_le_card hsub
  change carrierSize p.J (p.selected σ) ≤ p.k at h
  omega

/-- No queries are used on any input when the original host carrier is empty. -/
theorem preparation_cost_empty (F : DetectorFamily) {n : ℕ} (p : Parameters n)
    (hk : p.k = 0) (x : M2Word n) : (preparation F p).cost x = 0 := by
  rw [preparation_cost]
  have h (σ : p.Seed) : (maskPreparation F p σ).cost x = 0 := by
    simp [maskPreparation, p.selected_empty hk σ, Preparation.never]
  simp_rw [h]
  exact stratifiedAverage_const p.thinning_pos 0

/-- The finite capped scale estimator costs zero for an empty original host carrier. -/
theorem scalePreparation_cost_empty (F : DetectorFamily) {n : ℕ} (p : Parameters n)
    (hk : p.k = 0) (t : ℕ) (x : M2Word n) : (scalePreparation F p t).cost x = 0 := by
  apply le_antisymm _ ((scalePreparation F p t).cost_nonneg x)
  have h := firstNoPreparation_cost_le t (fun i => preparation F (p.atScale i.val)) x
  apply h.trans_eq
  apply Finset.sum_eq_zero
  intro i _
  exact preparation_cost_empty F (p.atScale i.val) hk x

/-- The public bounded estimator has the desired fourth-root volume and reciprocal
eighth-power count envelope on every input, with no volume promise or hidden advice. -/
theorem boundedScalePreparation_cost_envelope (F : DetectorFamily) {n : ℕ}
    (p : Parameters n) (D : ℕ) (hD : 0 < D) (ha : 0 < p.a) (x : M2Word n) :
    (boundedScalePreparation F p D).cost x ≤
      scaleCoefficient F p.C (2 * D) p.e p.a * volumeScale p.b p.k p.W *
        rootEnvelope (CarrierBase.localResetCount x p.J p.S) := by
  by_cases hk : p.k = 0
  · rw [boundedScalePreparation, scalePreparation_cost_empty F p hk]
    exact mul_nonneg (mul_nonneg (scaleCoefficient_nonneg _ _ _ _ _)
      (volumeScale_nonneg _ _ _)) (rootEnvelope_pos _).le
  · apply scalePreparation_cost_envelope F p (2 * D) _ ha
    intro i
    have hi : i.val ≤ p.scaleDepth D - 1 := by have := i.isLt; omega
    exact (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hi).trans
      (by simpa [Nat.mul_assoc] using p.lastScale_le D hD (Nat.pos_of_ne_zero hk))

end MonoidProduct.FixedHeight.CarrierDetectorStage
