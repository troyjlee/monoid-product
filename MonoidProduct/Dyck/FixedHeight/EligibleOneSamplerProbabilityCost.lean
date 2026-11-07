import MonoidProduct.Dyck.FixedHeight.EligibleOneSamplerProbability

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Summable all-input cost of the real scale-selected source-pivot sampler -/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped CarrierDetectorStage

/-- The stronger public mask stays within a fixed multiple of the local original
carrier count at every tested scale. -/
theorem stronger_block_cap {n : ℕ} (p : Parameters n) (D : ℕ) (hD : 0 < D)
    (hk : 0 < p.k) (i : Fin (p.scaleDepth D)) :
    (stronger p i.val).B ≤ (2048 * D) * (stronger p i.val).k := by
  have hi : i.val ≤ p.scaleDepth D - 1 := by have := i.isLt; omega
  have h := (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hi).trans (p.lastScale_le D hD hk)
  change 1024 * 2 ^ i.val ≤ 2048 * D * p.k
  nlinarith

/-- Stronger thinning can only decrease the reciprocal quarter-power weight. -/
theorem stronger_power_le {n : ℕ} (p : Parameters n) (j : ℕ) :
    ((stronger p j).B : ℝ) ^ (-1 / 4 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) ^ (-1 / 4 : ℝ) := by
  apply Real.rpow_le_rpow_of_nonpos (by positivity)
    (show ((2 ^ j : ℕ) : ℝ) ≤ (stronger p j).B by dsimp [stronger]; push_cast; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j])
    (by norm_num)

/-- Every tested continuation has the public isolation cap, including false
premature stops and the zero-cost initial EMPTY continuation. -/
theorem pivotContinuation_cost_cap {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (hden : CarrierDensity p.b p.J p.S) (D : ℕ) (hD : 0 < D) (hk : 0 < p.k)
    (x : M2Word n) (i : Fin (p.scaleDepth D)) :
    (pivotContinuation p hJ (p.scaleDepth D) i.castSucc).cost x ≤
      isolationCoefficient 1073741824 (2048 * D) 20 * volumeScale p.b p.k p.W *
        ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 4 : ℝ) := by
  have hC := isolationCoefficient_nonneg 1073741824 (2048 * D) 20
  have hV := volumeScale_nonneg p.b p.k p.W
  by_cases hi : i.val = 0
  · simp only [pivotContinuation, Fin.val_castSucc, hi, ite_true]
    change (0 : ℝ) ≤ _
    positivity
  · simp only [pivotContinuation, Fin.val_castSucc, hi, ite_false, i.isLt, dite_true]
    change (preparation (stronger p i.val) hJ 20).cost x ≤ _
    have h := preparation_cost_volumeScale (stronger p i.val) hJ hden 20 (2048 * D)
      (stronger_block_cap p D hD hk i) x
    exact h.trans (mul_le_mul_of_nonneg_left (stronger_power_le p i.val) (mul_nonneg hC hV))

/-- Exhausting the public scale list has no additional isolation cost. -/
theorem pivotContinuation_exhausted_cost {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (N : ℕ) (x : M2Word n) :
    (pivotContinuation p hJ N (Fin.last N)).cost x = 0 := by
  simp only [pivotContinuation, Fin.val_last, lt_self_iff_false, dite_false]
  split_ifs <;> rfl

/-- The second stage is averaged with its actual stopping law. Its entire cost
is summable, without conditioning on correct scales, isolation, or low volume. -/
theorem pivotContinuation_weighted_cost {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (hden : CarrierDensity p.b p.J p.S) (D : ℕ) (hD : 0 < D) (hk : 0 < p.k)
    (ha : 0 < p.a) (x : M2Word n) :
    (∑ i : Fin (p.scaleDepth D + 1), (boundedScalePreparation concreteFamily p D).prob x i *
      (pivotContinuation p hJ (p.scaleDepth D) i).cost x) ≤
        (24 * isolationCoefficient 1073741824 (2048 * D) 20 / (1 - stageEnvelopeRatio)) *
          volumeScale p.b p.k p.W * rootEnvelope (CarrierBase.localResetCount x p.J p.S) := by
  rw [Fin.sum_univ_castSucc, pivotContinuation_exhausted_cost, mul_zero, add_zero]
  have hC : 0 ≤ isolationCoefficient 1073741824 (2048 * D) 20 * volumeScale p.b p.k p.W :=
    mul_nonneg (isolationCoefficient_nonneg _ _ _) (volumeScale_nonneg _ _ _)
  calc
    _ ≤ ∑ i : Fin (p.scaleDepth D),
        (boundedScalePreparation concreteFamily p D).prob x i.castSucc *
          (isolationCoefficient 1073741824 (2048 * D) 20 * volumeScale p.b p.k p.W *
            ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 4 : ℝ)) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (pivotContinuation_cost_cap p hJ hden D hD hk x i)
        ((boundedScalePreparation concreteFamily p D).prob_nonneg x i.castSucc))
    _ = (isolationCoefficient 1073741824 (2048 * D) 20 * volumeScale p.b p.k p.W) *
        (∑ i : Fin (p.scaleDepth D), (boundedScalePreparation concreteFamily p D).prob x i.castSucc *
          ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 4 : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (isolationCoefficient 1073741824 (2048 * D) 20 * volumeScale p.b p.k p.W) *
        (24 * rootEnvelope (CarrierBase.localResetCount x p.J p.S) / (1 - stageEnvelopeRatio)) :=
      mul_le_mul_of_nonneg_left (scale_stop_weight_sum concreteFamily p ha _ x) hC
    _ = _ := by ring

/-- The concrete scale-plus-fresh-pivot sampler has the desired all-input count
saving. Its only accuracy dependence is linear in the public `e+a`. -/
theorem pivotSampler_cost {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (hden : CarrierDensity p.b p.J p.S) (D : ℕ) (hD : 0 < D) (hk : 0 < p.k)
    (ha : 0 < p.a) (x : M2Word n) :
    (pivotSampler p hJ D).cost x ≤
      (scaleCoefficient concreteFamily p.C (2 * D) p.e p.a +
        24 * isolationCoefficient 1073741824 (2048 * D) 20 / (1 - stageEnvelopeRatio)) *
          volumeScale p.b p.k p.W * rootEnvelope (CarrierBase.localResetCount x p.J p.S) := by
  rw [pivotSampler, Preparation.bind_cost]
  have hs := boundedScalePreparation_cost_envelope concreteFamily p D hD ha x
  have hi := pivotContinuation_weighted_cost p hJ hden D hD hk ha x
  calc
    _ ≤ _ := add_le_add hs hi
    _ = _ := by ring

end MonoidProduct.FixedHeight.EligibleOneIsolation
