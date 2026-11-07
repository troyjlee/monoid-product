import MonoidProduct.Dyck.FixedHeight.EligibleOneSamplerCharge

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual stopping-law average of all successor and final-verification work -/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open MonoidProduct.M2 CarrierBase CarrierThinning MonoidProduct.ColoredInversion
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped CarrierDetectorStage
attribute [local instance] Classical.propDecidable

/-- The initial stopping label alone pays EMPTY; every other tested scale pays
the all-path successor cap, even if the chosen scale or source is incorrect. -/
theorem pivotContinuation_finish_charge {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (hD : 0 < D) (hk : 0 < p.k)
    (K : ℝ) (x : M2Word n) (i : Fin (p.scaleDepth D)) :
    prepExpectation (pivotContinuation p hJ (p.scaleDepth D) i.castSucc) x
      (fun h => preparationCharge (finishHistory p (p.scaleDepth D) h) x
        (finalValidityCost K p.b p.J p.S x)) ≤
      (if i.val = 0 then emptyOneValidityCost K p.b p.J p.S x else 0) +
      successorCoefficient D * volumeScale p.b p.k p.W *
        ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 4 : ℝ) := by
  have hC := successorCoefficient_nonneg D
  have hV := volumeScale_nonneg p.b p.k p.W
  by_cases hi : i.val = 0
  · simp only [pivotContinuation,Fin.val_castSucc,hi,ite_true,
      prepExpectation_pure,finishHistory_empty_charge]
    exact le_add_of_nonneg_right (by positivity)
  · simp only [pivotContinuation,Fin.val_castSucc,hi,ite_false,i.isLt,dite_true,
      prepExpectation_relabel,zero_add]
    exact prepExpectation_le_of_support _ x _ _
      (fun o _ => finishHistory_charge_cap p D hD hk K x i o)

/-- Exhausting the finite public schedule contributes no final continuation charge. -/
theorem pivotContinuation_finish_exhausted {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (K : ℝ) (x : M2Word n) :
    prepExpectation (pivotContinuation p hJ (p.scaleDepth D) (Fin.last (p.scaleDepth D))) x
      (fun h => preparationCharge (finishHistory p (p.scaleDepth D) h) x
        (finalValidityCost K p.b p.J p.S x)) = 0 := by
  have hn : p.scaleDepth D ≠ 0 := by dsimp [Parameters.scaleDepth]; omega
  simp only [pivotContinuation,Fin.val_last,hn,ite_false,lt_self_iff_false,dite_false,
    prepExpectation_pure,finishHistory_fail_charge]

/-- The real first-NO probability multiplies the EMPTY load exactly, with no
renormalization or promise conditioning. -/
theorem initial_empty_weight {n : ℕ} (p : Parameters n) (D : ℕ) (K : ℝ) (x : M2Word n) :
    (∑ i : Fin (p.scaleDepth D), (boundedScalePreparation concreteFamily p D).prob x i.castSucc *
      (if i.val = 0 then emptyOneValidityCost K p.b p.J p.S x else 0)) =
      (boundedScalePreparation concreteFamily p D).prob x 0 *
        emptyOneValidityCost K p.b p.J p.S x := by
  let i0 : Fin (p.scaleDepth D) := ⟨0,by dsimp [Parameters.scaleDepth]; omega⟩
  rw [Finset.sum_eq_single i0]
  · rfl
  · intro i _ hi
    have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp only [ite_eq_right hi0,mul_zero]
  · simp

/-- All physical successor and final-verification work is averaged with the
actual scale stopping law, including every erroneous history. -/
theorem finishHistory_weighted_charge {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (hD : 0 < D) (hk : 0 < p.k)
    (ha : 0 < p.a) (K : ℝ) (x : M2Word n) :
    prepExpectation (pivotSampler p hJ D) x
      (fun h => preparationCharge (finishHistory p (p.scaleDepth D) h) x
        (finalValidityCost K p.b p.J p.S x)) ≤
      (boundedScalePreparation concreteFamily p D).prob x 0 *
        emptyOneValidityCost K p.b p.J p.S x +
      (24 * successorCoefficient D / (1-stageEnvelopeRatio)) *
        volumeScale p.b p.k p.W * rootEnvelope (CarrierBase.localResetCount x p.J p.S) := by
  rw [pivotSampler,prepExpectation_bind,Fin.sum_univ_castSucc,
    pivotContinuation_finish_exhausted,mul_zero,add_zero]
  have hC : 0 ≤ successorCoefficient D * volumeScale p.b p.k p.W :=
    mul_nonneg (successorCoefficient_nonneg _) (volumeScale_nonneg _ _ _)
  calc
    _ ≤ ∑ i : Fin (p.scaleDepth D),
        (boundedScalePreparation concreteFamily p D).prob x i.castSucc *
          ((if i.val = 0 then emptyOneValidityCost K p.b p.J p.S x else 0) +
            successorCoefficient D * volumeScale p.b p.k p.W *
              ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 4 : ℝ)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (pivotContinuation_finish_charge p hJ D hD hk K x i)
        (Preparation.prob_nonneg _ _ _)
    _ = (boundedScalePreparation concreteFamily p D).prob x 0 *
        emptyOneValidityCost K p.b p.J p.S x +
        (successorCoefficient D * volumeScale p.b p.k p.W) *
          (∑ i : Fin (p.scaleDepth D), (boundedScalePreparation concreteFamily p D).prob x
            i.castSucc * ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 4 : ℝ)) := by
      simp only [mul_add,Finset.sum_add_distrib,initial_empty_weight]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (scale_stop_weight_sum concreteFamily p ha _ x) hC)
    _ = _ := by ring

/-- One explicit public coefficient for both the first-stage query work and
all source/successor work; its accuracy dependence is only through the scale term. -/
noncomputable def samplerCoefficient (C D e a : ℕ) : ℝ :=
  2 * scaleCoefficient concreteFamily C (2*D) e a +
    48 * isolationCoefficient 1073741824 (2048*D) 20 / (1-stageEnvelopeRatio) +
    24 * successorCoefficient D / (1-stageEnvelopeRatio)

/-- The full raw sampler coefficient is nonnegative. -/
theorem samplerCoefficient_nonneg (C D e a : ℕ) : 0 ≤ samplerCoefficient C D e a := by
  have := scaleCoefficient_nonneg concreteFamily C (2*D) e a
  have := isolationCoefficient_nonneg 1073741824 (2048*D) 20
  have := successorCoefficient_nonneg D
  have := stageEnvelopeRatio_mem.2
  unfold samplerCoefficient
  positivity

/-- The complete actual sampler charge has the uniform source-count envelope
plus exactly the original EMPTY branch's probability-weighted inputwise load. -/
theorem sampler_charge_separated {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (hden : CarrierDensity p.b p.J p.S) (D : ℕ) (hD : 0 < D) (hk : 0 < p.k)
    (ha : 0 < p.a) (K : ℝ) (x : M2Word n) :
    preparationCharge (sampler p hJ D) x (finalValidityCost K p.b p.J p.S x) ≤
      samplerCoefficient p.C D p.e p.a * volumeScale p.b p.k p.W *
        rootEnvelope (CarrierBase.localResetCount x p.J p.S) +
      (boundedScalePreparation concreteFamily p D).prob x 0 *
        emptyOneValidityCost K p.b p.J p.S x := by
  rw [sampler,preparationCharge_bind]
  have hc := pivotSampler_cost p hJ hden D hD hk ha x
  have hf := finishHistory_weighted_charge p hJ D hD hk ha K x
  change _ ≤ _ at hf
  change 2 * _ + prepExpectation _ x _ ≤ _
  calc
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num)) hf
    _ = _ := by unfold samplerCoefficient; ring

end MonoidProduct.FixedHeight.EligibleOneIsolation
