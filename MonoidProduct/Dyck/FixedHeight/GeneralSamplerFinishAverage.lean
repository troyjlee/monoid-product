import MonoidProduct.Dyck.FixedHeight.GeneralSamplerFinishScaleCharge

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual stopping-law average of all successor and verification work -/
namespace MonoidProduct.FixedHeight.GeneralFinish
open MonoidProduct.M2 CarrierBase CarrierThinning GeneralSamplerStage GeneralIsolation
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped MonoidProduct.ColoredInversion
open CarrierDetectorStage (volumeScale volumeScale_nonneg)
attribute [local instance] Classical.propDecidable Classical.decEq
variable {q G Δ n : ℕ}

/-- A pure continuation incurs only its exact final-label verification load. -/
theorem preparationCharge_pure (o : EligibleLiftOutput n) (x : Word n)
    (cost : EligibleLiftOutput n → ℝ) :
    preparationCharge (Preparation.pure o) x cost = cost o := by
  change 2 * 0 + prepExpectation (Preparation.pure o) x cost = cost o
  rw [prepExpectation_pure]
  ring

/-- Initial EMPTY pays exactly the original same-family load. -/
theorem finishHistory_empty_charge (B : NativeBlockFamily q) (p : Parameters G Δ n)
    (N : ℕ) (H : GeneralTerminal.LowerProductDual q)
    (E : EligibleLiftFamily n q p.J p.S) (x : Word n) :
    preparationCharge (finishHistory B p N (some none)) x (finalValidityCost H E x) = 2 * E.load x := by
  rw [finishHistory,preparationCharge_pure]
  simp only [finalValidityCost,ite_true]

/-- Exhaustion contributes neither queries nor final verification work. -/
theorem finishHistory_fail_charge (B : NativeBlockFamily q) (p : Parameters G Δ n)
    (N : ℕ) (H : GeneralTerminal.LowerProductDual q)
    (E : EligibleLiftFamily n q p.J p.S) (x : Word n) :
    preparationCharge (finishHistory B p N none) x (finalValidityCost H E x) = 0 := by
  rw [finishHistory,preparationCharge_pure]
  simp [finalValidityCost,eventOneOutputSpan]

/-- Explicit successor-plus-verifier coefficient, linear in lower full-product cost. -/
noncomputable def successorCoefficient (G D : ℕ) (B : NativeBlockFamily q)
    (H : GeneralTerminal.LowerProductDual q) : ℝ :=
  (72 * generalEventSearchConstant B + generalLiftValidityConstant H) *
    (((G:ℝ)+1) * (1 + (1073741824:ℝ) + 3 * (2048 * D)))

/-- The public successor coefficient is nonnegative. -/
theorem successorCoefficient_nonneg (G D : ℕ) (B : NativeBlockFamily q)
    (H : GeneralTerminal.LowerProductDual q) : 0 ≤ successorCoefficient G D B H := by
  have := generalEventSearchConstant_pos B
  have := generalLiftValidityConstant_pos H
  unfold successorCoefficient
  positivity

/-- Every real isolated history, including wrong sources, has the public inverse
quarter-power cap for successor work and the original total validity ledger. -/
theorem finishHistory_charge_cap (B : NativeBlockFamily q) (p : Parameters G Δ n)
    (D : ℕ) (hD : 0 < D) (hk : 0 < p.k) (H : GeneralTerminal.LowerProductDual q)
    (E : EligibleLiftFamily n q p.J p.S) (x : Word n) (i : Fin (p.scaleDepth D))
    (o : (stronger p i.val).Seed × Option (SourceHull n)) :
    preparationCharge (finishHistory B p (p.scaleDepth D) (some (some ⟨i,o⟩))) x
      (finalValidityCost H E x) ≤
      successorCoefficient G D B H * volumeScale p.b p.k p.W *
        ((2^i.val:ℕ):ℝ)^(-1/4:ℝ) := by
  have hc := finishPivot_charge B (stronger p i.val) H E x o
  have hr := finderRoot_volumeScale (stronger p i.val) (2048*D) (stronger_block_cap p D hD hk i)
  have hcoeff : 0 ≤ 72 * generalEventSearchConstant B + generalLiftValidityConstant H := by
    have := generalEventSearchConstant_pos B
    have := generalLiftValidityConstant_pos H
    positivity
  have hroot := mul_le_mul_of_nonneg_left hr hcoeff
  have hpow := mul_le_mul_of_nonneg_left (stronger_power_le p i.val)
    (mul_nonneg (successorCoefficient_nonneg G D B H) (volumeScale_nonneg p.b p.k p.W))
  apply hc.trans
  apply hroot.trans
  convert hpow using 1 <;> simp only [successorCoefficient,stronger,GeneralSamplerStage.Parameters.k,Nat.cast_mul,Nat.cast_ofNat] <;> ring

/-- The initial tested label pays EMPTY and other scales pay their actual
successor cap, without conditioning on correctness or volume. -/
theorem pivotContinuation_finish_charge
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (hD : 0 < D) (hk : 0 < p.k)
    (H : GeneralTerminal.LowerProductDual q) (E : EligibleLiftFamily n q p.J p.S)
    (x : Word n) (i : Fin (p.scaleDepth D)) :
    prepExpectation (pivotContinuation B F p hJ (p.scaleDepth D) i.castSucc) x
      (fun h => preparationCharge (finishHistory (B q le_rfl) p (p.scaleDepth D) h) x
        (finalValidityCost H E x)) ≤
      (if i.val = 0 then 2 * E.load x else 0) +
      successorCoefficient G D (B q le_rfl) H * volumeScale p.b p.k p.W *
        ((2^i.val:ℕ):ℝ)^(-1/4:ℝ) := by
  have hC := successorCoefficient_nonneg G D (B q le_rfl) H
  have hV := volumeScale_nonneg p.b p.k p.W
  by_cases hi : i.val = 0
  · simp only [pivotContinuation,Fin.val_castSucc,hi,ite_true,prepExpectation_pure,
      finishHistory_empty_charge]
    exact le_add_of_nonneg_right (by positivity)
  · simp only [pivotContinuation,Fin.val_castSucc,hi,ite_false,i.isLt,dite_true,
      prepExpectation_relabel,zero_add]
    exact prepExpectation_le_of_support _ x _ _
      (fun o _ => finishHistory_charge_cap (B q le_rfl) p D hD hk H E x i o)

/-- Schedule exhaustion has no successor or validity charge. -/
theorem pivotContinuation_finish_exhausted
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (D : ℕ)
    (H : GeneralTerminal.LowerProductDual q) (E : EligibleLiftFamily n q p.J p.S) (x : Word n) :
    prepExpectation (pivotContinuation B F p hJ (p.scaleDepth D) (Fin.last (p.scaleDepth D))) x
      (fun h => preparationCharge (finishHistory (B q le_rfl) p (p.scaleDepth D) h) x
        (finalValidityCost H E x)) = 0 := by
  have hn : p.scaleDepth D ≠ 0 := by dsimp [GeneralSamplerStage.Parameters.scaleDepth]; omega
  simp only [pivotContinuation,Fin.val_last,hn,ite_false,lt_self_iff_false,dite_false,
    prepExpectation_pure,finishHistory_fail_charge]

/-- Exact first-NO weight on the original inputwise EMPTY validity load. -/
theorem initial_empty_weight (A : DetectorFamily q (4*G) (Δ+2))
    (p : Parameters G Δ n) (D : ℕ) (E : EligibleLiftFamily n q p.J p.S) (x : Word n) :
    (∑ i : Fin (p.scaleDepth D), (boundedScalePreparation A p D).prob x i.castSucc *
      (if i.val = 0 then 2 * E.load x else 0)) =
      (boundedScalePreparation A p D).prob x 0 * (2 * E.load x) := by
  let i0 : Fin (p.scaleDepth D) := ⟨0,by dsimp [GeneralSamplerStage.Parameters.scaleDepth]; omega⟩
  rw [Finset.sum_eq_single i0]
  · rfl
  · intro i _ hi
    have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp only [ite_eq_right hi0,mul_zero]
  · simp

/-- All actual successor and final-verification work has a summable stopping-law
average plus exactly the original first-NO inputwise EMPTY charge. -/
theorem finishHistory_weighted_charge (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (hD : 0 < D) (hk : 0 < p.k)
    (ha : 0 < p.a) (H : GeneralTerminal.LowerProductDual q)
    (E : EligibleLiftFamily n q p.J p.S) (x : Word n) :
    prepExpectation (pivotSampler A B F p hJ D) x
      (fun h => preparationCharge (finishHistory (B q le_rfl) p (p.scaleDepth D) h) x
        (finalValidityCost H E x)) ≤
      (boundedScalePreparation A p D).prob x 0 * (2 * E.load x) +
      (24 * successorCoefficient G D (B q le_rfl) H / (1-stageEnvelopeRatio)) *
        volumeScale p.b p.k p.W * rootEnvelope (liftCount q p.J p.S x) := by
  rw [pivotSampler,prepExpectation_bind,Fin.sum_univ_castSucc,
    pivotContinuation_finish_exhausted,mul_zero,add_zero]
  have hC : 0 ≤ successorCoefficient G D (B q le_rfl) H * volumeScale p.b p.k p.W :=
    mul_nonneg (successorCoefficient_nonneg _ _ _ _) (volumeScale_nonneg _ _ _)
  calc
    _ ≤ ∑ i : Fin (p.scaleDepth D), (boundedScalePreparation A p D).prob x i.castSucc *
        ((if i.val = 0 then 2 * E.load x else 0) +
          successorCoefficient G D (B q le_rfl) H * volumeScale p.b p.k p.W *
            ((2^i.val:ℕ):ℝ)^(-1/4:ℝ)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (pivotContinuation_finish_charge B F p hJ D hD hk H E x i) (Preparation.prob_nonneg _ _ _)
    _ = (boundedScalePreparation A p D).prob x 0 * (2 * E.load x) +
        (successorCoefficient G D (B q le_rfl) H * volumeScale p.b p.k p.W) *
          (∑ i : Fin (p.scaleDepth D), (boundedScalePreparation A p D).prob x i.castSucc *
            ((2^i.val:ℕ):ℝ)^(-1/4:ℝ)) := by
      simp only [mul_add,Finset.sum_add_distrib,initial_empty_weight]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      have hs := mul_le_mul_of_nonneg_left (scale_stop_weight_sum A p ha (p.scaleDepth D) x) hC
      convert add_le_add_left hs ((boundedScalePreparation A p D).prob x 0 * (2 * E.load x)) using 1 <;> simp only [boundedScalePreparation] <;> ring

/-- Exact raw sampler charge integration, keeping the actual pivot-query cost
separate from the proved stopping-law successor and original EMPTY ledger. -/
theorem sampler_charge_separated (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (hD : 0 < D) (hk : 0 < p.k)
    (ha : 0 < p.a) (H : GeneralTerminal.LowerProductDual q)
    (E : EligibleLiftFamily n q p.J p.S) (x : Word n) :
    preparationCharge (sampler A B F p hJ D) x (generalSamplerValidityCost E H x) ≤
      2 * (pivotSampler A B F p hJ D).cost x +
      (24 * successorCoefficient G D (B q le_rfl) H / (1-stageEnvelopeRatio)) *
        volumeScale p.b p.k p.W * rootEnvelope (liftCount q p.J p.S x) +
      (boundedScalePreparation A p D).prob x 0 * (2 * E.load x) := by
  change preparationCharge _ x (finalValidityCost H E x) ≤ _
  rw [sampler,preparationCharge_bind]
  have hf := finishHistory_weighted_charge A B F p hJ D hD hk ha H E x
  change _ ≤ _ at hf
  change 2 * _ + prepExpectation _ x _ ≤ _
  linarith

end MonoidProduct.FixedHeight.GeneralFinish
