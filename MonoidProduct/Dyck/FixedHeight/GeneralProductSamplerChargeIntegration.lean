import MonoidProduct.Dyck.FixedHeight.GeneralProductSamplerPivot
import MonoidProduct.Dyck.FixedHeight.GeneralProductSamplerHull
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerFinishAverage

set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace MonoidProduct.FixedHeight.GeneralTerminal
open MonoidProduct.M2 CarrierBase CarrierThinning GeneralSamplerStage GeneralIsolation
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped MonoidProduct.ColoredInversion
open CarrierDetectorStage (volumeScale volumeScale_nonneg)
attribute [local instance] Classical.propDecidable Classical.decEq
variable {q G Δ n : ℕ}

/-- Public signed-hull verifier coefficient, linear in the lower product coefficient. -/
noncomputable def productHullCoefficient (G cap : ℕ) (D : LowerProductDual q) : ℝ :=
  eventValidityConstant D * (((G:ℝ)+1)*(1+(1073741824:ℝ)+3*(2048*cap)))

/-- The physical hull coefficient is nonnegative. -/
theorem productHullCoefficient_nonneg (G cap : ℕ) (D : LowerProductDual q) :
    0 ≤ productHullCoefficient G cap D := by
  unfold productHullCoefficient
  have := eventValidityConstant_pos D
  positivity

/-- Every supported fresh measured hull, including errors, has a quarter-power verifier cap. -/
theorem productFinish_supported_cap (hq : 0 < q) (D : LowerProductDual q)
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (M cap : ℕ)
    (hcap : 0 < cap) (hk : 0 < p.k) (x : Word n) (i : Fin (p.scaleDepth cap))
    (o : (stronger p i.val).Seed × Option (SourceHull n))
    (ho : 0 < (GeneralIsolation.preparation B F (stronger p i.val) hJ
      (GeneralFinder.finderRounds (Δ+2) q)).prob x o) :
    preparationCharge (pivotProductFinish hq (B q le_rfl) D M p (p.scaleDepth cap)
      (some (some ⟨i,o⟩))) x (finalValidityCost (B q le_rfl) D M) ≤
      productHullCoefficient G cap D * volumeScale p.b p.k p.W *
        ((2^i.val:ℕ):ℝ)^(-1/4:ℝ) := by
  rw [pivotProductFinish_hull_charge]
  have hcoef := (eventValidityConstant_pos D).le
  have hr := GeneralFinish.finderRoot_volumeScale (stronger p i.val) (2048*cap)
    (GeneralFinish.stronger_block_cap p cap hcap hk i)
  have hpow := mul_le_mul_of_nonneg_left (GeneralFinish.stronger_power_le p i.val)
    (mul_nonneg (productHullCoefficient_nonneg G cap D) (volumeScale_nonneg p.b p.k p.W))
  have hnorm : eventValidityConstant D * finderRoot p.J.length (allowance (stronger p i.val)) ≤
      productHullCoefficient G cap D * volumeScale p.b p.k p.W *
        ((2^i.val:ℕ):ℝ)^(-1/4:ℝ) := by
    apply (mul_le_mul_of_nonneg_left hr hcoef).trans
    convert hpow using 1 <;> simp only [productHullCoefficient,stronger,Parameters.k,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  cases he : o.2 with
  | none => positivity [productHullCoefficient_nonneg G cap D,volumeScale_nonneg p.b p.k p.W]
  | some e =>
    have hp := ho.trans_le (prob_le_relabel_prob _ Prod.snd x o)
    rw [he] at hp
    have hs := sampledProductHulls_span B F (stronger p i.val) hJ _ x e hp
    have hm : Real.sqrt (min p.J.length (allowance (stronger p i.val)) : ℝ) ≤
        finderRoot p.J.length (allowance (stronger p i.val)) := by
      rw [← Nat.cast_min]
      exact sqrt_min_le_finderRoot _ _
    exact (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt (by exact_mod_cast hs)).trans hm) hcoef).trans hnorm

/-- The initial tested label pays the native capped terminal and other scales pay their hull
verification cap, without conditioning on correctness or volume. -/
theorem productContinuation_finish_charge
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (hD : 0 < D) (hk : 0 < p.k)
    (H : GeneralTerminal.LowerProductDual q) (hq : 0 < q) (M : ℕ)
    (x : Word n) (i : Fin (p.scaleDepth D)) :
    prepExpectation (pivotContinuation B F p hJ (p.scaleDepth D) i.castSucc) x
      (fun h => preparationCharge (pivotProductFinish hq (B q le_rfl) H M p (p.scaleDepth D) h) x
        (finalValidityCost (B q le_rfl) H M)) ≤
      (if i.val = 0 then productTerminalChargeConstant (B q le_rfl) H M * Real.sqrt (n:ℝ) else 0) +
      productHullCoefficient G D H * volumeScale p.b p.k p.W *
        ((2^i.val:ℕ):ℝ)^(-1/4:ℝ) := by
  have hC := productHullCoefficient_nonneg G D H
  have hV := volumeScale_nonneg p.b p.k p.W
  by_cases hi : i.val = 0
  · simp only [pivotContinuation,Fin.val_castSucc,hi,ite_true,prepExpectation_pure,
      pivotProductFinish]
    have ht := productTerminal_charge hq (B q le_rfl) H M n x
    exact ht.trans (le_add_of_nonneg_right (by positivity))
  · simp only [pivotContinuation,Fin.val_castSucc,hi,ite_false,i.isLt,dite_true,
      prepExpectation_relabel,zero_add]
    exact prepExpectation_le_of_support _ x _ _
      (fun o ho => productFinish_supported_cap hq H B F p hJ M D hD hk x i o ho)

/-- Schedule exhaustion has no terminal or validity charge. -/
theorem productContinuation_finish_exhausted
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (D : ℕ)
    (H : GeneralTerminal.LowerProductDual q) (hq : 0 < q) (M : ℕ) (x : Word n) :
    prepExpectation (pivotContinuation B F p hJ (p.scaleDepth D) (Fin.last (p.scaleDepth D))) x
      (fun h => preparationCharge (pivotProductFinish hq (B q le_rfl) H M p (p.scaleDepth D) h) x
        (finalValidityCost (B q le_rfl) H M)) = 0 := by
  have hn : p.scaleDepth D ≠ 0 := by dsimp [GeneralSamplerStage.Parameters.scaleDepth]; omega
  simp only [pivotContinuation,Fin.val_last,hn,ite_false,lt_self_iff_false,dite_false,
    prepExpectation_pure,pivotProductFinish]
  change preparationCharge (Preparation.pure none) x _ = 0
  change 2*0 + prepExpectation (Preparation.pure none) x _ = 0
  rw [prepExpectation_pure]
  simp [finalValidityCost]

/-- Exact first-NO weight on the native capped-terminal charge. -/
theorem product_initial_weight (A : DetectorFamily q (4*G) (Δ+2))
    (p : Parameters G Δ n) (D : ℕ) (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (H : LowerProductDual q) (M : ℕ) (x : Word n) :
    (∑ i : Fin (p.scaleDepth D), (boundedScalePreparation A p D).prob x i.castSucc *
      (if i.val = 0 then productTerminalChargeConstant (B q le_rfl) H M * Real.sqrt (n:ℝ) else 0)) =
      (boundedScalePreparation A p D).prob x 0 * (productTerminalChargeConstant (B q le_rfl) H M * Real.sqrt (n:ℝ)) := by
  let i0 : Fin (p.scaleDepth D) := ⟨0,by dsimp [GeneralSamplerStage.Parameters.scaleDepth]; omega⟩
  rw [Finset.sum_eq_single i0]
  · rfl
  · intro i _ hi
    have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp only [ite_eq_right hi0,mul_zero]
  · simp

/-- All actual terminal and hull-verification work has a summable stopping-law
average plus exactly the original first-NO capped-terminal charge. -/
theorem productFinish_weighted_charge (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (hD : 0 < D) (hk : 0 < p.k)
    (ha : 0 < p.a) (H : GeneralTerminal.LowerProductDual q)
    (hq : 0 < q) (M : ℕ) (x : Word n) :
    prepExpectation (pivotSampler A B F p hJ D) x
      (fun h => preparationCharge (pivotProductFinish hq (B q le_rfl) H M p (p.scaleDepth D) h) x
        (finalValidityCost (B q le_rfl) H M)) ≤
      (boundedScalePreparation A p D).prob x 0 * (productTerminalChargeConstant (B q le_rfl) H M * Real.sqrt (n:ℝ)) +
      (24 * productHullCoefficient G D H / (1-stageEnvelopeRatio)) *
        volumeScale p.b p.k p.W * rootEnvelope (liftCount q p.J p.S x) := by
  rw [pivotSampler,prepExpectation_bind,Fin.sum_univ_castSucc,
    productContinuation_finish_exhausted,mul_zero,add_zero]
  have hC : 0 ≤ productHullCoefficient G D H * volumeScale p.b p.k p.W :=
    mul_nonneg (productHullCoefficient_nonneg _ _ _) (volumeScale_nonneg _ _ _)
  calc
    _ ≤ ∑ i : Fin (p.scaleDepth D), (boundedScalePreparation A p D).prob x i.castSucc *
        ((if i.val = 0 then productTerminalChargeConstant (B q le_rfl) H M * Real.sqrt (n:ℝ) else 0) +
          productHullCoefficient G D H * volumeScale p.b p.k p.W *
            ((2^i.val:ℕ):ℝ)^(-1/4:ℝ)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (productContinuation_finish_charge B F p hJ D hD hk H hq M x i) (Preparation.prob_nonneg _ _ _)
    _ = (boundedScalePreparation A p D).prob x 0 * (productTerminalChargeConstant (B q le_rfl) H M * Real.sqrt (n:ℝ)) +
        (productHullCoefficient G D H * volumeScale p.b p.k p.W) *
          (∑ i : Fin (p.scaleDepth D), (boundedScalePreparation A p D).prob x i.castSucc *
            ((2^i.val:ℕ):ℝ)^(-1/4:ℝ)) := by
      simp only [mul_add,Finset.sum_add_distrib,product_initial_weight]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      have hs := mul_le_mul_of_nonneg_left (GeneralFinish.scale_stop_weight_sum A p ha (p.scaleDepth D) x) hC
      convert add_le_add_left hs ((boundedScalePreparation A p D).prob x 0 * (productTerminalChargeConstant (B q le_rfl) H M * Real.sqrt (n:ℝ))) using 1 <;> simp only [boundedScalePreparation] <;> ring


/-- All product queries and exact final verification retain the actual first-NO terminal weight. -/
theorem pivotProductSampler_charge_separated (hq : 0 < q) (H : LowerProductDual q)
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (M cap : ℕ)
    (hc : 0 < cap) (hk : 0 < p.k) (ha : 0 < p.a) (x : Word n) :
    preparationCharge (pivotProductSampler hq H A B F M p hJ cap) x
      (finalValidityCost (B q le_rfl) H M) ≤
      2*(pivotSampler A B F p hJ cap).cost x +
      (boundedScalePreparation A p cap).prob x 0 *
        (productTerminalChargeConstant (B q le_rfl) H M * Real.sqrt (n:ℝ)) +
      (24*productHullCoefficient G cap H/(1-stageEnvelopeRatio))*
        volumeScale p.b p.k p.W * rootEnvelope (liftCount q p.J p.S x) := by
  rw [pivotProductSampler_charge]
  have hf := productFinish_weighted_charge A B F p hJ cap hc hk ha H hq M x
  change _ ≤ _ at hf
  change 2*_ + prepExpectation _ x _ ≤ _
  linarith

/-- The actual first factor-one NO probability has a uniform shifted count envelope,
including zero sources and all erroneous early stops. -/
theorem product_first_probability_envelope (A : DetectorFamily q (4*G) (Δ+2))
    (p : Parameters G Δ n) (ha : 0 < p.a) (cap : ℕ) (x : Word n) :
    (boundedScalePreparation A p cap).prob x 0 ≤
      24*rootEnvelope (liftCount q p.J p.S x) := by
  let i : Fin (p.scaleDepth cap) := ⟨0,by dsimp [Parameters.scaleDepth]; omega⟩
  have h := GeneralFinish.scale_stop_weight A p ha (p.scaleDepth cap) x i
  have hi : i.castSucc = 0 := Fin.ext rfl
  simpa only [boundedScalePreparation,hi,i,Fin.val_mk,pow_zero,Nat.cast_one,Real.one_rpow,mul_one] using h

/-- The finish ledger alone has a true count envelope on every input. The public
terminal cap is fixed, and all coefficient dependence on lower products is linear. -/
theorem productFinish_count_envelope (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (cap : ℕ) (hc : 0 < cap)
    (hk : 0 < p.k) (ha : 0 < p.a) (H : LowerProductDual q)
    (hq : 0 < q) (M : ℕ) (ε : ℝ) (hε : ε ≤ 1/8) (x : Word n) :
    prepExpectation (pivotSampler A B F p hJ cap) x
      (fun h => preparationCharge (pivotProductFinish hq (B q le_rfl) H M p (p.scaleDepth cap) h) x
        (finalValidityCost (B q le_rfl) H M)) ≤
      (24*productTerminalChargeConstant (B q le_rfl) H M*Real.sqrt (n:ℝ) +
        (24*productHullCoefficient G cap H/(1-stageEnvelopeRatio))*volumeScale p.b p.k p.W)*
        countEnvelope ε (liftCount q p.J p.S x) := by
  have hf := productFinish_weighted_charge A B F p hJ cap hc hk ha H hq M x
  have ht : 0 ≤ productTerminalChargeConstant (B q le_rfl) H M := by
    unfold productTerminalChargeConstant boundedTerminalPreparationConstant
    positivity [boundedTerminalConstant_nonneg (B q le_rfl) H M]
  have hp := mul_le_mul_of_nonneg_right (product_first_probability_envelope A p ha cap x)
    (mul_nonneg ht (Real.sqrt_nonneg (n:ℝ)))
  have he : rootEnvelope (liftCount q p.J p.S x) ≤ countEnvelope ε (liftCount q p.J p.S x) := by
    unfold rootEnvelope countEnvelope
    apply Real.rpow_le_rpow_of_exponent_le (by have := Nat.cast_nonneg (α:=ℝ) (liftCount q p.J p.S x); linarith)
    linarith
  have hR : 0 ≤ 24*productHullCoefficient G cap H/(1-stageEnvelopeRatio) := by
    have := stageEnvelopeRatio_mem.2
    positivity [productHullCoefficient_nonneg G cap H]
  have hm := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 24*productTerminalChargeConstant (B q le_rfl) H M*Real.sqrt (n:ℝ) +
      (24*productHullCoefficient G cap H/(1-stageEnvelopeRatio))*volumeScale p.b p.k p.W by
      positivity [volumeScale_nonneg p.b p.k p.W])
  nlinarith

end MonoidProduct.FixedHeight.GeneralTerminal
