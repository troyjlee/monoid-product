import MonoidProduct.Dyck.FixedHeight.EligibleOneSamplerProbabilityLift
import MonoidProduct.Dyck.FixedHeight.EventOneSuccessorCharge
import MonoidProduct.Dyck.FixedHeight.EligibleOneEmptyInterface

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Shared total validity and all-path continuation charges for the actual E₂ sampler -/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open MonoidProduct.M2 CarrierBase CarrierThinning MonoidProduct.ColoredInversion
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped CarrierDetectorStage
attribute [local instance] Classical.propDecidable

/-- The same original-carrier verifier is used for every sampled mask and branch. -/
noncomputable def finalValidityCost {n : ℕ} (K : ℝ) (b : ℕ) (J : Window) (S : PublicMask)
    (x : M2Word n) (o : EligibleLiftOutput n) : ℝ :=
  if o = .empty then emptyOneValidityCost K b J S x
  else eventOneSuccessorValidityCharge J o

/-- Every actual final validity charge is nonnegative. -/
theorem finalValidityCost_nonneg {n : ℕ} {K : ℝ} (hK : 0 ≤ K) (b : ℕ) (J : Window)
    (S : PublicMask) (x : M2Word n) (o : EligibleLiftOutput n) :
    0 ≤ finalValidityCost K b J S x o := by
  unfold finalValidityCost
  split_ifs
  · exact emptyOneValidityCost_nonneg hK b J S x
  · exact mul_nonneg liftOneValidityConstant_pos.le (Real.sqrt_nonneg _)

/-- Actual total original-input PSD validity factors for every final label, with
one asymmetric EMPTY factor and the same physical nonempty factors in every branch. -/
theorem exists_finalValidityGrams : ∃ K : ℝ, 1 ≤ K ∧
    ∀ (n b : ℕ) (J : Window) (S : PublicMask), J.hi ≤ n → CarrierBase.EligibleDensity b J S →
      ∃ V : EligibleLiftOutput n →
        Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ,
        (∀ o, (V o).PosSemidef) ∧
        (∀ o x y, gramROn id (V o) x y =
          if liftValidity 1 J S o x = liftValidity 1 J S o y then 0 else 1) ∧
        ∀ o side x, gramCostOn (V o) side x ≤ finalValidityCost K b J S x o := by
  obtain ⟨K,hK,h⟩ := exists_emptyOneVerifier
  refine ⟨K,hK,?_⟩
  intro n b J S hn hD
  obtain ⟨G,hG,hR,hcost⟩ := h n b J S hn hD
  have hv (o : EligibleLiftOutput n) : ∃ V :
      Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ,
      V.PosSemidef ∧
      (∀ x y, gramROn id V x y =
        if liftValidity 1 J S o x = liftValidity 1 J S o y then 0 else 1) ∧
      ∀ side x, gramCostOn V side x ≤ finalValidityCost K b J S x o := by
    by_cases ho : o = .empty
    · subst o
      exact ⟨G,hG,hR,by simpa only [finalValidityCost,ite_true] using hcost⟩
    · obtain ⟨V,hV,hVR,hVC⟩ := exists_liftOneNonemptyValidityGram J S hn o ho
      exact ⟨V,hV,hVR,by simpa only [finalValidityCost,ite_eq_right ho,
        eventOneSuccessorValidityCharge] using hVC⟩
  choose V hV hVR hVC using hv
  exact ⟨V,hV,hVR,hVC⟩

/-- The charge of a deterministic zero-query branch is exactly its final validity load. -/
theorem preparationCharge_pure {n : ℕ} (o : EligibleLiftOutput n) (x : M2Word n)
    (cost : EligibleLiftOutput n → ℝ) :
    preparationCharge (Preparation.pure o) x cost = cost o := by
  change 2 * 0 + prepExpectation (Preparation.pure o) x cost = cost o
  rw [prepExpectation_pure]
  ring

/-- The initial EMPTY history incurs its original-carrier load and no further queries. -/
theorem finishHistory_empty_charge {n : ℕ} (p : Parameters n) (N : ℕ)
    (K : ℝ) (x : M2Word n) :
    preparationCharge (finishHistory p N (some none)) x
      (finalValidityCost K p.b p.J p.S x) = emptyOneValidityCost K p.b p.J p.S x := by
  rw [finishHistory,preparationCharge_pure]
  simp only [finalValidityCost,ite_true]

/-- Exhaustion contributes neither queries nor a validity charge. -/
theorem finishHistory_fail_charge {n : ℕ} (p : Parameters n) (N : ℕ)
    (K : ℝ) (x : M2Word n) :
    preparationCharge (finishHistory p N none) x (finalValidityCost K p.b p.J p.S x) = 0 := by
  rw [finishHistory,preparationCharge_pure]
  simp [finalValidityCost,eventOneSuccessorValidityCharge,eventOneOutputSpan]

/-- Public successor-plus-verification coefficient at the sampler's fixed accuracy. -/
noncomputable def successorCoefficient (D : ℕ) : ℝ :=
  (64 * cappedFinderLocalConstant 1 * (20+32) + liftOneValidityConstant) *
    (16 * (1 + (1073741824 : ℝ) + 3 * (2048 * D)))

/-- The public successor coefficient is nonnegative. -/
theorem successorCoefficient_nonneg (D : ℕ) : 0 ≤ successorCoefficient D := by
  have := cappedFinderLocalConstant_nonneg (C := 1) (by norm_num)
  have := liftOneValidityConstant_pos
  unfold successorCoefficient
  positivity

/-- Every real isolated history, including erroneous source labels, has the
same reciprocal-quarter-power successor and validity cap. -/
theorem finishHistory_charge_cap {n : ℕ} (p : Parameters n) (D : ℕ) (hD : 0 < D)
    (hk : 0 < p.k) (K : ℝ) (x : M2Word n) (i : Fin (p.scaleDepth D))
    (o : (stronger p i.val).Seed × EligibleLabel n) :
    preparationCharge (finishHistory p (p.scaleDepth D) (some (some ⟨i,o⟩))) x
      (finalValidityCost K p.b p.J p.S x) ≤
      successorCoefficient D * volumeScale p.b p.k p.W *
        ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 4 : ℝ) := by
  have hC := successorCoefficient_nonneg D
  have hV := volumeScale_nonneg p.b p.k p.W
  rcases o with ⟨σ,v⟩
  cases v with
  | pair a b sign =>
      change preparationCharge (eventOneSuccessor p.J _ p.hi_le _ 20 (a,b,sign)) x _ ≤ _
      have h := eventOneSuccessor_charge_of_nonempty p.J ((stronger p i.val).selected σ)
        p.hi_le (allowance (stronger p i.val)) 20 (a,b,sign) x
        (finalValidityCost K p.b p.J p.S x)
        (fun o ho => by simp only [finalValidityCost,ite_eq_right ho,le_refl])
      have hroot := finderRoot_volumeScale (stronger p i.val) (2048 * D)
        (stronger_block_cap p D hD hk i)
      have hcoeff : 0 ≤ 64 * cappedFinderLocalConstant 1 * ((20 : ℝ)+32) +
          liftOneValidityConstant := by
        have := cappedFinderLocalConstant_nonneg (C := 1) (by norm_num)
        have := liftOneValidityConstant_pos
        positivity
      apply h.trans
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left hroot hcoeff
        _ ≤ successorCoefficient D * volumeScale p.b p.k p.W *
            ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 4 : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left (stronger_power_le p i.val) (mul_nonneg hC hV)
          convert hm using 1 <;>
            simp only [successorCoefficient,stronger,Parameters.k,Nat.cast_mul,Nat.cast_ofNat] <;>
            ring
  | split a b =>
      rw [finishHistory,preparationCharge_pure]
      simp only [finalValidityCost,
        eventOneSuccessorValidityCharge,eventOneOutputSpan,Nat.cast_zero,Real.sqrt_zero,mul_zero]
      positivity
  | zero =>
      rw [finishHistory,preparationCharge_pure]
      simp only [finalValidityCost,
        eventOneSuccessorValidityCharge,eventOneOutputSpan,Nat.cast_zero,Real.sqrt_zero,mul_zero]
      positivity
  | fail =>
      rw [finishHistory,preparationCharge_pure]
      simp only [finalValidityCost,
        eventOneSuccessorValidityCharge,eventOneOutputSpan,Nat.cast_zero,Real.sqrt_zero,mul_zero]
      positivity

end MonoidProduct.FixedHeight.EligibleOneIsolation
