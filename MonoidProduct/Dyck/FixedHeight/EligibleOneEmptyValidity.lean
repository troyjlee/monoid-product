import MonoidProduct.Dyck.FixedHeight.EligibleBaseDetectorEvents
import MonoidProduct.Dyck.FixedHeight.EligibleLiftMeasured
import MonoidProduct.Stock.PreparationOutput

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Original-carrier EMPTY validity with inputwise asymmetric loads

The same original E1 family verifies EMPTY in every sparse and dense branch.
A false EMPTY on a positive source retains its multiplicity saving; it is not
charged the worst negative-input load or a dense-carrier substitute.
-/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Stock.PreparationOutput
open scoped Matrix

/-- EMPTY is the complement of eligible source existence on the original carrier. -/
theorem emptyOneValidity_eq_not {n : ℕ} (J : Window) (S : PublicMask) (x : M2Word n) :
    liftValidity 1 J S .empty x = !(CarrierBase.eligiblePredicate J S x) := by
  simp only [liftValidity, EligibleLiftOutput.Valid, eventCount_one,
    CarrierBase.eligiblePredicate, CarrierBase.localResetCount]
  change decide (eligibleResetCount (extendWord x) J S.starts = 0) =
    !decide (0 < eligibleResetCount (extendWord x) J S.starts)
  by_cases h : eligibleResetCount (extendWord x) J S.starts = 0
  · simp [h]
  · simp [h, Nat.pos_of_ne_zero h]

/-- A one-family eligible witness has symmetric filtered cross-input products. -/
theorem CarrierBase.EligibleFamily.filtered_symm {n : ℕ} {J : Window} {S : PublicMask}
    (F : CarrierBase.EligibleFamily n J S) (x y : M2Word n) :
    filteredSum F.vec F.vec x y = filteredSum F.vec F.vec y x := by
  unfold filteredSum
  apply Finset.sum_congr rfl
  intro i _
  simp only [eq_comm, mul_comm]

/-- One physical eligible family gives total EMPTY mismatch factors, preserving
its inputwise load up to exactly a factor two. -/
noncomputable def emptyOneValidityGram {n : ℕ} {J : Window} {S : PublicMask}
    (F : CarrierBase.EligibleFamily n J S) :
    Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ :=
  F.gram ⊙ outputMask (CarrierBase.eligiblePredicate J S)

/-- EMPTY validity factors are positive semidefinite finite physical-query Grams. -/
theorem emptyOneValidityGram_psd {n : ℕ} {J : Window} {S : PublicMask}
    (F : CarrierBase.EligibleFamily n J S) : (emptyOneValidityGram F).PosSemidef :=
  F.gram_posSemidef.hadamard (outputMask_posSemidef _)

/-- Exact total Boolean validity difference, including all same-output inputs. -/
theorem emptyOneValidityGram_factor {n : ℕ} {J : Window} {S : PublicMask}
    (F : CarrierBase.EligibleFamily n J S) (hF : F.Feasible) (x y : M2Word n) :
    gramROn id (emptyOneValidityGram F) x y =
      if liftValidity 1 J S .empty x = liftValidity 1 J S .empty y then 0 else 1 := by
  rw [emptyOneValidityGram, gramROn_outputMask, F.gramROn,
    emptyOneValidity_eq_not, emptyOneValidity_eq_not]
  by_cases h : CarrierBase.eligiblePredicate J S x = CarrierBase.eligiblePredicate J S y
  · simp only [h, ite_true, mul_zero]
  · have hc : filteredSum F.vec F.vec x y = 1 := by
      cases hx : CarrierBase.eligiblePredicate J S x <;>
        cases hy : CarrierBase.eligiblePredicate J S y
      · exact False.elim (h (hx.trans hy.symm))
      · rw [F.filtered_symm]
        exact hF y x hy hx
      · exact hF x y hx hy
      · exact False.elim (h (hx.trans hy.symm))
    simp [h, hc]

/-- Both sides preserve twice the original inputwise eligible-family load. -/
theorem emptyOneValidityGram_load {n : ℕ} {J : Window} {S : PublicMask}
    (F : CarrierBase.EligibleFamily n J S) (side : Bool) (x : M2Word n) :
    gramCostOn (emptyOneValidityGram F) side x = 2 * F.load x := by
  rw [emptyOneValidityGram, gramCostOn_outputMask, F.gramCostOn]

/-- Unconditional original-carrier EMPTY factors satisfy both inputwise bounds
simultaneously, using one exact family and no volume promise. -/
theorem exists_emptyOneValidityGram :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n b : ℕ) (J : Window) (S : PublicMask),
      J.hi ≤ n → CarrierBase.EligibleDensity b J S →
      ∃ G : Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ,
        G.PosSemidef ∧
        (∀ x y, gramROn id G x y =
          if liftValidity 1 J S .empty x = liftValidity 1 J S .empty y then 0 else 1) ∧
        (∀ side x, liftCount 1 J S x = 0 → gramCostOn G side x ≤
          K * Real.sqrt ((carrierSize J S : ℝ) + liftVolume 1 J S x)) ∧
        (∀ side x, 0 < liftCount 1 J S x → gramCostOn G side x ≤
          K * Real.sqrt ((b : ℝ) * carrierSize J S) / Real.sqrt (liftCount 1 J S x : ℝ)) := by
  obtain ⟨K, hK, h⟩ := CarrierBase.exists_closedVolumeSensitiveFamily
  refine ⟨2 * K, by linarith, ?_⟩
  intro n b J S hhi hD
  obtain ⟨F, hF, hn, hp⟩ := h n b J S hhi hD
  refine ⟨emptyOneValidityGram F, emptyOneValidityGram_psd F,
    emptyOneValidityGram_factor F hF, ?_, ?_⟩
  · intro side x hx
    rw [emptyOneValidityGram_load]
    have hx' : CarrierBase.eligiblePredicate J S x = false := by
      apply CarrierBase.eligiblePredicate_false.mpr
      simpa only [liftCount, eventCount_one] using hx
    have hh := mul_le_mul_of_nonneg_left (hn x hx') (by norm_num : (0 : ℝ) ≤ 2)
    convert hh using 1 <;> simp only [liftVolume, lowerEventVolume, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, eventVolume_zero] <;> ring
  · intro side x hx
    rw [emptyOneValidityGram_load]
    have hx' : CarrierBase.eligiblePredicate J S x = true := by
      apply CarrierBase.eligiblePredicate_true.mpr
      simpa only [liftCount, eventCount_one] using hx
    have hh := mul_le_mul_of_nonneg_left (hp x hx') (by norm_num : (0 : ℝ) ≤ 2)
    convert hh using 1 <;> simp only [liftCount, eventCount_one] <;> ring

end MonoidProduct.FixedHeight
