import MonoidProduct.Dyck.FixedHeight.EligibleBaseRecursionProfile

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Constructing the volume-sensitive eligible dual by physical-window induction

No eligible-existence dual or recursive factor is assumed. The only input is
concrete local preparation Gram data on the public subwindows. All query
coordinates remain coordinates of the original finite physical source.
-/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix Purification
open scoped Matrix

/-- Strong induction on physical interval length constructs the exact eligible family
with both input-dependent profiles from concrete local separator data. -/
theorem exists_eligibleProfileFamily_of_separatorData (n b M : ℕ) (J : Window) (S : PublicMask)
    (C g A B : ℝ) (hM : 128 ≤ M) (hB : 0 ≤ B) (hC : 0 ≤ C) (hg : 0 ≤ g)
    (hAB : 2 * B ≤ A) (hA : B + 5 * C ≤ A) (hpay : 1000 * C ≤ g * B)
    (hD : EligibleDensity b J S)
    (hsep : ∀ H : Window, H.Within J → 0 < eligibleSize H S.starts →
      Nonempty (EligibleSeparatorGramData n H S M C g)) :
    ∃ F : EligibleFamily n J S, F.Feasible ∧ F.Profile b A B := by
  classical
  have hrec : ∀ l : ℕ, ∀ H : Window, H.length = l → H.Within J →
      ∃ F : EligibleFamily n H S, F.Feasible ∧ F.Profile b A B := by
    intro l
    induction l using Nat.strong_induction_on with
    | h l ih =>
        intro H hlen hHJ
        by_cases hk : eligibleSize H S.starts = 0
        · refine ⟨emptyEligibleFamily n H S,
            emptyEligibleFamily_feasible_of_starts_empty n H S hk, ?_, ?_⟩
          · intro x hx
            rw [emptyEligibleFamily_load]
            apply mul_nonneg (Real.sqrt_nonneg _)
            have h := separatorProfile_lower A B hB (localActiveCount x H S)
            linarith
          · intro x hx
            rw [eligiblePredicate_of_starts_empty H S hk x] at hx
            contradiction
        · have hk' : 0 < eligibleSize H S.starts := Nat.pos_of_ne_zero hk
          let D : EligibleSeparatorGramData n H S M C g := Classical.choice (hsep H hHJ hk')
          let child : ∀ K : Window, EligibleFamily n K S := fun K =>
            if hp : K.Within H ∧ K.length < H.length then
              (ih K.length (by omega) K rfl
                ⟨hHJ.1.trans hp.1.1, hp.1.2.trans hHJ.2⟩).choose
            else emptyEligibleFamily n K S
          have hchild (K : Window) (hw : K.Within H) (hl : K.length < H.length) :
              (child K).Feasible ∧ (child K).Profile b A B := by
            dsimp only [child]
            split_ifs with hp
            · exact (ih K.length (by omega) K rfl
                ⟨hHJ.1.trans hp.1.1, hp.1.2.trans hHJ.2⟩).choose_spec
            · exact False.elim (hp ⟨hw, hl⟩)
          have hpsd : (eligibleStepGram D child).PosSemidef :=
            correctedGram_posSemidef D.prep_psd D.mass_psd
              (eligibleContinuationGram_posSemidef H S child)
          have hfactor : ∀ x y, eligiblePredicate H S x = true → eligiblePredicate H S y = false →
              gramROn id (eligibleStepGram D child) x y = 1 :=
            separator_assembly_factor _ D.prep_factor
              (eligibleContinuationGram_factor D child (fun K hw hl => (hchild K hw hl).1))
          obtain ⟨F, hF, hFl⟩ := exists_eligibleFamily_of_gram H S hpsd hfactor
          refine ⟨F, hF, ?_, ?_⟩
          · intro x hx
            rw [hFl, hx]
            simp only [Bool.false_eq_true, ite_false]
            exact eligibleStepGram_negative_profile D child A B hM hB hC hg
              (by linarith) (by linarith)
              (fun K hw hl => (hchild K hw hl).2) true x hx
          · intro x hx
            rw [hFl, hx]
            simp only [ite_true]
            exact eligibleStepGram_positive_profile D child A B hM hB hC hAB hA hpay
              (hD.restrict hHJ) (hk'.trans_le (startsSize_le H S))
              (fun K hw hl => (hchild K hw hl).2) false x hx
  exact hrec J.length J rfl ⟨le_rfl, le_rfl⟩

/-- Concrete local eligible separators yield an exact finite oriented family with
negative load `O(√(k+V))` and positive load `O(√(bk)/√r)`, uniformly in every parameter. -/
theorem exists_volumeSensitiveFamily_of_separatorData (M : ℕ) (C g : ℝ)
    (hM : 128 ≤ M) (hC : 0 ≤ C) (hg : 0 < g) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n b : ℕ) (J : Window) (S : PublicMask),
      EligibleDensity b J S →
      (∀ H : Window, H.Within J → 0 < eligibleSize H S.starts →
        Nonempty (EligibleSeparatorGramData n H S M C g)) →
      ∃ F : EligibleFamily n J S, F.Feasible ∧
        (∀ x, eligiblePredicate J S x = false →
          F.load x ≤ K * Real.sqrt ((carrierSize J S : ℝ) + localVolume x J S)) ∧
        (∀ x, eligiblePredicate J S x = true →
          F.load x ≤ K * Real.sqrt ((b : ℝ) * carrierSize J S) /
            Real.sqrt (localResetCount x J S : ℝ)) := by
  let B := 200 * (5 * C) / g + 1
  let A := 2 * B + 5 * C + 1
  have hc := eligiblePositiveProfile_constants (5 * C) g (by positivity) hg
  change 0 < B ∧ B < A ∧ 2 * B ≤ A ∧ B + 5 * C ≤ A ∧ 200 * (5 * C) ≤ g * B at hc
  have hApos : 0 < A := by linarith [hc.1, hc.2.1]
  refine ⟨A, hApos, ?_⟩
  intro n b J S hD hsep
  obtain ⟨F, hF, hneg, hpos⟩ := exists_eligibleProfileFamily_of_separatorData n b M J S C g A B
    hM hc.1.le hC hg.le hc.2.2.1 hc.2.2.2.1 (by nlinarith [hc.2.2.2.2]) hD hsep
  refine ⟨F, hF, ?_, ?_⟩
  · intro x hx
    have h := mul_le_mul_of_nonneg_left
      (separatorProfile_le A B hc.1.le (localActiveCount x J S))
      (Real.sqrt_nonneg ((carrierSize J S : ℝ) + localVolume x J S))
    exact (hneg x hx).trans (by convert h using 1; ring)
  · intro x hx
    have h := mul_le_mul_of_nonneg_left
      (eligiblePositiveProfile_le A B (localActiveCount x J S) (localResetCount x J S) hc.1.le)
      (Real.sqrt_nonneg ((b : ℝ) * carrierSize J S))
    exact (hpos x hx).trans (by convert h using 1; ring)

end MonoidProduct.FixedHeight.CarrierBase
