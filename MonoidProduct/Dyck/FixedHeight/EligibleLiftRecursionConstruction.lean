import MonoidProduct.Dyck.FixedHeight.EligibleLiftRecursionProfiles

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Constructing one exact eligible-lift dual from local preparation data

Induction uses the public measure physical length plus eligible-start count.
It covers END children of unchanged physical length. The carrier is preserved
literally and every vector still queries an original physical coordinate.
-/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix Purification
open scoped Matrix

/-- Exact finite higher-eligible family with both asymmetric profiles, conditional
only on normalized local physical preparation data on public recursive states. -/
theorem exists_eligibleLiftProfileFamily_of_prepData (n q : ℕ) (J : Window) (S : PublicMask)
    (Q : EligibleLiftParameters)
    (hprep : ∀ H T, H.Within J → T.carrier = S.carrier → T.starts ⊆ S.starts → T.starts ≠ ∅ →
      Nonempty (EligibleLiftPrepData n q H T Q)) :
    ∃ F : EligibleLiftFamily n (q + 1) J S,
      F.Feasible ∧ F.Profile Q.b Q.N Q.P Q.ε Q.A Q.B := by
  classical
  have hrec : ∀ m : ℕ, ∀ H T, eligibleLiftMeasure H T = m → H.Within J →
      T.carrier = S.carrier → T.starts ⊆ S.starts →
      ∃ F : EligibleLiftFamily n (q + 1) H T,
        F.Feasible ∧ F.Profile Q.b Q.N Q.P Q.ε Q.A Q.B := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro H T hmeasure hHJ hcarrier hstarts
        by_cases hempty : T.starts = ∅
        · refine ⟨emptyEligibleLiftFamily n (q + 1) H T,
            emptyEligibleLiftFamily_feasible n (q + 1) H T hempty, ?_, ?_⟩
          · intro x hx
            rw [emptyEligibleLiftFamily_load]
            have hs := Q.saving_nonneg q H T x
            have hp := Q.potential_good_nonneg q H T x
            have hp' : 0 ≤ countProfile Q.ε Q.A Q.B (liftCount q H T x) := by
              simpa only [EligibleLiftParameters.potential, hx, Bool.false_eq_true, ite_false]
                using (show 0 ≤ Q.potential q H T x by linarith)
            exact mul_nonneg (mul_nonneg Q.negative_nonneg (Real.sqrt_nonneg _)) hp'
          · intro x hx
            rw [eventPredicate_of_starts_empty H T hempty x] at hx
            contradiction
        · let D : EligibleLiftPrepData n q H T Q :=
            Classical.choice (hprep H T hHJ hcarrier hstarts hempty)
          let child : ∀ K U, EligibleLiftFamily n (q + 1) K U := fun K U =>
            if hb : LiftBelow K U H T then
              (ih (eligibleLiftMeasure K U) (by have := hb.2.2.2; omega) K U rfl
                ⟨hHJ.1.trans hb.1.1, hb.1.2.trans hHJ.2⟩
                (hb.2.1.trans hcarrier) (hb.2.2.1.trans hstarts)).choose
            else emptyEligibleLiftFamily n (q + 1) K U
          have hchild (K : Window) (U : PublicMask) (hb : LiftBelow K U H T) :
              (child K U).Feasible ∧ (child K U).Profile Q.b Q.N Q.P Q.ε Q.A Q.B := by
            dsimp only [child]
            rw [dite_eq_left hb]
            exact (ih (eligibleLiftMeasure K U) (by have := hb.2.2.2; omega) K U rfl
              ⟨hHJ.1.trans hb.1.1, hb.1.2.trans hHJ.2⟩
              (hb.2.1.trans hcarrier) (hb.2.2.1.trans hstarts)).choose_spec
          have hpsd : (liftStepGram D child).PosSemidef :=
            correctedGram_posSemidef D.prep_psd D.mass_psd
              (fun p => EligibleLiftFamily.gram_posSemidef (liftContinuationFamily H T child p))
          have hfactor : ∀ x y, eventPredicate (q + 1) H T x = true →
              eventPredicate (q + 1) H T y = false → gramROn id (liftStepGram D child) x y = 1 :=
            separator_assembly_factor _ D.prep_factor
              (liftContinuation_factor D child (fun K U hb => (hchild K U hb).1))
          obtain ⟨F,hF,hl⟩ := exists_eligibleLiftFamily_of_gram H T hpsd hfactor
          refine ⟨F,hF,?_,?_⟩
          · intro x hx
            rw [hl, hx]
            simp only [Bool.false_eq_true, ite_false]
            have h := liftStepGram_profile D child (fun K U hb => (hchild K U hb).2) true x
            simpa only [EligibleLiftParameters.scale, EligibleLiftParameters.potential, hx,
              Bool.false_eq_true, ite_false] using h
          · intro x hx
            rw [hl, hx]
            simp only [ite_true]
            have h := liftStepGram_profile D child (fun K U hb => (hchild K U hb).2) false x
            simpa only [EligibleLiftParameters.scale, EligibleLiftParameters.potential, hx,
              ite_true] using h
  exact hrec (eligibleLiftMeasure J S) J S rfl ⟨le_rfl,le_rfl⟩ rfl (Finset.Subset.refl _)

/-- The same constructed family has negative volume load and positive inverse-power
multiplicity load. This remains conditional on actual local preparation data. -/
theorem exists_eligibleLiftVolumeMultiplicityFamily_of_prepData
    (n q : ℕ) (J : Window) (S : PublicMask) (Q : EligibleLiftParameters)
    (hprep : ∀ H T, H.Within J → T.carrier = S.carrier → T.starts ⊆ S.starts → T.starts ≠ ∅ →
      Nonempty (EligibleLiftPrepData n q H T Q)) :
    ∃ F : EligibleLiftFamily n (q + 1) J S, F.Feasible ∧
      (∀ x, eventPredicate (q + 1) J S x = false → F.load x ≤
        Q.A * Q.N * Real.sqrt ((carrierSize J S : ℝ) + liftVolume (q + 1) J S x)) ∧
      (∀ x, eventPredicate (q + 1) J S x = true → F.load x ≤
        Q.A * Q.P * Real.sqrt ((Q.b : ℝ) * carrierSize J S) *
          multiplicityEnvelope Q.ε (liftCount (q + 1) J S x)) := by
  obtain ⟨F,hF,hn,hp⟩ := exists_eligibleLiftProfileFamily_of_prepData n q J S Q hprep
  refine ⟨F,hF,?_,?_⟩
  · intro x hx
    have h := mul_le_mul_of_nonneg_left
      (countProfile_bounds Q.exponent_pos.le Q.A Q.B Q.subtrahend_nonneg
        (liftCount q J S x)).2 (mul_nonneg Q.negative_nonneg
        (Real.sqrt_nonneg ((carrierSize J S : ℝ) + liftVolume (q + 1) J S x)))
    exact (hn x hx).trans (by convert h using 1; ring)
  · intro x hx
    have h := mul_le_mul_of_nonneg_left
      (multiplicityProfile_le (ε := Q.ε) (A := Q.A) Q.subtrahend_nonneg
        (liftCount q J S x) (liftCount (q + 1) J S x))
      (mul_nonneg Q.positive_nonneg (Real.sqrt_nonneg ((Q.b : ℝ) * carrierSize J S)))
    exact (hp x hx).trans (by convert h using 1; ring)

/-- A one-family feasible witness can be read as one asymmetric exact dual;
its two input signs are not independently optimized. -/
theorem EligibleLiftFamily.hasDual_asymmetric {n q : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) (hF : F.Feasible) {positive negative : ℝ}
    (hp : 0 ≤ positive) (hn : 0 ≤ negative)
    (hlp : ∀ x, eventPredicate q J S x = true → F.load x ≤ positive)
    (hln : ∀ x, eventPredicate q J S x = false → F.load x ≤ negative) :
    HasDual (eventPredicate q J S : M2Word n → Bool) (Real.sqrt (positive * negative)) :=
  hasDual_of_oriented _ F.vec F.vec hF hp hn hlp hln

end MonoidProduct.FixedHeight
