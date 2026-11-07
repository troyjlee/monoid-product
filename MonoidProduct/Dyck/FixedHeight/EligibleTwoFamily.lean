import MonoidProduct.Dyck.FixedHeight.EligibleTwoRawConstruction

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # One unconditional asymmetric physical dual for eligible level-two events

The actual preparation, all-input charge, exact validity factors, pointwise
purification and physical child recursion are instantiated here. The statement
is uniform over arbitrary eligible subsets of a regular public carrier.
-/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2 EligibleOneIsolation

/-- Uniform one-family eligible-level-two dual. The negative density exponent
is one quarter, the positive multiplicity exponent is one eighth, and the
explicit public logarithmic factor is squared. No preparation or dual premise
remains, and physical noneligible letters are never deleted. -/
theorem exists_eligibleTwoFamily : ∃ K : ℝ, 1 ≤ K ∧
    ∀ (n b : ℕ) (J : Window) (S : PublicMask), J.hi ≤ n → CarrierDensity b J S →
      ∃ F : EligibleLiftFamily n 2 J S, F.Feasible ∧
        (∀ x, eventPredicate 2 J S x = false → F.load x ≤
          K * (b : ℝ) ^ (1 / 4 : ℝ) * levelTwoLog b *
            Real.sqrt ((carrierSize J S : ℝ) + liftVolume 2 J S x)) ∧
        (∀ x, eventPredicate 2 J S x = true → F.load x ≤
          K * levelTwoLog b * Real.sqrt ((b : ℝ) * carrierSize J S) *
            multiplicityEnvelope (1 / 8) (liftCount 2 J S x)) := by
  obtain ⟨C, hC, hraw⟩ := exists_eligibleTwoRawData
  let K := max 1 (eligibleTwoBudget 1 C hC).A
  refine ⟨K, le_max_left _ _, ?_⟩
  intro n b J S hhi hD
  let Q := eligibleTwoBudget b C hC
  have hprep : ∀ H T, H.Within J → T.carrier = S.carrier → T.starts ⊆ S.starts →
      T.starts ≠ ∅ → Nonempty (EligibleLiftPrepData n 1 H T Q) := by
    intro H T hH hT _ _
    exact exists_liftPrepData_of_rawData
      ((hraw n b H T (hH.2.trans hhi) ((hD.restrict hH).same_carrier hT)).some)
  obtain ⟨F, hF, hn, hp⟩ := exists_eligibleLiftVolumeMultiplicityFamily_of_prepData
    n 1 J S Q hprep
  have hA : Q.A ≤ K := by
    change (eligibleTwoBudget b C hC).A ≤ K
    rw [eligibleTwoBudget_leading_constant]
    exact le_max_right _ _
  refine ⟨F, hF, ?_, ?_⟩
  · intro x hx
    have h := hn x hx
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA Q.negative_nonneg)
      (Real.sqrt_nonneg ((carrierSize J S : ℝ) + liftVolume 2 J S x))
    apply h.trans
    convert hm using 1 <;> dsimp [Q, eligibleTwoBudget, EligibleLiftParameters.ofBudget] <;> ring
  · intro x hx
    have h := hp x hx
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA Q.positive_nonneg)
        (Real.sqrt_nonneg ((b : ℝ) * carrierSize J S)))
      (show 0 ≤ multiplicityEnvelope (1 / 8) (liftCount 2 J S x) by
        unfold multiplicityEnvelope; positivity)
    apply h.trans
    convert hm using 1 <;> dsimp [Q, eligibleTwoBudget, EligibleLiftParameters.ofBudget] <;> ring

end MonoidProduct.FixedHeight
