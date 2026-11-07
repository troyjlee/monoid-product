import MonoidProduct.Dyck.M2.EligibleRecursionConstruction
import MonoidProduct.Dyck.M2.EligibleWindowPreparation

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Concrete asymmetric eligible-existence families with no preparation hypotheses -/
namespace MonoidProduct.M2

/-- Actual finite preparations yield the exact local eligible family with its full
negative and positive scalar profiles. -/
theorem exists_concreteEligibleProfileFamily (n b : ℕ) (J : Window) (S : Finset ℕ)
    (hhi : J.hi ≤ n) (hD : EligibleDensity b J S) :
    ∃ F : EligibleFamily n J S, F.Feasible ∧
      F.Profile b 38424000000000003 19200000000000001 := by
  apply exists_eligibleProfileFamily_of_separatorData n b 128 J S
    8000000000000 (1 / 4) 38424000000000003 19200000000000001
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hD
  exact exists_eligibleSubwindowGramData J S hhi

/-- A universal concrete constant bounds both asymmetric eligible loads on every
physical window satisfying public density. No separator or recursive dual is assumed. -/
theorem exists_volumeSensitiveFamily :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n b : ℕ) (J : Window) (S : Finset ℕ),
      J.hi ≤ n → EligibleDensity b J S →
      ∃ F : EligibleFamily n J S, F.Feasible ∧
        (∀ x, eligiblePredicate J S x = false →
          F.load x ≤ K * Real.sqrt ((eligibleSize J S : ℝ) + localVolume x J S)) ∧
        (∀ x, eligiblePredicate J S x = true →
          F.load x ≤ K * Real.sqrt ((b : ℝ) * eligibleSize J S) /
            Real.sqrt (localResetCount x J S : ℝ)) := by
  refine ⟨38424000000000003, by norm_num, ?_⟩
  intro n b J S hhi hD
  obtain ⟨F, hF, hneg, hpos⟩ := exists_concreteEligibleProfileFamily n b J S hhi hD
  refine ⟨F, hF, ?_, ?_⟩
  · intro x hx
    have h := mul_le_mul_of_nonneg_left
      (MonoidProduct.Infix.separatorProfile_le 38424000000000003 19200000000000001
        (by norm_num) (localActiveCount x J S))
      (Real.sqrt_nonneg ((eligibleSize J S : ℝ) + localVolume x J S))
    exact (hneg x hx).trans (by convert h using 1; ring)
  · intro x hx
    have h := mul_le_mul_of_nonneg_left
      (eligiblePositiveProfile_le 38424000000000003 19200000000000001
        (localActiveCount x J S) (localResetCount x J S) (by norm_num))
      (Real.sqrt_nonneg ((b : ℝ) * eligibleSize J S))
    exact (hpos x hx).trans (by convert h using 1; ring)

end MonoidProduct.M2
