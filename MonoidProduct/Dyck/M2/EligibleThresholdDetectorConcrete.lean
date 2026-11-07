import MonoidProduct.Dyck.M2.EligibleThresholdDetector
import MonoidProduct.Dyck.M2.EligibleFamilyConcrete

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional actual eligible promise detectors from the completed family construction -/
namespace MonoidProduct.M2

/-- One absolute coefficient constructs actual native dyadic detectors for
every density-controlled public window and every public error/volume cap.
No separator, family, dual, or detector-existence premise remains. -/
theorem exists_concreteEligibleDyadicSystems :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n b : ℕ) (J : Window) (S : Finset ℕ),
      J.hi ≤ n → EligibleDensity b J S → 0 < eligibleSize J S →
      ∀ W e a : ℕ, Nonempty (EligibleDyadicSystem n b J S K W e a) := by
  obtain ⟨K, hK, hfamily⟩ := exists_volumeSensitiveFamily
  refine ⟨K, hK, ?_⟩
  intro n b J S hhi hD hk W e a
  obtain ⟨F, hF, hn, hp⟩ := hfamily n b J S hhi hD
  exact exists_eligibleDyadicSystem F hF K (by linarith) hD.1 hk hn hp W e a

end MonoidProduct.M2
