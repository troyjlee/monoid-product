import MonoidProduct.Dyck.FixedHeight.EligibleBaseDetector

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional actual eligible promise detectors from the completed family construction -/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2

/-- One absolute coefficient constructs actual native dyadic detectors for
every density-controlled public window and every public error/volume cap.
No separator, family, dual, or detector-existence premise remains. -/
theorem exists_concreteEligibleDyadicSystems :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n b : ℕ) (J : Window) (S : PublicMask),
      J.hi ≤ n → EligibleDensity b J S → 0 < carrierSize J S →
      ∀ W e a : ℕ, Nonempty (EligibleDyadicSystem n b J S K W e a) := by
  obtain ⟨K, hK, hfamily⟩ := exists_closedVolumeSensitiveFamily
  refine ⟨K, hK, ?_⟩
  intro n b J S hhi hD hk W e a
  obtain ⟨F, hF, hn, hp⟩ := hfamily n b J S hhi hD
  exact exists_eligibleDyadicSystem F hF K (by linarith) hD.1 hk hn hp W e a

/-- Unconditional globally balanced promise duals on all high-count positives
and only bounded-closed-volume zero-count negatives. -/
theorem exists_concreteEligiblePromiseDuals :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n b : ℕ) (J : Window) (S : PublicMask),
      J.hi ≤ n → EligibleDensity b J S → 0 < carrierSize J S →
      ∀ R W : ℕ, 0 < R →
        QuantumQueryComplexity.HasDualOn
          (fun x : EligibleDetectorInput n J S R W => x.val)
          (fun x => eligiblePredicate J S x.val)
          (eligibleDetectorDualCap K b (carrierSize J S) R W) := by
  obtain ⟨K, hK, hf⟩ := exists_closedVolumeSensitiveFamily
  refine ⟨K, hK, ?_⟩
  intro n b J S hhi hD hk R W hR
  obtain ⟨F, hF, hn, hp⟩ := hf n b J S hhi hD
  exact eligibleDetector_hasDualOn F hF K (by linarith) hD.1 hk hR hn hp

/-- Actual fixed-query physical circuits, with no assumed family, dual, or
separator. The deterministic cap also holds outside the promise. -/
theorem exists_concreteEligiblePromiseCircuits :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n b : ℕ) (J : Window) (S : PublicMask),
      J.hi ≤ n → EligibleDensity b J S → 0 < carrierSize J S →
      ∀ R W : ℕ, 0 < R → ∀ t : ℕ,
        ∃ D : EligibleBooleanCircuit n,
          (D.queries : ℝ) ≤ 16384 * t *
            (1 + eligibleDetectorDualCap K b (carrierSize J S) R W) ∧
          ∀ x, EligibleDetectorPromise J S R W x →
            1 - (1 / 4 : ℝ) ^ t ≤ D.preparation.prob x (eligiblePredicate J S x) := by
  obtain ⟨K, hK, hf⟩ := exists_closedVolumeSensitiveFamily
  refine ⟨K, hK, ?_⟩
  intro n b J S hhi hD hk R W hR t
  obtain ⟨F, hF, hn, hp⟩ := hf n b J S hhi hD
  exact exists_eligiblePromiseCircuit F hF K (by linarith) hD.1 hk hR hn hp t

/-- Actual fixed-cap circuits meet any public polynomial error budget by
logarithmically many majority repetitions, uniformly across arbitrary eligibility. -/
theorem exists_concreteEligibleTargetCircuits :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n b : ℕ) (J : Window) (S : PublicMask),
      J.hi ≤ n → EligibleDensity b J S → 0 < carrierSize J S →
      ∀ R W : ℕ, 0 < R → ∀ e a : ℕ,
        ∃ D : EligibleBooleanCircuit n,
          (D.queries : ℝ) ≤ 16384 * eligibleAccuracyRounds e a R *
            (1 + eligibleDetectorDualCap K b (carrierSize J S) R W) ∧
          ∀ x, EligibleDetectorPromise J S R W x →
            1 - eligibleTargetError e a R ≤
              D.preparation.prob x (eligiblePredicate J S x) := by
  obtain ⟨K, hK, hf⟩ := exists_closedVolumeSensitiveFamily
  refine ⟨K, hK, ?_⟩
  intro n b J S hhi hD hk R W hR e a
  obtain ⟨F, hF, hn, hp⟩ := hf n b J S hhi hD
  exact exists_eligibleTargetCircuit F hF K (by linarith) hD.1 hk hR hn hp e a

end MonoidProduct.FixedHeight.CarrierBase
