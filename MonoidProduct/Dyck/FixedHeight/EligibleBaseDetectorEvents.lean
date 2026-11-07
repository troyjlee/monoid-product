import MonoidProduct.Dyck.FixedHeight.EligibleBaseDetectorCount
import MonoidProduct.Dyck.FixedHeight.EventBaseVolume

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Native level-one detectors expressed in the shared event-hierarchy API -/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2

/-- The strengthened base Boolean output is exactly existence of a level-one event. -/
theorem eligiblePredicate_eq_eventCount {n : ℕ} (J : Window) (S : PublicMask)
    (x : M2Word n) : eligiblePredicate J S x =
      decide (0 < eventCount (extendWord x) J S.starts 1) := by
  rw [eventCount_one]
  rfl

/-- The native detector promise is exactly all positives with `r₁≥R`, together
with zero-event negatives whose shared hierarchy volume `V₀` is at most `W`. -/
theorem eligibleDetectorPromise_iff_events {n : ℕ} (J : Window) (S : PublicMask)
    (R W : ℕ) (x : M2Word n) : EligibleDetectorPromise J S R W x ↔
      R ≤ eventCount (extendWord x) J S.starts 1 ∨
        eventCount (extendWord x) J S.starts 1 = 0 ∧
          eventVolume (extendWord x) J S.starts 0 ≤ W := by
  rw [eventCount_one, eventVolume_zero]
  rfl

/-- Actual native level-one circuits on the shared event hierarchy, instantiated
from the unconditional base with original physical oracle and fixed off-promise cap. -/
theorem exists_eventOnePromiseCircuits :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n b : ℕ) (J : Window) (S : PublicMask),
      J.hi ≤ n → EligibleDensity b J S → 0 < carrierSize J S →
      ∀ R W : ℕ, 0 < R → ∀ t : ℕ,
        ∃ D : EligibleBooleanCircuit n,
          (D.queries : ℝ) ≤ 16384 * t *
            (1 + eligibleDetectorDualCap K b (carrierSize J S) R W) ∧
          ∀ x, (R ≤ eventCount (extendWord x) J S.starts 1 ∨
              eventCount (extendWord x) J S.starts 1 = 0 ∧
                eventVolume (extendWord x) J S.starts 0 ≤ W) →
            1 - (1 / 4 : ℝ) ^ t ≤ D.preparation.prob x
              (decide (0 < eventCount (extendWord x) J S.starts 1)) := by
  obtain ⟨K, hK, h⟩ := exists_concreteEligiblePromiseCircuits
  refine ⟨K, hK, ?_⟩
  intro n b J S hhi hD hk R W hR t
  obtain ⟨D, hcap, hacc⟩ := h n b J S hhi hD hk R W hR t
  refine ⟨D, hcap, ?_⟩
  intro x hx
  rw [← eligiblePredicate_eq_eventCount]
  exact hacc x ((eligibleDetectorPromise_iff_events J S R W x).mpr hx)

end MonoidProduct.FixedHeight.CarrierBase
