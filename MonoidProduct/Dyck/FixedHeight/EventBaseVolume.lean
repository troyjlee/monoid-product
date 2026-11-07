import MonoidProduct.Dyck.FixedHeight.EventVolume
import MonoidProduct.Dyck.FixedHeight.EligibleBaseVolume

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact compatibility of the event hierarchy and the strengthened base volume -/
namespace MonoidProduct.FixedHeight

/-- The hierarchy's level-zero outgoing cells are exactly the source's
closed-successor physical cells, including noneligible active blockers. -/
theorem eventOutgoingCells_zero (x : ℕ → M2.LazyLetter) (J : M2.Window) (i : ℕ) :
    eventOutgoingCells x J 0 i = CarrierBase.closedOutgoingCells x J i := by
  ext t
  rw [mem_eventOutgoingCells, CarrierBase.mem_closedOutgoingCells]
  constructor
  · rintro ⟨hit, ht, hg⟩
    refine ⟨hit, ht, ?_⟩
    intro q hiq hqt
    cases hx : x q with
    | none => rfl
    | some sign =>
      have hle := hg ⟨q, q, sign⟩ ⟨rfl, hx⟩ hiq
      change t ≤ q at hle
      omega
  · rintro ⟨hit, ht, hg⟩
    refine ⟨hit, ht, ?_⟩
    intro f hf hif
    have hf0 := isEvent_zero.mp hf
    by_contra htf
    have hn := hg f.start hif (by omega)
    rw [hf0.2] at hn
    contradiction

/-- The shared hierarchy volume `V₀` agrees exactly with the strengthened
base's closed volume. No comparison constant or input promise is needed. -/
theorem eventVolume_zero (x : ℕ → M2.LazyLetter) (J : M2.Window) (E : Finset ℕ) :
    eventVolume x J E 0 = CarrierBase.closedVolume x J E := by
  simp only [eventVolume, eligibleEventStarts_zero, CarrierBase.closedVolume,
    eventOutgoingCells_zero]

/-- The hierarchy potential at level one is precisely the base closed volume. -/
theorem lowerEventVolume_one (x : ℕ → M2.LazyLetter) (J : M2.Window) (E : Finset ℕ) :
    lowerEventVolume x J E 1 = CarrierBase.closedVolume x J E := by
  simp [lowerEventVolume, eventVolume_zero]

end MonoidProduct.FixedHeight
