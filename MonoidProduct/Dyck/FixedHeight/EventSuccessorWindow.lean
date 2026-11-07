import MonoidProduct.Dyck.FixedHeight.EventOneSearch

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # A public volume cap contains genuine physical event successors -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase

/-- One eligible source's entire outgoing span is paid by its level volume. -/
theorem eventOutgoingCells_card_le_volume {x : ℕ → LazyLetter} {J : Window}
    {E : Finset ℕ} {q : ℕ} {e : SignedEvent} (he : IsEvent x q e)
    (heJ : e.Within J) (heE : e.start ∈ E) :
    (eventOutgoingCells x J q e.start).card ≤ eventVolume x J E q := by
  unfold eventVolume
  apply Finset.single_le_sum (f := fun i => (eventOutgoingCells x J q i).card)
    (fun _ _ => Nat.zero_le _)
  exact mem_eligibleEventStarts.mpr ⟨heE, e, he, rfl, heJ⟩

/-- A source hull is contained in its own outgoing span, even when hulls overlap. -/
theorem event_hull_subset_outgoing {x : ℕ → LazyLetter} {J : Window} {q : ℕ}
    {e : SignedEvent} (he : IsEvent x q e) (heJ : e.Within J) :
    Finset.Icc e.start e.finish ⊆ eventOutgoingCells x J q e.start := by
  intro z hz
  have hz' := Finset.mem_Icc.mp hz
  exact mem_eventOutgoingCells.mpr ⟨hz'.1, hz'.2.trans_lt heJ.2,
    fun f hf hef => hz'.2.trans (event_finish_strictMono he hf hef).le⟩

/-- Every retained source hull itself fits a budget for its source-level volume. -/
theorem event_hull_span_le_volume {x : ℕ → LazyLetter} {J : Window}
    {E : Finset ℕ} {q : ℕ} {e : SignedEvent} (he : IsEvent x q e)
    (heJ : e.Within J) (heE : e.start ∈ E) :
    e.finish + 1 - e.start ≤ eventVolume x J E q := by
  have h := (Finset.card_le_card (event_hull_subset_outgoing he heJ)).trans
    (eventOutgoingCells_card_le_volume he heJ heE)
  simpa only [Nat.card_Icc] using h

/-- Each individual lower level is included in the next cumulative physical volume. -/
theorem eventVolume_le_lower_succ (x : ℕ → LazyLetter) (J : Window) (E : Finset ℕ)
    (q : ℕ) : eventVolume x J E q ≤ lowerEventVolume x J E (q + 1) := by
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self q))

/-- The next source hull fits a search that begins after the source START,
not after its finish. The bound includes the successor's full endpoint. -/
theorem consecutive_event_in_cappedWindow {x : ℕ → LazyLetter} {J : Window}
    {E : Finset ℕ} {q W : ℕ} {e f : SignedEvent}
    (hef : ConsecutiveEvent x q e f) (heJ : e.Within J) (hfJ : f.Within J)
    (heE : e.start ∈ E) (hV : lowerEventVolume x J E (q + 1) ≤ W) :
    f.Within (cappedSuccessorWindow J W e.start) := by
  have hc := eventOutgoingCells_card_le_volume hef.1 heJ heE
  rw [eventOutgoingCells_of_consecutive hef hfJ.2, Nat.card_Icc] at hc
  have hv := eventVolume_le_lower_succ x J E q
  have hstart := hef.2.2.1
  dsimp [SignedEvent.Within, cappedSuccessorWindow]
  exact ⟨by omega, lt_min hfJ.2 (by omega)⟩

/-- A last source's outgoing sentinel span pays reaching the actual host end.
Thus a truncated NONE is never mistaken for a valid END. -/
theorem last_event_cappedWindow_full {x : ℕ → LazyLetter} {J : Window}
    {E : Finset ℕ} {q W : ℕ} {e : SignedEvent}
    (he : IsLastEvent x J q e) (heE : e.start ∈ E)
    (hV : lowerEventVolume x J E (q + 1) ≤ W) :
    (cappedSuccessorWindow J W e.start).hi = J.hi := by
  have hc := eventOutgoingCells_card_le_volume he.1 he.2.1 heE
  have hs : ∀ f, IsEvent x q f → e.start < f.start → J.hi ≤ f.finish := by
    intro f hf hef
    by_contra hn
    exact he.2.2 f hf ⟨he.2.1.1.trans hef.le, by omega⟩ hef
  rw [eventOutgoingCells_to_sentinel hs, Nat.card_Ico] at hc
  have hv := eventVolume_le_lower_succ x J E q
  dsimp [cappedSuccessorWindow]
  exact min_eq_left (by omega)

end MonoidProduct.FixedHeight
