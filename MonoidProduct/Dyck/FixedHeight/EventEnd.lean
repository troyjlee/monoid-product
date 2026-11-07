import MonoidProduct.Dyck.FixedHeight.EventSplit

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Exact END conservation

When the selected source event has no later complete source event in its
host, trim the carrier through its finish and remove only its start from
public eligibility. All target events remain; exactly one eligible source
is removed, and all physical volume potentials decrease.
-/

namespace MonoidProduct.FixedHeight

/-- A source event is the last complete event of its level in the physical host. -/
def IsLastEvent (x : ℕ → M2.LazyLetter) (J : M2.Window) (q : ℕ) (e : SignedEvent) : Prop :=
  IsEvent x q e ∧ e.Within J ∧
    ∀ f, IsEvent x q f → f.Within J → e.start < f.start → False

/-- Every source event in the host ends no later than its last source event. -/
theorem IsLastEvent.finish_le {x : ℕ → M2.LazyLetter} {J : M2.Window} {q : ℕ}
    {e g : SignedEvent} (h : IsLastEvent x J q e) (hg : IsEvent x q g)
    (hgJ : g.Within J) : g.finish ≤ e.finish := by
  apply event_finish_mono hg h.1
  by_contra hn
  exact h.2.2 g hg hgJ (by omega)

/-- Trimming the carrier through its last source event preserves every source hull. -/
theorem eventStarts_end_source {x : ℕ → M2.LazyLetter} {J : M2.Window} {q : ℕ}
    {e : SignedEvent} (h : IsLastEvent x J q e) :
    eventStarts x (eventPrefix J e) q = eventStarts x J q := by
  apply Finset.Subset.antisymm (eventStarts_restrict (eventPrefix_within h.2.1) q)
  intro i hi
  obtain ⟨g, hg, hgi, hgJ⟩ := mem_eventStarts.mp hi
  refine mem_eventStarts.mpr ⟨g, hg, hgi, hgJ.1, ?_⟩
  have := h.finish_le hg hgJ
  dsimp [eventPrefix]
  omega

/-- Trimming through the last source event also preserves every target hull. -/
theorem eventStarts_end_target {x : ℕ → M2.LazyLetter} {J : M2.Window} {q : ℕ}
    {e : SignedEvent} (h : IsLastEvent x J q e) :
    eventStarts x (eventPrefix J e) (q + 1) = eventStarts x J (q + 1) := by
  apply Finset.Subset.antisymm (eventStarts_restrict (eventPrefix_within h.2.1) (q + 1))
  intro i hi
  obtain ⟨g, hg, hgi, hgJ⟩ := mem_eventStarts.mp hi
  obtain ⟨a, b, hab, hs, rfl⟩ := hg
  have hbJ : b.Within J := ⟨hgJ.1.trans hab.2.2.1.le, hgJ.2⟩
  refine mem_eventStarts.mpr ⟨a.hull b, ⟨a, b, hab, hs, rfl⟩, hgi, hgJ.1, ?_⟩
  have := h.finish_le hab.2.1 hbJ
  dsimp [eventPrefix, SignedEvent.hull]
  omega

/-- The last source event cannot itself start a complete target event in the host. -/
theorem last_start_not_target {x : ℕ → M2.LazyLetter} {J : M2.Window} {q : ℕ}
    {e : SignedEvent} (h : IsLastEvent x J q e) : e.start ∉ eventStarts x J (q + 1) := by
  intro hi
  obtain ⟨g, hg, hge, hgJ⟩ := mem_eventStarts.mp hi
  obtain ⟨a, b, hab, hs, rfl⟩ := hg
  have ha : a = e := event_start_injective hab.1 h.1 hge
  subst a
  have hbJ : b.Within J := ⟨h.2.1.1.trans hab.2.2.1.le, hgJ.2⟩
  exact h.2.2 b hab.2.1 hbJ hab.2.2.1

/-- END deletes exactly one eligible source start while keeping its carrier hull. -/
theorem eventCount_end_source {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {E : Finset ℕ} {q : ℕ} {e : SignedEvent} (h : IsLastEvent x J q e) (heE : e.start ∈ E) :
    eventCount x (eventPrefix J e) (E.erase e.start) q + 1 = eventCount x J E q := by
  classical
  have heMem : e.start ∈ eligibleEventStarts x J E q :=
    mem_eligibleEventStarts.mpr ⟨heE, e, h.1, rfl, h.2.1⟩
  have heq : eligibleEventStarts x (eventPrefix J e) (E.erase e.start) q =
      (eligibleEventStarts x J E q).erase e.start := by
    unfold eligibleEventStarts
    rw [eventStarts_end_source h]
    ext i
    simp only [Finset.mem_inter, Finset.mem_erase]
    tauto
  unfold eventCount
  rw [heq]
  exact Finset.card_erase_add_one heMem

/-- END preserves the target count exactly. -/
theorem eventCount_end_target {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {E : Finset ℕ} {q : ℕ} {e : SignedEvent} (h : IsLastEvent x J q e) :
    eventCount x (eventPrefix J e) (E.erase e.start) (q + 1) = eventCount x J E (q + 1) := by
  classical
  unfold eventCount eligibleEventStarts
  rw [eventStarts_end_target h]
  congr 1
  ext i
  simp only [Finset.mem_inter, Finset.mem_erase]
  constructor
  · exact fun h => ⟨h.1, h.2.2⟩
  · rintro ⟨hi, hiE⟩
    exact ⟨hi, (fun heq => last_start_not_target h (heq ▸ hi)), hiE⟩

/-- END simultaneously preserves target count, removes one source, and
contracts the full lower-level outgoing-span potential. -/
theorem last_event_end {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {E : Finset ℕ} {q : ℕ} {e : SignedEvent} (h : IsLastEvent x J q e) (heE : e.start ∈ E) :
    eventCount x (eventPrefix J e) (E.erase e.start) (q + 1) = eventCount x J E (q + 1) ∧
    eventCount x (eventPrefix J e) (E.erase e.start) q + 1 = eventCount x J E q ∧
    lowerEventVolume x (eventPrefix J e) (E.erase e.start) (q + 1) ≤
      lowerEventVolume x J E (q + 1) :=
  ⟨eventCount_end_target h, eventCount_end_source h heE,
    lowerEventVolume_restrict (eventPrefix_within h.2.1) (Finset.erase_subset _ _) _⟩

end MonoidProduct.FixedHeight
