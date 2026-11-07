import MonoidProduct.Dyck.FixedHeight.EventVolume

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Exact count conservation at opposite-sign event separators

The left carrier is retained through the first event's finish. Only its start
is deleted from the left public eligibility set. The right carrier begins at
the successor's start. Opposite signs make these physical carriers disjoint.
-/

namespace MonoidProduct.FixedHeight

/-- Prefix carrier through an event's inclusive finish. -/
def eventPrefix (J : M2.Window) (e : SignedEvent) : M2.Window := ⟨J.lo, e.finish + 1⟩

/-- Suffix carrier from an event's inclusive start. -/
def eventSuffix (J : M2.Window) (e : SignedEvent) : M2.Window := ⟨e.start, J.hi⟩

/-- A contained event determines a physical prefix subwindow. -/
theorem eventPrefix_within {J : M2.Window} {e : SignedEvent} (h : e.Within J) :
    (eventPrefix J e).Within J := ⟨le_rfl, by have := h.2; dsimp [eventPrefix]; omega⟩

/-- A contained event determines a physical suffix subwindow. -/
theorem eventSuffix_within {J : M2.Window} {e : SignedEvent} (h : e.Within J) :
    (eventSuffix J e).Within J := ⟨h.1, le_rfl⟩

/-- A level's successor is unique, since starts uniquely specify events. -/
theorem consecutive_event_right_unique {x : ℕ → M2.LazyLetter} {q : ℕ}
    {e f g : SignedEvent} (hf : ConsecutiveEvent x q e f)
    (hg : ConsecutiveEvent x q e g) : f = g := by
  apply event_start_injective hf.2.1 hg.2.1
  exact Nat.le_antisymm (hf.no_between hg.2.1 hg.2.2.1)
    (hg.no_between hf.2.1 hf.2.2.1)

/-- All source-level events are retained by the two inclusive child carriers. -/
theorem eventStarts_split_source {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {q : ℕ} {e f : SignedEvent} (h : ConsecutiveEvent x q e f)
    (heJ : e.Within J) (hfJ : f.Within J) :
    eventStarts x (eventPrefix J e) q ∪ eventStarts x (eventSuffix J f) q =
      eventStarts x J q := by
  apply Finset.Subset.antisymm
  · exact Finset.union_subset (eventStarts_restrict (eventPrefix_within heJ) q)
      (eventStarts_restrict (eventSuffix_within hfJ) q)
  · intro i hi
    obtain ⟨g, hg, hgi, hgJ⟩ := mem_eventStarts.mp hi
    by_cases hge : g.start ≤ e.start
    · apply Finset.mem_union_left
      apply mem_eventStarts.mpr
      refine ⟨g, hg, hgi, hgJ.1, ?_⟩
      have := event_finish_mono hg h.1 hge
      dsimp [eventPrefix]
      omega
    · apply Finset.mem_union_right
      apply mem_eventStarts.mpr
      exact ⟨g, hg, hgi, h.no_between hg (by omega), hgJ.2⟩

/-- Opposite consecutive source events cannot start a target-level event at
the first source's start. -/
theorem opposite_start_not_target {x : ℕ → M2.LazyLetter} {q : ℕ}
    {e f g : SignedEvent} (h : ConsecutiveEvent x q e f) (hs : e.sign ≠ f.sign)
    (hg : IsEvent x (q + 1) g) : g.start ≠ e.start := by
  rintro heq
  obtain ⟨a, b, hab, habs, rfl⟩ := hg
  have hae : a = e := event_start_injective hab.1 h.1 heq
  subst a
  have hbf := consecutive_event_right_unique hab h
  exact hs (hbf ▸ habs)

/-- Opposite consecutive source hulls conserve all target events exactly;
no target hull is cut or duplicated. -/
theorem eventStarts_split_target {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {q : ℕ} {e f : SignedEvent} (h : ConsecutiveEvent x q e f)
    (hs : e.sign ≠ f.sign) (heJ : e.Within J) (hfJ : f.Within J) :
    eventStarts x (eventPrefix J e) (q + 1) ∪
      eventStarts x (eventSuffix J f) (q + 1) = eventStarts x J (q + 1) := by
  apply Finset.Subset.antisymm
  · exact Finset.union_subset (eventStarts_restrict (eventPrefix_within heJ) (q + 1))
      (eventStarts_restrict (eventSuffix_within hfJ) (q + 1))
  · intro i hi
    obtain ⟨g, hg, hgi, hgJ⟩ := mem_eventStarts.mp hi
    have hne := opposite_start_not_target h hs hg
    obtain ⟨a, b, hab, habs, rfl⟩ := hg
    change a.start ≠ e.start at hne
    rcases lt_or_gt_of_ne hne with hae | hea
    · apply Finset.mem_union_left
      apply mem_eventStarts.mpr
      refine ⟨a.hull b, ⟨a, b, hab, habs, rfl⟩, hgi, hgJ.1, ?_⟩
      have hbe := hab.no_between h.1 hae
      have hbe' := event_finish_mono hab.2.1 h.1 hbe
      dsimp [SignedEvent.hull, eventPrefix]
      omega
    · apply Finset.mem_union_right
      apply mem_eventStarts.mpr
      exact ⟨a.hull b, ⟨a, b, hab, habs, rfl⟩, hgi,
        h.no_between (g := a) hab.1 hea, hgJ.2⟩

/-- The left and right inclusive carriers of an opposite separator are disjoint. -/
theorem opposite_children_disjoint {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {q : ℕ} {e f : SignedEvent} (h : ConsecutiveEvent x q e f)
    (hs : e.sign ≠ f.sign) : (eventPrefix J e).hi ≤ (eventSuffix J f).lo := by
  have := opposite_event_disjoint h.1 h.2.1 h.2.2.1 hs
  dsimp [eventPrefix, eventSuffix]
  omega

/-- A generic finite-set identity for the left-eligibility deletion. -/
private theorem union_inter_erase {A B E : Finset ℕ} {i : ℕ} (h : i ∉ B) :
    A ∩ E.erase i ∪ B ∩ E = (A ∪ B) ∩ E.erase i := by
  ext j
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_erase]
  constructor
  · rintro (⟨hjA, hji, hjE⟩ | ⟨hjB, hjE⟩)
    · exact ⟨Or.inl hjA, hji, hjE⟩
    · refine ⟨Or.inr hjB, ?_, hjE⟩
      intro hji
      exact h (hji ▸ hjB)
  · rintro ⟨hj | hj, hji, hjE⟩
    · exact Or.inl ⟨hj, hji, hjE⟩
    · exact Or.inr ⟨hj, hjE⟩

/-- The opposite separator removes exactly one eligible source start. -/
theorem eventCount_split_source {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {E : Finset ℕ} {q : ℕ} {e f : SignedEvent} (h : ConsecutiveEvent x q e f)
    (hs : e.sign ≠ f.sign) (heJ : e.Within J) (hfJ : f.Within J) (heE : e.start ∈ E) :
    eventCount x (eventPrefix J e) (E.erase e.start) q +
      eventCount x (eventSuffix J f) E q + 1 = eventCount x J E q := by
  classical
  have hnot : e.start ∉ eventStarts x (eventSuffix J f) q := by
    intro hi
    obtain ⟨g, hg, hgi, hgJ⟩ := mem_eventStarts.mp hi
    have hh := hgJ.1
    have := h.2.2.1
    dsimp [eventSuffix] at hh
    omega
  have hunion : eligibleEventStarts x (eventPrefix J e) (E.erase e.start) q ∪
      eligibleEventStarts x (eventSuffix J f) E q =
        (eligibleEventStarts x J E q).erase e.start := by
    unfold eligibleEventStarts
    rw [union_inter_erase hnot, eventStarts_split_source h heJ hfJ]
    ext i
    simp only [Finset.mem_inter, Finset.mem_erase]
    tauto
  have hdisj := eligibleEventStarts_disjoint (x := x)
    (E := E.erase e.start) (F := E) (opposite_children_disjoint (J := J) h hs) q
  have heMem : e.start ∈ eligibleEventStarts x J E q :=
    mem_eligibleEventStarts.mpr ⟨heE, e, h.1, rfl, heJ⟩
  unfold eventCount
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  exact Finset.card_erase_add_one heMem

/-- Removing the first source's eligibility does not remove a target event;
the target count is exactly conserved across the opposite separator. -/
theorem eventCount_split_target {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {E : Finset ℕ} {q : ℕ} {e f : SignedEvent} (h : ConsecutiveEvent x q e f)
    (hs : e.sign ≠ f.sign) (heJ : e.Within J) (hfJ : f.Within J) :
    eventCount x (eventPrefix J e) (E.erase e.start) (q + 1) +
      eventCount x (eventSuffix J f) E (q + 1) = eventCount x J E (q + 1) := by
  classical
  have hnot (H : M2.Window) : e.start ∉ eventStarts x H (q + 1) := by
    intro hi
    obtain ⟨g, hg, hgi, hgJ⟩ := mem_eventStarts.mp hi
    exact opposite_start_not_target h hs hg hgi
  have herase : eligibleEventStarts x (eventPrefix J e) (E.erase e.start) (q + 1) =
      eligibleEventStarts x (eventPrefix J e) E (q + 1) := by
    ext i
    simp only [eligibleEventStarts, Finset.mem_inter, Finset.mem_erase]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · rintro ⟨hi, hiE⟩
      exact ⟨hi, (fun heq => hnot _ (heq ▸ hi)), hiE⟩
  have hunion : eligibleEventStarts x (eventPrefix J e) E (q + 1) ∪
      eligibleEventStarts x (eventSuffix J f) E (q + 1) = eligibleEventStarts x J E (q + 1) := by
    unfold eligibleEventStarts
    rw [← Finset.union_inter_distrib_right, eventStarts_split_target h hs heJ hfJ]
  unfold eventCount
  rw [herase, ← Finset.card_union_of_disjoint
    (eligibleEventStarts_disjoint (E := E) (F := E)
      (opposite_children_disjoint h hs) (q + 1)), hunion]

/-- Opposite separation conserves target counts, removes one source count,
and never increases the full lower-level physical volume. -/
theorem opposite_event_split {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {E : Finset ℕ} {q : ℕ} {e f : SignedEvent} (h : ConsecutiveEvent x q e f)
    (hs : e.sign ≠ f.sign) (heJ : e.Within J) (hfJ : f.Within J) (heE : e.start ∈ E) :
    eventCount x (eventPrefix J e) (E.erase e.start) (q + 1) +
        eventCount x (eventSuffix J f) E (q + 1) = eventCount x J E (q + 1) ∧
    eventCount x (eventPrefix J e) (E.erase e.start) q +
        eventCount x (eventSuffix J f) E q + 1 = eventCount x J E q ∧
    lowerEventVolume x (eventPrefix J e) (E.erase e.start) (q + 1) +
        lowerEventVolume x (eventSuffix J f) E (q + 1) ≤ lowerEventVolume x J E (q + 1) := by
  exact ⟨eventCount_split_target h hs heJ hfJ, eventCount_split_source h hs heJ hfJ heE,
    lowerEventVolume_children_le (eventPrefix_within heJ) (eventSuffix_within hfJ)
      (opposite_children_disjoint h hs) (Finset.erase_subset _ _) (Finset.Subset.refl _) _⟩

/-- Public eligible coordinates in disjoint child carriers never exceed those
in the parent. This count includes idle positions, not just event starts. -/
theorem eligibleSize_children_le {H K J : M2.Window} {E F G : Finset ℕ}
    (hH : H.Within J) (hK : K.Within J) (hHK : H.hi ≤ K.lo)
    (hE : E ⊆ G) (hF : F ⊆ G) :
    M2.eligibleSize H E + M2.eligibleSize K F ≤ M2.eligibleSize J G := by
  have hd : Disjoint (M2.eligible H E) (M2.eligible K F) := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    obtain ⟨_, hlo, hhi⟩ := M2.mem_eligible.mp hi
    obtain ⟨_, hlo', hhi'⟩ := M2.mem_eligible.mp hi'
    omega
  have hsub : M2.eligible H E ∪ M2.eligible K F ⊆ M2.eligible J G := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨hiE, hlo, hhi⟩ := M2.mem_eligible.mp hi
      exact M2.mem_eligible.mpr ⟨hE hiE, hH.1.trans hlo, hhi.trans_le hH.2⟩
    · obtain ⟨hiF, hlo, hhi⟩ := M2.mem_eligible.mp hi
      exact M2.mem_eligible.mpr ⟨hF hiF, hK.1.trans hlo, hhi.trans_le hK.2⟩
  unfold M2.eligibleSize
  rw [← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card hsub

/-- The opposite-event split preserves the public-start budget, including
the left-only deletion of the first source event's eligibility. -/
theorem eligibleSize_opposite_split_le {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {E : Finset ℕ} {q : ℕ} {e f : SignedEvent} (h : ConsecutiveEvent x q e f)
    (hs : e.sign ≠ f.sign) (heJ : e.Within J) (hfJ : f.Within J) :
    M2.eligibleSize (eventPrefix J e) (E.erase e.start) +
      M2.eligibleSize (eventSuffix J f) E ≤ M2.eligibleSize J E :=
  eligibleSize_children_le (eventPrefix_within heJ) (eventSuffix_within hfJ)
    (opposite_children_disjoint h hs) (Finset.erase_subset _ _) (Finset.Subset.refl _)

end MonoidProduct.FixedHeight
