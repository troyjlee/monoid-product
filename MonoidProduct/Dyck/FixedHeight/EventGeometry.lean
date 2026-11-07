import MonoidProduct.Dyck.FixedHeight.Events

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Exact physical restriction and counting for higher events

The carrier word is kept separate from the public eligible set. Physical
restriction suppresses letters outside a half-open window; it retains exactly
the events whose entire closed hull is contained in that window.
-/

namespace MonoidProduct.FixedHeight

/-- A closed event hull lies entirely in a half-open physical host. -/
def SignedEvent.Within (e : SignedEvent) (J : M2.Window) : Prop :=
  J.lo ≤ e.start ∧ e.finish < J.hi

/-- Restriction preserves physical indices and inserts identity outside the host. -/
def restrictWord (x : ℕ → M2.LazyLetter) (J : M2.Window) (i : ℕ) : M2.LazyLetter :=
  if i ∈ J.positions then x i else none

/-- Rebuilding any event level after physical restriction retains exactly
those original events whose complete closed hull is contained in the host. -/
theorem isEvent_restrict_iff (x : ℕ → M2.LazyLetter) (J : M2.Window) (q : ℕ)
    (e : SignedEvent) :
    IsEvent (restrictWord x J) q e ↔ IsEvent x q e ∧ e.Within J := by
  induction q generalizing e with
  | zero =>
      simp only [isEvent_zero, restrictWord, SignedEvent.Within]
      by_cases he : e.start ∈ J.positions
      · rw [ite_eq_left he]
        have he' := M2.mem_positions.mp he
        constructor
        · rintro ⟨h, hx⟩
          exact ⟨⟨h, hx⟩, he'.1, h ▸ he'.2⟩
        · exact fun h => h.1
      · rw [ite_eq_right he]
        constructor
        · intro h
          cases h.2
        · rintro ⟨⟨hf, hx⟩, hlo, hhi⟩
          exact False.elim (he (M2.mem_positions.mpr ⟨hlo, hf ▸ hhi⟩))
  | succ q ih =>
      constructor
      · rintro ⟨a, b, hab, hs, rfl⟩
        obtain ⟨ha, haJ⟩ := (ih a).mp hab.1
        obtain ⟨hb, hbJ⟩ := (ih b).mp hab.2.1
        refine ⟨⟨a, b, ⟨ha, hb, hab.2.2.1, ?_⟩, hs, rfl⟩, haJ.1, hbJ.2⟩
        intro g hg hag hgb
        have hgJ : g.Within J := ⟨haJ.1.trans (Nat.le_of_lt hag),
          (event_finish_strictMono hg hb hgb).trans hbJ.2⟩
        exact hab.2.2.2 g ((ih g).mpr ⟨hg, hgJ⟩) hag hgb
      · rintro ⟨⟨a, b, hab, hs, rfl⟩, heJ⟩
        have haJ : a.Within J := ⟨heJ.1,
          (event_finish_strictMono hab.1 hab.2.1 hab.2.2.1).trans heJ.2⟩
        have hbJ : b.Within J := ⟨heJ.1.trans (Nat.le_of_lt hab.2.2.1), heJ.2⟩
        refine ⟨a, b, ⟨(ih a).mpr ⟨hab.1, haJ⟩, (ih b).mpr ⟨hab.2.1, hbJ⟩,
          hab.2.2.1, ?_⟩, hs, rfl⟩
        intro g hg hag hgb
        exact hab.2.2.2 g ((ih g).mp hg).1 hag hgb

/-- The finite set of physical starts of level-`q` events fully in the host. -/
noncomputable def eventStarts (x : ℕ → M2.LazyLetter) (J : M2.Window) (q : ℕ) : Finset ℕ := by
  classical
  exact J.positions.filter fun i => ∃ e, IsEvent x q e ∧ e.start = i ∧ e.finish < J.hi

/-- Public eligibility selects event starts without altering the carrier word. -/
noncomputable def eligibleEventStarts (x : ℕ → M2.LazyLetter) (J : M2.Window)
    (E : Finset ℕ) (q : ℕ) : Finset ℕ := eventStarts x J q ∩ E

/-- The eligible event count `r_q`; level zero is the active eligible count. -/
noncomputable def eventCount (x : ℕ → M2.LazyLetter) (J : M2.Window)
    (E : Finset ℕ) (q : ℕ) : ℕ := (eligibleEventStarts x J E q).card

/-- Membership in the event-start set records an entire contained hull. -/
@[simp] theorem mem_eventStarts {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {q i : ℕ} : i ∈ eventStarts x J q ↔
      ∃ e, IsEvent x q e ∧ e.start = i ∧ e.Within J := by
  classical
  simp only [eventStarts, Finset.mem_filter, M2.mem_positions, SignedEvent.Within]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, e, he, hs, hf⟩
    exact ⟨e, he, hs, hs ▸ hlo, hf⟩
  · rintro ⟨e, he, hs, hlo, hhi⟩
    refine ⟨⟨hs ▸ hlo, ?_⟩, e, he, hs, hhi⟩
    have := event_start_le_finish he
    omega

/-- Eligible event membership is the conjunction of public eligibility and
an exact physical event, not an event in the compressed eligible word. -/
@[simp] theorem mem_eligibleEventStarts {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {E : Finset ℕ} {q i : ℕ} : i ∈ eligibleEventStarts x J E q ↔
      i ∈ E ∧ ∃ e, IsEvent x q e ∧ e.start = i ∧ e.Within J := by
  classical
  simp [eligibleEventStarts, and_comm]

/-- Restricting the host cannot create a new fully contained event. -/
theorem eventStarts_restrict {x : ℕ → M2.LazyLetter} {H J : M2.Window}
    (h : H.Within J) (q : ℕ) : eventStarts x H q ⊆ eventStarts x J q := by
  intro i hi
  obtain ⟨e, he, hs, hlo, hhi⟩ := mem_eventStarts.mp hi
  exact mem_eventStarts.mpr ⟨e, he, hs, h.1.trans hlo, hhi.trans_le h.2⟩

/-- Shrinking public eligibility, while keeping the carrier, decreases every
level's event count. -/
theorem eventCount_mono_eligible {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {E F : Finset ℕ} (h : E ⊆ F) (q : ℕ) : eventCount x J E q ≤ eventCount x J F q := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hiE, he⟩ := mem_eligibleEventStarts.mp hi
  exact mem_eligibleEventStarts.mpr ⟨h hiE, he⟩

/-- Shrinking the host, while keeping the eligibility set, decreases every
level's event count. -/
theorem eventCount_restrict {x : ℕ → M2.LazyLetter} {H J : M2.Window}
    {E : Finset ℕ} (h : H.Within J) (q : ℕ) : eventCount x H E q ≤ eventCount x J E q := by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_inter.mpr ⟨eventStarts_restrict h q (Finset.mem_inter.mp hi).1,
    (Finset.mem_inter.mp hi).2⟩

/-- Level-zero eligible events are exactly the original active eligible sites. -/
theorem eligibleEventStarts_zero (x : ℕ → M2.LazyLetter) (J : M2.Window) (E : Finset ℕ) :
    eligibleEventStarts x J E 0 = M2.eligibleActive x J E := by
  ext i
  simp only [mem_eligibleEventStarts, isEvent_zero, SignedEvent.Within,
    M2.mem_eligibleActive, M2.mem_eligible]
  constructor
  · rintro ⟨hiE, e, ⟨hf, hx⟩, hs, hlo, hhi⟩
    refine ⟨⟨hiE, hs ▸ hlo, ?_⟩, ?_⟩
    · omega
    · rw [← hs, hx]
      simp
  · rintro ⟨⟨hiE, hlo, hhi⟩, hx⟩
    cases hxi : x i with
    | none => exact False.elim (hx hxi)
    | some b => exact ⟨hiE, ⟨i, i, b⟩, ⟨rfl, hxi⟩, rfl, hlo, hhi⟩

/-- Level-zero count is the active count on public eligible physical sites. -/
theorem eventCount_zero (x : ℕ → M2.LazyLetter) (J : M2.Window) (E : Finset ℕ) :
    eventCount x J E 0 = M2.activeEligibleCount x J E := by
  rw [eventCount, eligibleEventStarts_zero]
  rfl

/-- Level-one events are precisely the equal-sign consecutive active pairs. -/
theorem isEvent_one_iff {x : ℕ → M2.LazyLetter} {e : SignedEvent} :
    IsEvent x 1 e ↔ M2.ConsecutiveActive x e.start e.finish ∧
      x e.start = some e.sign ∧ x e.finish = some e.sign := by
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hab, hgap⟩, hs, rfl⟩
    obtain ⟨haf, hax⟩ := ha
    obtain ⟨hbf, hbx⟩ := hb
    dsimp [SignedEvent.hull]
    refine ⟨⟨by omega, by simp [hax], by simp [hbf, hbx], ?_⟩, hax, ?_⟩
    · intro t hat htb
      cases hxt : x t with
      | none => rfl
      | some s =>
          exact False.elim (hgap ⟨t, t, s⟩ ⟨rfl, hxt⟩ hat (by dsimp; omega))
    · simpa [hbf, ← hs] using hbx
  · rintro ⟨⟨hef, hxe, hxf, hgap⟩, he, hf⟩
    refine ⟨⟨e.start, e.start, e.sign⟩, ⟨e.finish, e.finish, e.sign⟩,
      ⟨⟨rfl, he⟩, ⟨rfl, hf⟩, hef, ?_⟩, rfl, ?_⟩
    · intro g hg heg hgf
      have hx := hgap g.start heg hgf
      have hbad := hx.symm.trans hg.2
      cases hbad
    · cases e
      rfl

/-- Level-one eligible events coincide with the established physical reset set. -/
theorem eligibleEventStarts_one (x : ℕ → M2.LazyLetter) (J : M2.Window) (E : Finset ℕ) :
    eligibleEventStarts x J E 1 = M2.eligibleResets x J E := by
  ext i
  rw [mem_eligibleEventStarts, M2.mem_eligibleResets]
  constructor
  · rintro ⟨hiE, e, he, hs, hlo, hhi⟩
    obtain ⟨hp, hxe, hxf⟩ := isEvent_one_iff.mp he
    subst i
    exact ⟨M2.mem_eligible.mpr ⟨hiE, hlo, hp.1.trans hhi⟩, e.finish,
      M2.mem_positions.mpr ⟨hlo.trans (Nat.le_of_lt hp.1), hhi⟩, hp, hxe.trans hxf.symm⟩
  · rintro ⟨hi, j, hj, hp, hs⟩
    obtain ⟨hiE, hlo, hhi⟩ := M2.mem_eligible.mp hi
    have hj' := M2.mem_positions.mp hj
    cases hxi : x i with
    | none => exact False.elim (hp.2.1 hxi)
    | some b =>
        refine ⟨hiE, ⟨i, j, b⟩, isEvent_one_iff.mpr ⟨hp, hxi, ?_⟩,
          rfl, hlo, hj'.2⟩
        exact hs ▸ hxi

/-- The higher-event count extends the existing reset count exactly. -/
theorem eventCount_one (x : ℕ → M2.LazyLetter) (J : M2.Window) (E : Finset ℕ) :
    eventCount x J E 1 = M2.eligibleResetCount x J E := by
  rw [eventCount, eligibleEventStarts_one]
  rfl

/-- Every target start is also a source start at the preceding level. -/
theorem eventStarts_succ_subset (x : ℕ → M2.LazyLetter) (J : M2.Window) (q : ℕ) :
    eventStarts x J (q + 1) ⊆ eventStarts x J q := by
  intro i hi
  obtain ⟨e, he, hei, heJ⟩ := mem_eventStarts.mp hi
  obtain ⟨a, b, hab, hs, rfl⟩ := he
  exact mem_eventStarts.mpr ⟨a, hab.1, hei, heJ.1,
    (event_finish_strictMono hab.1 hab.2.1 hab.2.2.1).trans heJ.2⟩

/-- The target event count is at most its source event count, using the same
public eligible starts and physical carrier. -/
theorem eventCount_succ_le (x : ℕ → M2.LazyLetter) (J : M2.Window)
    (E : Finset ℕ) (q : ℕ) : eventCount x J E (q + 1) ≤ eventCount x J E q := by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_inter.mpr ⟨eventStarts_succ_subset x J q (Finset.mem_inter.mp hi).1,
    (Finset.mem_inter.mp hi).2⟩

/-- At every level the eligible event count is bounded by the public eligible
coordinate count, including idle carrier positions. -/
theorem eventCount_le_eligibleSize (x : ℕ → M2.LazyLetter) (J : M2.Window)
    (E : Finset ℕ) (q : ℕ) : eventCount x J E q ≤ M2.eligibleSize J E := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hiE, e, he, hei, heJ⟩ := mem_eligibleEventStarts.mp hi
  exact M2.mem_eligible.mpr ⟨hiE, hei ▸ heJ.1,
    hei ▸ (event_start_le_finish he).trans_lt heJ.2⟩

end MonoidProduct.FixedHeight
