import MonoidProduct.Dyck.FixedHeight.EventSemantics
import MonoidProduct.Dyck.M2.ResetGeometryReindex

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact reindexing of physical event counts

A contiguous finite child is only an injective translation of original
physical coordinates. These identities account for its actual event count,
without granting access to an event-indexed oracle.
-/
namespace MonoidProduct.FixedHeight

/-- Translate a physical event while retaining its sign. -/
def SignedEvent.shift (s : ℕ) (e : SignedEvent) : SignedEvent :=
  ⟨s + e.start, s + e.finish, e.sign⟩

/-- Undo a physical translation for events starting at or beyond its origin. -/
def SignedEvent.unshift (s : ℕ) (e : SignedEvent) : SignedEvent :=
  ⟨e.start - s, e.finish - s, e.sign⟩

/-- Translation is injective on the signed physical event records. -/
theorem SignedEvent.shift_injective (s : ℕ) : Function.Injective (SignedEvent.shift s) := by
  intro e f h
  have hs := congrArg SignedEvent.start h
  have hf := congrArg SignedEvent.finish h
  have hb := congrArg SignedEvent.sign h
  cases e; cases f
  simp only [SignedEvent.shift] at *
  congr <;> omega

/-- Translation and its inverse cancel on genuine events above the origin. -/
theorem SignedEvent.shift_unshift (s : ℕ) (e : SignedEvent)
    (hs : s ≤ e.start) (he : e.start ≤ e.finish) :
    (e.unshift s).shift s = e := by
  cases e
  simp only [SignedEvent.shift, SignedEvent.unshift] at *
  congr <;> omega

/-- The recursively defined hierarchy commutes exactly with physical translation. -/
theorem isEvent_shift_iff (x : ℕ → LazyLetter) (s q : ℕ) (e : SignedEvent) :
    IsEvent (fun i => x (s + i)) q e ↔ IsEvent x q (e.shift s) := by
  induction q generalizing e with
  | zero => simp [isEvent_zero, SignedEvent.shift]
  | succ q ih =>
    constructor
    · rintro ⟨a, b, hab, hs, rfl⟩
      refine ⟨a.shift s, b.shift s, ⟨(ih a).mp hab.1, (ih b).mp hab.2.1,
        by have := hab.2.2.1; dsimp [SignedEvent.shift]; omega, ?_⟩, hs, rfl⟩
      intro g hg hag hgb
      have hgs : s ≤ g.start := by dsimp [SignedEvent.shift] at hag; omega
      have hundo := SignedEvent.shift_unshift s g hgs (event_start_le_finish hg)
      have hg' : IsEvent (fun i => x (s + i)) q (g.unshift s) :=
        (ih _).mpr (hundo.symm ▸ hg)
      exact hab.2.2.2 (g.unshift s) hg'
        (by dsimp [SignedEvent.unshift, SignedEvent.shift] at *; omega)
        (by dsimp [SignedEvent.unshift, SignedEvent.shift] at *; omega)
    · rintro ⟨a, b, hab, hs, heq⟩
      have hastart : a.start = s + e.start := by
        simpa [SignedEvent.shift, SignedEvent.hull] using (congrArg SignedEvent.start heq).symm
      have has : s ≤ a.start := by omega
      have hbs : s ≤ b.start := by have := hab.2.2.1; omega
      have ha := SignedEvent.shift_unshift s a has (event_start_le_finish hab.1)
      have hb := SignedEvent.shift_unshift s b hbs (event_start_le_finish hab.2.1)
      refine ⟨a.unshift s, b.unshift s,
        ⟨(ih _).mpr (ha.symm ▸ hab.1), (ih _).mpr (hb.symm ▸ hab.2.1),
          by have := hab.2.2.1; dsimp [SignedEvent.unshift]; omega, ?_⟩, hs, ?_⟩
      · intro g hg hag hgb
        exact hab.2.2.2 (g.shift s) ((ih g).mp hg)
          (by dsimp [SignedEvent.unshift, SignedEvent.shift] at *; omega)
          (by dsimp [SignedEvent.unshift, SignedEvent.shift] at *; omega)
      · apply SignedEvent.shift_injective s
        change e.shift s = ((a.unshift s).shift s).hull ((b.unshift s).shift s)
        rw [ha, hb]
        exact heq

/-- Event validity depends only on the original letters in its complete hull. -/
theorem isEvent_congr_on_hull {x y : ℕ → LazyLetter} (q : ℕ) (e : SignedEvent)
    (h : ∀ i, e.start ≤ i → i ≤ e.finish → x i = y i) :
    IsEvent x q e ↔ IsEvent y q e := by
  let J : M2.Window := ⟨e.start, e.finish + 1⟩
  have hJ : e.Within J := ⟨le_rfl, by dsimp [J]; omega⟩
  have hw : restrictWord x J = restrictWord y J := by
    funext i
    unfold restrictWord
    split_ifs with hi
    · have hi' := M2.mem_positions.mp hi
      exact h i hi'.1 (by dsimp [J] at hi'; omega)
    · rfl
  have hx := isEvent_restrict_iff x J q e
  have hy := isEvent_restrict_iff y J q e
  rw [hw] at hx
  simpa only [hJ, and_true] using hx.symm.trans hy

/-- The reindexed physical-window oracle retains precisely the shifted events. -/
theorem physicalWindowWord_event_iff (x : ℕ → LazyLetter) (J : M2.Window)
    (q : ℕ) (e : SignedEvent) (he : e.finish < J.length) :
    IsEvent (M2.extendWord (M2.physicalWindowWord x J)) q e ↔
      IsEvent x q (e.shift J.lo) := by
  rw [← isEvent_shift_iff]
  apply isEvent_congr_on_hull
  intro i _ hi
  exact M2.extend_physicalWindowWord (hi.trans_lt he)

/-- Every translated child event start corresponds to its original physical start. -/
theorem physicalWindowWord_eventStarts_iff (x : ℕ → LazyLetter) (J : M2.Window)
    (q i : ℕ) :
    i ∈ eventStarts (M2.extendWord (M2.physicalWindowWord x J)) (M2.hostWindow J.length) q ↔
      J.lo + i ∈ eventStarts x J q := by
  constructor
  · intro hi
    obtain ⟨e, he, hei, heJ⟩ := mem_eventStarts.mp hi
    have hefin : e.finish < J.length := heJ.2
    refine mem_eventStarts.mpr ⟨e.shift J.lo,
      (physicalWindowWord_event_iff x J q e hefin).mp he, ?_, ?_⟩
    · dsimp [SignedEvent.shift]; omega
    · refine ⟨by dsimp [SignedEvent.shift]; omega, ?_⟩
      dsimp [SignedEvent.shift, M2.Window.length] at *
      omega
  · intro hi
    obtain ⟨e, he, hei, heJ⟩ := mem_eventStarts.mp hi
    have hundo := SignedEvent.shift_unshift J.lo e heJ.1 (event_start_le_finish he)
    have hfin : (e.unshift J.lo).finish < J.length := by
      have := event_start_le_finish he
      dsimp [SignedEvent.unshift, M2.Window.length]
      obtain ⟨hlo, hhi⟩ := heJ
      omega
    refine mem_eventStarts.mpr ⟨e.unshift J.lo,
      (physicalWindowWord_event_iff x J q _ hfin).mpr (hundo.symm ▸ he), ?_, ?_⟩
    · dsimp [SignedEvent.unshift]; omega
    · exact ⟨Nat.zero_le _, hfin⟩

/-- Actual finite-word event count, with every physical start eligible. -/
noncomputable def finiteEventCount (q : ℕ) {n : ℕ} (x : Word n) : ℕ :=
  (eventStarts (M2.extendWord x) (M2.hostWindow n) q).card

/-- Zero actual count is exactly absence of complete physical events in the host. -/
theorem finiteEventCount_eq_zero_iff {n : ℕ} (q : ℕ) (x : Word n) :
    finiteEventCount q x = 0 ↔
      ¬ ∃ e, IsEvent (M2.extendWord x) q e ∧ e.Within (M2.hostWindow n) := by
  classical
  rw [finiteEventCount, Finset.card_eq_zero]
  constructor
  · intro hz
    rintro ⟨e, he, heJ⟩
    have hm : e.start ∈ eventStarts (M2.extendWord x) (M2.hostWindow n) q :=
      mem_eventStarts.mpr ⟨e, he, rfl, heJ⟩
    simpa [hz] using hm
  · intro hn
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨e, he, _, heJ⟩ := mem_eventStarts.mp hi
    exact hn ⟨e, he, heJ⟩

/-- Physical translation preserves the event count exactly at every hierarchy level. -/
theorem finiteEventCount_physicalWindowWord (x : ℕ → LazyLetter) (J : M2.Window) (q : ℕ) :
    finiteEventCount q (M2.physicalWindowWord x J) = (eventStarts x J q).card := by
  classical
  unfold finiteEventCount
  apply Finset.card_bij (fun i _ => J.lo + i)
  · intro i hi
    exact (physicalWindowWord_eventStarts_iff x J q i).mp hi
  · intro i hi j hj hij
    omega
  · intro j hj
    obtain ⟨e, he, hej, hlo, hhi⟩ := mem_eventStarts.mp hj
    have heq : J.lo + (j - J.lo) = j := by omega
    exact ⟨j - J.lo,
      (physicalWindowWord_eventStarts_iff x J q _).mpr (heq.symm ▸ hj), heq⟩

/-- Removing a selected event's entire hull strictly decreases the event
count in its strict physical prefix, at every level. -/
theorem eventStarts_before_card_lt {x : ℕ → LazyLetter} {J : M2.Window} {q : ℕ}
    {e : SignedEvent} (he : IsEvent x q e) (heJ : e.Within J) :
    (eventStarts x ⟨J.lo, e.start⟩ q).card < (eventStarts x J q).card := by
  classical
  have hsub : eventStarts x ⟨J.lo, e.start⟩ q ⊆ eventStarts x J q :=
    eventStarts_restrict (x := x) (H := ⟨J.lo, e.start⟩) (J := J) ⟨le_rfl,
      (event_start_le_finish he).trans (Nat.le_of_lt heJ.2)⟩ q
  have hmem : e.start ∈ eventStarts x J q := mem_eventStarts.mpr ⟨e, he, rfl, heJ⟩
  have hnot : e.start ∉ eventStarts x ⟨J.lo, e.start⟩ q := by
    intro h
    obtain ⟨f, hf, hs, hlo, hhi⟩ := mem_eventStarts.mp h
    have := event_start_le_finish hf
    dsimp at hhi
    omega
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hh => hnot (hh.symm ▸ hmem)⟩

/-- The strict physical suffix after a selected event likewise has fewer events. -/
theorem eventStarts_after_card_lt {x : ℕ → LazyLetter} {J : M2.Window} {q : ℕ}
    {e : SignedEvent} (he : IsEvent x q e) (heJ : e.Within J) :
    (eventStarts x ⟨e.finish + 1, J.hi⟩ q).card < (eventStarts x J q).card := by
  classical
  have hsub : eventStarts x ⟨e.finish + 1, J.hi⟩ q ⊆ eventStarts x J q :=
    eventStarts_restrict (x := x) (H := ⟨e.finish + 1, J.hi⟩) (J := J)
      ⟨by have := event_start_le_finish he; have := heJ.1; change J.lo ≤ e.finish + 1; omega,
      le_rfl⟩ q
  have hmem : e.start ∈ eventStarts x J q := mem_eventStarts.mpr ⟨e, he, rfl, heJ⟩
  have hnot : e.start ∉ eventStarts x ⟨e.finish + 1, J.hi⟩ q := by
    intro h
    obtain ⟨f, hf, hs, hlo, hhi⟩ := mem_eventStarts.mp h
    have := event_start_le_finish he
    dsimp at hlo
    omega
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hh => hnot (hh.symm ▸ hmem)⟩

end MonoidProduct.FixedHeight
