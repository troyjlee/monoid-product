import MonoidProduct.Dyck.FixedHeight.EventSemanticsQueries
import MonoidProduct.Dyck.FixedHeight.EligibleLiftLabels

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Canonical physical first-event semantics and retained-overlap cuts -/
namespace MonoidProduct.FixedHeight

/-- A genuine event in the host whose start precedes all other contained events. -/
def FirstEventIn (x : ℕ → M2.LazyLetter) (J : M2.Window) (q : ℕ) (e : SignedEvent) : Prop :=
  IsEvent x q e ∧ e.Within J ∧ ∀ f, IsEvent x q f → f.Within J → e.start ≤ f.start

/-- Every nonempty finite physical event family has a canonical first member. -/
theorem exists_firstEventIn {x : ℕ → M2.LazyLetter} {J : M2.Window} {q : ℕ}
    (h : ∃ e, IsEvent x q e ∧ e.Within J) : ∃ e, FirstEventIn x J q e := by
  classical
  have hn : (eventStarts x J q).Nonempty := by
    obtain ⟨e,he,heJ⟩ := h
    exact ⟨e.start,mem_eventStarts.mpr ⟨e,he,rfl,heJ⟩⟩
  obtain ⟨e,he,hs,heJ⟩ := mem_eventStarts.mp (Finset.min'_mem _ hn)
  refine ⟨e,he,heJ,fun f hf hfJ => ?_⟩
  rw [hs]
  exact Finset.min'_le _ _ (mem_eventStarts.mpr ⟨f,hf,rfl,hfJ⟩)

/-- The first physical event is unique, including its sign and both endpoints. -/
theorem FirstEventIn.unique {x : ℕ → M2.LazyLetter} {J : M2.Window} {q : ℕ}
    {e f : SignedEvent} (he : FirstEventIn x J q e) (hf : FirstEventIn x J q f) : e = f :=
  event_start_injective he.1 hf.1 (Nat.le_antisymm (he.2.2 f hf.1 hf.2.1) (hf.2.2 e he.1 he.2.1))

/-- A positive-level event has distinct physical endpoints. -/
theorem event_start_lt_finish_succ {x : ℕ → M2.LazyLetter} {q : ℕ} {e : SignedEvent}
    (he : IsEvent x (q+1) e) : e.start < e.finish := by
  obtain ⟨a,b,hab,_,rfl⟩ := he
  exact hab.2.2.1.trans_le (event_start_le_finish hab.2.1)

/-- The first event's right endpoint is the exact first M₂-zero prefix boundary. -/
theorem FirstEventIn.two_prefix_threshold {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {e : SignedEvent} (he : FirstEventIn x J 2 e) (t : ℕ) :
    physicalProduct 2 x ⟨J.lo,t⟩ = DyckNF.zero ↔ e.finish+1 ≤ t := by
  rw [physicalProduct_two_zero_iff_event]
  constructor
  · rintro ⟨f,hf,hfl,hfr⟩
    by_contra hn
    have hfJ : f.Within J := ⟨hfl,by dsimp at hfr; have := he.2.1.2; omega⟩
    have hm := event_finish_mono he.1 hf (he.2.2 f hf hfJ)
    dsimp at hfr
    omega
  · intro ht
    exact ⟨e,he.1,he.2.1.1,by dsimp; omega⟩

/-- At the first zero prefix, the event's left endpoint is the exact last zero
suffix boundary. The proof uses actual endpoint-minimal M₂ products. -/
theorem FirstEventIn.two_suffix_threshold {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {e : SignedEvent} (he : FirstEventIn x J 2 e) (t : ℕ) :
    physicalProduct 2 x ⟨t,e.finish+1⟩ = DyckNF.zero ↔ t ≤ e.start := by
  rw [physicalProduct_two_zero_iff_event]
  constructor
  · rintro ⟨f,hf,hfl,hfr⟩
    by_contra hn
    have hs : e.start < f.start := by dsimp at hfl; omega
    have hm := event_finish_strictMono he.1 hf hs
    dsimp at hfr
    omega
  · intro ht
    exact ⟨e,he.1,ht,by dsimp; omega⟩

/-- The prefix ending just after the first event's start has nonzero M₂ product,
so it can be lifted exactly to M₃ before retaining the overlapping suffix. -/
theorem FirstEventIn.two_retained_prefix_nonzero {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {e : SignedEvent} (he : FirstEventIn x J 2 e) :
    physicalProduct 2 x ⟨J.lo,e.start+1⟩ ≠ DyckNF.zero := by
  intro hz
  have hh := (he.two_prefix_threshold (e.start+1)).mp hz
  have := event_start_lt_finish_succ (q:=1) he.1
  omega

/-- Canonical finite output of the complete level-two physical hull search. -/
noncomputable def eventTwoSearchSpec {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n)
    (x : Word n) : Option (SourceHull n) := by
  classical
  exact if h : ∃ e, FirstEventIn (M2.extendWord x) J 2 e then
    let e := h.choose
    have he := h.choose_spec
    some (⟨e.start, (event_start_le_finish he.1).trans_lt (he.2.1.2.trans_le hhi)⟩,
      ⟨e.finish, he.2.1.2.trans_le hhi⟩,e.sign)
  else none

/-- Any canonical physical first event is the exact finite finder specification. -/
theorem eventTwoSearchSpec_of_first {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n)
    (x : Word n) (e : SourceHull n) (he : FirstEventIn (M2.extendWord x) J 2 e.event) :
    eventTwoSearchSpec J hhi x = some e := by
  classical
  unfold eventTwoSearchSpec
  rw [dif_pos ⟨e.event,he⟩]
  dsimp only
  apply congrArg some
  have hh := (show ∃ e, FirstEventIn (M2.extendWord x) J 2 e from ⟨e.event,he⟩).choose_spec
  have hu := hh.unique he
  apply Prod.ext
  · exact Fin.ext (congrArg SignedEvent.start hu)
  · apply Prod.ext
    · exact Fin.ext (congrArg SignedEvent.finish hu)
    · exact congrArg SignedEvent.sign hu

/-- NONE is equivalent to absence of every physical level-two event in the host. -/
theorem eventTwoSearchSpec_none {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n)
    (x : Word n) : eventTwoSearchSpec J hhi x = none ↔
      ¬∃ e, IsEvent (M2.extendWord x) 2 e ∧ e.Within J := by
  classical
  unfold eventTwoSearchSpec
  split_ifs with h
  · simp only [Option.some_ne_none, false_iff, not_not]
    exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1⟩
  · simp only [true_iff]
    exact fun he => h (exists_firstEventIn he)

/-- Every non-NONE canonical output is a genuine first physical level-two event. -/
theorem eventTwoSearchSpec_some {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n)
    (x : Word n) (e : SourceHull n) (he : eventTwoSearchSpec J hhi x = some e) :
    FirstEventIn (M2.extendWord x) J 2 e.event := by
  classical
  unfold eventTwoSearchSpec at he
  split_ifs at he with h
  · have hh := h.choose_spec
    have hv := Option.some.inj he
    subst e
    exact hh

end MonoidProduct.FixedHeight
