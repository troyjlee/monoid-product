import MonoidProduct.Dyck.FixedHeight.GeneralEventSemantics
import MonoidProduct.Dyck.FixedHeight.EventTwoSearchSpec
import MonoidProduct.Dyck.FixedHeight.EligibleLiftLabels

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Canonical physical first-event semantics and retained-overlap cuts -/
namespace MonoidProduct.FixedHeight

/-- The first event's right endpoint is the exact first height-q zero prefix boundary. -/
theorem FirstEventIn.general_prefix_threshold {q : ℕ}
    {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {e : SignedEvent} (he : FirstEventIn x J q e) (t : ℕ) :
    physicalProduct q x ⟨J.lo,t⟩ = DyckNF.zero ↔ e.finish+1 ≤ t := by
  rw [physicalProduct_q_zero_iff_event]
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
suffix boundary. The proof uses actual endpoint-minimal height-q products. -/
theorem FirstEventIn.general_suffix_threshold {q : ℕ}
    {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {e : SignedEvent} (he : FirstEventIn x J q e) (t : ℕ) :
    physicalProduct q x ⟨t,e.finish+1⟩ = DyckNF.zero ↔ t ≤ e.start := by
  rw [physicalProduct_q_zero_iff_event]
  constructor
  · rintro ⟨f,hf,hfl,hfr⟩
    by_contra hn
    have hs : e.start < f.start := by dsimp at hfl; omega
    have hm := event_finish_strictMono he.1 hf hs
    dsimp at hfr
    omega
  · intro ht
    exact ⟨e,he.1,ht,by dsimp; omega⟩

/-- Canonical finite output of the complete height-q physical hull search. -/
noncomputable def generalEventSearchSpec (q : ℕ) {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n)
    (x : Word n) : Option (SourceHull n) := by
  classical
  exact if h : ∃ e, FirstEventIn (M2.extendWord x) J q e then
    let e := h.choose
    have he := h.choose_spec
    some (⟨e.start, (event_start_le_finish he.1).trans_lt (he.2.1.2.trans_le hhi)⟩,
      ⟨e.finish, he.2.1.2.trans_le hhi⟩,e.sign)
  else none

/-- Any canonical physical first event is the exact finite finder specification. -/
theorem generalEventSearchSpec_of_first (q : ℕ) {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n)
    (x : Word n) (e : SourceHull n) (he : FirstEventIn (M2.extendWord x) J q e.event) :
    generalEventSearchSpec q J hhi x = some e := by
  classical
  unfold generalEventSearchSpec
  rw [dif_pos ⟨e.event,he⟩]
  dsimp only
  apply congrArg some
  have hh := (show ∃ e, FirstEventIn (M2.extendWord x) J q e from ⟨e.event,he⟩).choose_spec
  have hu := hh.unique he
  apply Prod.ext
  · exact Fin.ext (congrArg SignedEvent.start hu)
  · apply Prod.ext
    · exact Fin.ext (congrArg SignedEvent.finish hu)
    · exact congrArg SignedEvent.sign hu

/-- NONE is equivalent to absence of every physical height-q event in the host. -/
theorem generalEventSearchSpec_none (q : ℕ) {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n)
    (x : Word n) : generalEventSearchSpec q J hhi x = none ↔
      ¬∃ e, IsEvent (M2.extendWord x) q e ∧ e.Within J := by
  classical
  unfold generalEventSearchSpec
  split_ifs with h
  · simp only [Option.some_ne_none, false_iff, not_not]
    exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1⟩
  · simp only [true_iff]
    exact fun he => h (exists_firstEventIn he)

/-- Every non-NONE canonical output is a genuine first physical height-q event. -/
theorem generalEventSearchSpec_some (q : ℕ) {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n)
    (x : Word n) (e : SourceHull n) (he : generalEventSearchSpec q J hhi x = some e) :
    FirstEventIn (M2.extendWord x) J q e.event := by
  classical
  unfold generalEventSearchSpec at he
  split_ifs at he with h
  · have hh := h.choose_spec
    have hv := Option.some.inj he
    subst e
    exact hh

end MonoidProduct.FixedHeight
