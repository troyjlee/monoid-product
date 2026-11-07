import MonoidProduct.Dyck.FixedHeight.GeneralEventAlgebra

set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace MonoidProduct.FixedHeight

/-- Height equals derivative depth: zero is precisely a nonempty iterated event list. -/
theorem general_signProduct_zero_iff (q : ℕ) (es : List SignedEvent) :
    signProduct q (es.map SignedEvent.sign) = DyckNF.zero ↔
      (eventDerivative^[q]) es ≠ [] := by
  induction q generalizing es with
  | zero => simpa using signProduct_zero_height (es.map SignedEvent.sign)
  | succ q ih =>
    rw [general_signProduct_zero_iff_junctions, ← eventDerivative_map_sign, ih,
      Function.iterate_succ_apply]

/-- Physical event enumeration is iteration of the physical derivative. -/
theorem physicalEvents_eq_iterate (x : ℕ → LazyLetter) (J : M2.Window) (q : ℕ) :
    physicalEvents x J q = (eventDerivative^[q]) (activeEvents x J) := by
  induction q with
  | zero => rfl
  | succ q ih => rw [physicalEvents, ih, Function.iterate_succ_apply']

/-- At every height an interval product vanishes exactly when it contains a
whole recursively defined event hull of that level. -/
theorem physicalProduct_q_zero_iff_event (q : ℕ) (x : ℕ → LazyLetter) (J : M2.Window) :
    physicalProduct q x J = DyckNF.zero ↔ ∃ e, IsEvent x q e ∧ e.Within J := by
  rw [physicalProduct_activeEvents, general_signProduct_zero_iff,
    ← physicalEvents_eq_iterate]
  have hlist : physicalEvents x J q ≠ [] ↔ ∃ e, e ∈ physicalEvents x J q := by
    cases physicalEvents x J q <;> simp
  rw [hlist]
  simp only [mem_physicalEvents]

/-- Event absence exactly certifies survival at the matching height. -/
theorem physicalProduct_q_ne_zero_iff_no_event (q : ℕ) (x : ℕ → LazyLetter) (J : M2.Window) :
    physicalProduct q x J ≠ DyckNF.zero ↔ ¬ ∃ e, IsEvent x q e ∧ e.Within J :=
  not_congr (physicalProduct_q_zero_iff_event q x J)

/-- A level-q hull is zero at height q, and deleting either physical
endpoint makes the interval nonzero. Idle interior positions are retained. -/
theorem event_q_minimal_zero {q : ℕ} {x : ℕ → LazyLetter} {e : SignedEvent}
    (he : IsEvent x q e) :
    physicalProduct q x ⟨e.start, e.finish + 1⟩ = DyckNF.zero ∧
      physicalProduct q x ⟨e.start + 1, e.finish + 1⟩ ≠ DyckNF.zero ∧
      physicalProduct q x ⟨e.start, e.finish⟩ ≠ DyckNF.zero := by
  refine ⟨(physicalProduct_q_zero_iff_event q x _).mpr ⟨e, he, le_rfl, by simp⟩, ?_, ?_⟩
  · rw [physicalProduct_q_ne_zero_iff_no_event q]
    rintro ⟨f, hf, hlo, hhi⟩
    have hstart : e.start < f.start := by dsimp at hlo; omega
    have hend := event_finish_strictMono he hf hstart
    dsimp at hhi
    omega
  · rw [physicalProduct_q_ne_zero_iff_no_event q]
    rintro ⟨f, hf, hlo, hhi⟩
    have hend := event_finish_mono he hf hlo
    dsimp at hhi
    omega

/-- Signed endpoint-minimal M_q zero on a closed physical interval. The
endpoint tests and three products are all properties of the original word. -/
def GeneralMinimalZeroHull (q : ℕ) (x : ℕ → LazyLetter) (e : SignedEvent) : Prop :=
  e.start ≤ e.finish ∧ x e.start = some e.sign ∧ x e.finish = some e.sign ∧
    physicalProduct q x ⟨e.start, e.finish + 1⟩ = DyckNF.zero ∧
    physicalProduct q x ⟨e.start + 1, e.finish + 1⟩ ≠ DyckNF.zero ∧
    physicalProduct q x ⟨e.start, e.finish⟩ ≠ DyckNF.zero

/-- Level-q events are exactly signed endpoint-minimal M_q-zero physical hulls. -/
theorem isEvent_q_iff_minimalZeroHull (q : ℕ) (x : ℕ → LazyLetter) (e : SignedEvent) :
    IsEvent x q e ↔ GeneralMinimalZeroHull q x e := by
  constructor
  · intro he
    exact ⟨event_start_le_finish he, (event_endpoint_signs he).1,
      (event_endpoint_signs he).2, event_q_minimal_zero he⟩
  · rintro ⟨horder, hstart, hfinish, hz, hl, hr⟩
    obtain ⟨f, hf, hfl, hfr⟩ := (physicalProduct_q_zero_iff_event q x _).mp hz
    have hs : f.start = e.start := by
      have hle : e.start ≤ f.start := hfl
      by_contra hne
      have hlt : e.start < f.start := by omega
      exact hl ((physicalProduct_q_zero_iff_event q x _).mpr
        ⟨f, hf, by dsimp; omega, hfr⟩)
    have he : f.finish = e.finish := by
      have hle : f.finish ≤ e.finish := by dsimp at hfr; omega
      by_contra hne
      have hlt : f.finish < e.finish := by omega
      exact hr ((physicalProduct_q_zero_iff_event q x _).mpr ⟨f, hf, hfl, hlt⟩)
    have hb : f.sign = e.sign := by
      apply Option.some.inj
      exact (event_endpoint_signs hf).1.symm.trans (hs ▸ hstart)
    have hfe : f = e := by cases f; cases e; simp_all
    exact hfe ▸ hf

/-- Two certified level-q events are consecutive precisely when the
open physical interval after the first start and before the second finish
has nonzero M_q product. Overlapping hulls are handled without an end cutoff. -/
theorem consecutiveEvent_q_iff_middle_nonzero {q : ℕ} {x : ℕ → LazyLetter}
    {e f : SignedEvent} (he : IsEvent x q e) (hf : IsEvent x q f)
    (hef : e.start < f.start) :
    ConsecutiveEvent x q e f ↔
      physicalProduct q x ⟨e.start + 1, f.finish⟩ ≠ DyckNF.zero := by
  rw [physicalProduct_q_ne_zero_iff_no_event q]
  constructor
  · intro h
    rintro ⟨g, hg, hlo, hhi⟩
    have heg : e.start < g.start := by dsimp at hlo; omega
    have hgf : g.start < f.start := by
      by_contra hn
      have hm := event_finish_mono hf hg (by omega)
      dsimp at hhi
      omega
    exact h.2.2.2 g hg heg hgf
  · intro h
    refine ⟨he, hf, hef, ?_⟩
    intro g hg heg hgf
    exact h ⟨g, hg, by dsimp; omega, event_finish_strictMono hg hf hgf⟩

/-- The complete pair-validity test uses two minimal-hull tests, start order,
and one lower-height product on the physical middle interval. -/
theorem consecutiveEvent_q_iff_products (q : ℕ) (x : ℕ → LazyLetter) (e f : SignedEvent) :
    ConsecutiveEvent x q e f ↔ GeneralMinimalZeroHull q x e ∧ GeneralMinimalZeroHull q x f ∧
      e.start < f.start ∧ physicalProduct q x ⟨e.start + 1, f.finish⟩ ≠ DyckNF.zero := by
  constructor
  · intro h
    exact ⟨(isEvent_q_iff_minimalZeroHull q x e).mp h.1,
      (isEvent_q_iff_minimalZeroHull q x f).mp h.2.1, h.2.2.1,
      (consecutiveEvent_q_iff_middle_nonzero h.1 h.2.1 h.2.2.1).mp h⟩
  · rintro ⟨he, hf, hef, hp⟩
    exact (consecutiveEvent_q_iff_middle_nonzero
      ((isEvent_q_iff_minimalZeroHull q x e).mpr he)
      ((isEvent_q_iff_minimalZeroHull q x f).mpr hf) hef).mpr hp

/-- END validity uses the actual host's right boundary and the first event's
start plus one, never its finish or an earlier capped-search boundary. -/
theorem isLastEvent_q_iff_products (q : ℕ) (x : ℕ → LazyLetter) (J : M2.Window) (e : SignedEvent) :
    IsLastEvent x J q e ↔ GeneralMinimalZeroHull q x e ∧ e.Within J ∧
      physicalProduct q x ⟨e.start + 1, J.hi⟩ ≠ DyckNF.zero := by
  rw [physicalProduct_q_ne_zero_iff_no_event q]
  constructor
  · rintro ⟨he, heJ, hlast⟩
    refine ⟨(isEvent_q_iff_minimalZeroHull q x e).mp he, heJ, ?_⟩
    rintro ⟨f, hf, hlo, hhi⟩
    have hgt : e.start < f.start := by dsimp at hlo; omega
    exact hlast f hf ⟨heJ.1.trans hgt.le, hhi⟩ hgt
  · rintro ⟨he, heJ, hn⟩
    refine ⟨(isEvent_q_iff_minimalZeroHull q x e).mpr he, heJ, ?_⟩
    intro f hf hfJ hef
    exact hn ⟨f, hf, by dsimp; omega, hfJ.2⟩


end MonoidProduct.FixedHeight
