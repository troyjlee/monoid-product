import MonoidProduct.Dyck.FixedHeight.EventSemanticsLists
import MonoidProduct.Dyck.FixedHeight.EventEnd

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact level-two event and physical-product semantics

The twice-derived physical event list is connected to the independently proved
midpoint product identities. Thus all semantic bridges here are theorems about
the actual recursively defined events, not assumptions about an event oracle.
-/
namespace MonoidProduct.FixedHeight

private theorem signs_active_product (k : ℕ) (x : ℕ → LazyLetter) (is : List ℕ) :
    ((is.map fun i => lazyLetter k (x i)).prod) =
      signProduct k ((is.filterMap fun i => (x i).map fun b =>
        (⟨i, i, b⟩ : SignedEvent)).map SignedEvent.sign) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    cases hx : x i with
    | none => simpa [hx, lazyLetter, signProduct] using ih
    | some b => simpa [hx, lazyLetter, signProduct] using congrArg (dyckLetter k b * ·) ih

/-- Removing identity letters for a mathematical sign list leaves the exact
physical interval product unchanged. No algorithm queries this sign list. -/
theorem physicalProduct_activeEvents (k : ℕ) (x : ℕ → LazyLetter) (J : M2.Window) :
    physicalProduct k x J = signProduct k ((activeEvents x J).map SignedEvent.sign) :=
  signs_active_product k x _

/-- The twice-derived event signs are exactly the twice-derived junction word. -/
theorem physicalEvents_two_signs (x : ℕ → LazyLetter) (J : M2.Window) :
    (physicalEvents x J 2).map SignedEvent.sign =
      junctions (junctions ((activeEvents x J).map SignedEvent.sign)) := by
  simp only [physicalEvents, eventDerivative_map_sign]

/-- An arbitrary physical interval has M₂ product zero precisely when it
contains a level-two event with its entire original physical hull. -/
theorem physicalProduct_two_zero_iff_event (x : ℕ → LazyLetter) (J : M2.Window) :
    physicalProduct 2 x J = DyckNF.zero ↔ ∃ e, IsEvent x 2 e ∧ e.Within J := by
  rw [physicalProduct_activeEvents, signProduct_two_zero_iff, ← physicalEvents_two_signs]
  have hlist : (physicalEvents x J 2).map SignedEvent.sign ≠ [] ↔
      ∃ e, e ∈ physicalEvents x J 2 := by
    cases physicalEvents x J 2 <;> simp
  rw [hlist]
  simp only [mem_physicalEvents]

/-- Absence of level-two events is exactly survival of the lower M₂ product. -/
theorem physicalProduct_two_ne_zero_iff_no_event (x : ℕ → LazyLetter) (J : M2.Window) :
    physicalProduct 2 x J ≠ DyckNF.zero ↔ ¬ ∃ e, IsEvent x 2 e ∧ e.Within J :=
  not_congr (physicalProduct_two_zero_iff_event x J)

/-- Every recursively defined event has active endpoints of its own sign. -/
theorem event_endpoint_signs {x : ℕ → LazyLetter} {q : ℕ} {e : SignedEvent}
    (he : IsEvent x q e) : x e.start = some e.sign ∧ x e.finish = some e.sign := by
  induction q generalizing e with
  | zero => exact ⟨he.2, by simpa [he.1] using he.2⟩
  | succ q ih =>
    obtain ⟨a, b, hab, hs, rfl⟩ := he
    exact ⟨(ih hab.1).1, by simpa [SignedEvent.hull, ← hs] using (ih hab.2.1).2⟩

/-- A level-two hull is zero at height two, and deleting either physical
endpoint makes the interval nonzero. Idle interior positions are retained. -/
theorem event_two_minimal_zero {x : ℕ → LazyLetter} {e : SignedEvent}
    (he : IsEvent x 2 e) :
    physicalProduct 2 x ⟨e.start, e.finish + 1⟩ = DyckNF.zero ∧
      physicalProduct 2 x ⟨e.start + 1, e.finish + 1⟩ ≠ DyckNF.zero ∧
      physicalProduct 2 x ⟨e.start, e.finish⟩ ≠ DyckNF.zero := by
  refine ⟨(physicalProduct_two_zero_iff_event x _).mpr ⟨e, he, le_rfl, by simp⟩, ?_, ?_⟩
  · rw [physicalProduct_two_ne_zero_iff_no_event]
    rintro ⟨f, hf, hlo, hhi⟩
    have hstart : e.start < f.start := by dsimp at hlo; omega
    have hend := event_finish_strictMono he hf hstart
    dsimp at hhi
    omega
  · rw [physicalProduct_two_ne_zero_iff_no_event]
    rintro ⟨f, hf, hlo, hhi⟩
    have hend := event_finish_mono he hf hlo
    dsimp at hhi
    omega

/-- Signed endpoint-minimal M₂ zero on a closed physical interval. The
endpoint tests and three products are all properties of the original word. -/
def MinimalZeroHull (x : ℕ → LazyLetter) (e : SignedEvent) : Prop :=
  e.start ≤ e.finish ∧ x e.start = some e.sign ∧ x e.finish = some e.sign ∧
    physicalProduct 2 x ⟨e.start, e.finish + 1⟩ = DyckNF.zero ∧
    physicalProduct 2 x ⟨e.start + 1, e.finish + 1⟩ ≠ DyckNF.zero ∧
    physicalProduct 2 x ⟨e.start, e.finish⟩ ≠ DyckNF.zero

/-- Level-two events are exactly signed endpoint-minimal M₂-zero physical hulls. -/
theorem isEvent_two_iff_minimalZeroHull (x : ℕ → LazyLetter) (e : SignedEvent) :
    IsEvent x 2 e ↔ MinimalZeroHull x e := by
  constructor
  · intro he
    exact ⟨event_start_le_finish he, (event_endpoint_signs he).1,
      (event_endpoint_signs he).2, event_two_minimal_zero he⟩
  · rintro ⟨horder, hstart, hfinish, hz, hl, hr⟩
    obtain ⟨f, hf, hfl, hfr⟩ := (physicalProduct_two_zero_iff_event x _).mp hz
    have hs : f.start = e.start := by
      have hle : e.start ≤ f.start := hfl
      by_contra hne
      have hlt : e.start < f.start := by omega
      exact hl ((physicalProduct_two_zero_iff_event x _).mpr
        ⟨f, hf, by dsimp; omega, hfr⟩)
    have he : f.finish = e.finish := by
      have hle : f.finish ≤ e.finish := by dsimp at hfr; omega
      by_contra hne
      have hlt : f.finish < e.finish := by omega
      exact hr ((physicalProduct_two_zero_iff_event x _).mpr ⟨f, hf, hfl, hlt⟩)
    have hb : f.sign = e.sign := by
      apply Option.some.inj
      exact (event_endpoint_signs hf).1.symm.trans (hs ▸ hstart)
    have hfe : f = e := by cases f; cases e; simp_all
    exact hfe ▸ hf

/-- The actual recursive level-two hull acts as the claimed rank-one M₃ map. -/
theorem event_two_product_singleton {x : ℕ → LazyLetter} {e : SignedEvent}
    (he : IsEvent x 2 e) :
    physicalProduct 3 x ⟨e.start, e.finish + 1⟩ =
      singleton (hullInputThree e.sign) (hullOutputThree e.sign) := by
  obtain ⟨hz, hl, hr⟩ := event_two_minimal_zero he
  obtain ⟨b, hi, hj, hp⟩ := physical_minimalZero_singleton x e.start e.finish
    (event_start_le_finish he) hz hl hr
  have hb : b = e.sign := Option.some.inj (hi.symm.trans (event_endpoint_signs he).1)
  simpa only [hb] using hp

/-- On a physical event-free piece, the available M₂ full product reconstructs
its M₃ full product exactly. -/
theorem physicalProduct_three_of_no_event_two (x : ℕ → LazyLetter) (J : M2.Window)
    (h : ¬ ∃ e, IsEvent x 2 e ∧ e.Within J) :
    physicalProduct 3 x J = liftTwo (physicalProduct 2 x J) :=
  physicalProduct_three_of_two_ne_zero x J
    ((physicalProduct_two_ne_zero_iff_no_event x J).mpr h)

/-- Two certified level-two events are consecutive precisely when the
open physical interval after the first start and before the second finish
has nonzero M₂ product. Overlapping hulls are handled without an end cutoff. -/
theorem consecutiveEvent_two_iff_middle_nonzero {x : ℕ → LazyLetter}
    {e f : SignedEvent} (he : IsEvent x 2 e) (hf : IsEvent x 2 f)
    (hef : e.start < f.start) :
    ConsecutiveEvent x 2 e f ↔
      physicalProduct 2 x ⟨e.start + 1, f.finish⟩ ≠ DyckNF.zero := by
  rw [physicalProduct_two_ne_zero_iff_no_event]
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
theorem consecutiveEvent_two_iff_products (x : ℕ → LazyLetter) (e f : SignedEvent) :
    ConsecutiveEvent x 2 e f ↔ MinimalZeroHull x e ∧ MinimalZeroHull x f ∧
      e.start < f.start ∧ physicalProduct 2 x ⟨e.start + 1, f.finish⟩ ≠ DyckNF.zero := by
  constructor
  · intro h
    exact ⟨(isEvent_two_iff_minimalZeroHull x e).mp h.1,
      (isEvent_two_iff_minimalZeroHull x f).mp h.2.1, h.2.2.1,
      (consecutiveEvent_two_iff_middle_nonzero h.1 h.2.1 h.2.2.1).mp h⟩
  · rintro ⟨he, hf, hef, hp⟩
    exact (consecutiveEvent_two_iff_middle_nonzero
      ((isEvent_two_iff_minimalZeroHull x e).mpr he)
      ((isEvent_two_iff_minimalZeroHull x f).mpr hf) hef).mpr hp

/-- END validity uses the actual host's right boundary and the first event's
start plus one, never its finish or an earlier capped-search boundary. -/
theorem isLastEvent_two_iff_products (x : ℕ → LazyLetter) (J : M2.Window) (e : SignedEvent) :
    IsLastEvent x J 2 e ↔ MinimalZeroHull x e ∧ e.Within J ∧
      physicalProduct 2 x ⟨e.start + 1, J.hi⟩ ≠ DyckNF.zero := by
  rw [physicalProduct_two_ne_zero_iff_no_event]
  constructor
  · rintro ⟨he, heJ, hlast⟩
    refine ⟨(isEvent_two_iff_minimalZeroHull x e).mp he, heJ, ?_⟩
    rintro ⟨f, hf, hlo, hhi⟩
    have hgt : e.start < f.start := by dsimp at hlo; omega
    exact hlast f hf ⟨heJ.1.trans hgt.le, hhi⟩ hgt
  · rintro ⟨he, heJ, hn⟩
    refine ⟨(isEvent_two_iff_minimalZeroHull x e).mpr he, heJ, ?_⟩
    intro f hf hfJ hef
    exact hn ⟨f, hf, by dsimp; omega, hfJ.2⟩

end MonoidProduct.FixedHeight
