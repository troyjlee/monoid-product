import MonoidProduct.Dyck.FixedHeight.EventGeometry
import MonoidProduct.Dyck.FixedHeight.EventSemanticsAlgebra

set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace MonoidProduct.FixedHeight

/-- Adjacent equal-sign events generate the next physical event list. -/
def eventDerivative : List SignedEvent → List SignedEvent
  | [] => []
  | [_] => []
  | a :: b :: xs => (if a.sign = b.sign then [a.hull b] else []) ++
      eventDerivative (b :: xs)

/-- Active singletons in increasing physical position, without compressing indices. -/
def activeEvents (x : ℕ → M2.LazyLetter) (J : M2.Window) : List SignedEvent :=
  (List.range' J.lo J.length).filterMap fun i => (x i).map fun b => ⟨i, i, b⟩

/-- Iterated physical derivatives of the active singleton list. -/
def physicalEvents (x : ℕ → M2.LazyLetter) (J : M2.Window) : ℕ → List SignedEvent
  | 0 => activeEvents x J
  | q + 1 => eventDerivative (physicalEvents x J q)

/-- Adjacent elements of a list, with their order retained. -/
def ListNeighbors (a b : SignedEvent) (xs : List SignedEvent) : Prop :=
  ∃ pre post, xs = pre ++ a :: b :: post

private theorem neighbors_cons {a b c : SignedEvent} {xs : List SignedEvent} :
    ListNeighbors a b (c :: xs) ↔ (a = c ∧ ∃ post, xs = b :: post) ∨
      ListNeighbors a b xs := by
  constructor
  · rintro ⟨pre, post, h⟩
    cases pre with
    | nil => simp only [List.nil_append, List.cons.injEq] at h; exact Or.inl ⟨h.1.symm, post, h.2⟩
    | cons d pre =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact Or.inr ⟨pre, post, h.2⟩
  · rintro (⟨rfl, post, rfl⟩ | ⟨pre, post, rfl⟩)
    · exact ⟨[], post, rfl⟩
    · exact ⟨c :: pre, post, rfl⟩

private theorem neighbors_mem {a b : SignedEvent} {xs : List SignedEvent}
    (h : ListNeighbors a b xs) : a ∈ xs ∧ b ∈ xs := by
  obtain ⟨pre, post, rfl⟩ := h
  simp

/-- Derivative membership records an equal-sign adjacent pair in the source list. -/
theorem mem_eventDerivative {e : SignedEvent} {xs : List SignedEvent} :
    e ∈ eventDerivative xs ↔ ∃ a b, ListNeighbors a b xs ∧
      a.sign = b.sign ∧ e = a.hull b := by
  induction xs with
  | nil => simp [eventDerivative, ListNeighbors]
  | cons c xs ih =>
      cases xs with
      | nil =>
          simp only [eventDerivative, List.not_mem_nil, false_iff]
          rintro ⟨a, b, ⟨pre, post, h⟩, _, _⟩
          have := congrArg List.length h
          simp at this
          omega
      | cons d xs =>
        simp only [eventDerivative, List.mem_append, ih]
        constructor
        · rintro (h | ⟨a, b, hab, hs, he⟩)
          · split_ifs at h with hs
            · simp only [List.mem_singleton] at h
              exact ⟨c, d, ⟨[], xs, rfl⟩, hs, h⟩
            · simp at h
          · exact ⟨a, b, neighbors_cons.mpr (Or.inr hab), hs, he⟩
        · rintro ⟨a, b, hab, hs, he⟩
          rcases neighbors_cons.mp hab with ⟨rfl, post, hp⟩ | hab
          · have hb : b = d := (List.cons.inj hp).1.symm
            subst b
            exact Or.inl (by simp [hs, he])
          · exact Or.inr ⟨a, b, hab, hs, he⟩

/-- Every derivative start comes from a source event start. -/
theorem derivative_start_mem {e : SignedEvent} {xs : List SignedEvent}
    (h : e ∈ eventDerivative xs) : ∃ a ∈ xs, e.start = a.start := by
  obtain ⟨a, b, hab, _, rfl⟩ := mem_eventDerivative.mp h
  exact ⟨a, (neighbors_mem hab).1, rfl⟩

/-- Strict physical start order is preserved by derivation. -/
theorem eventDerivative_pairwise {xs : List SignedEvent}
    (h : xs.Pairwise (fun a b => a.start < b.start)) :
    (eventDerivative xs).Pairwise (fun a b => a.start < b.start) := by
  induction xs with
  | nil => simp [eventDerivative]
  | cons a xs ih =>
      cases xs with
      | nil => simp [eventDerivative]
      | cons b xs =>
          obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h
          have hi := ih ht
          simp only [eventDerivative]
          split_ifs with hs
          · simp only [List.singleton_append, List.pairwise_cons]
            refine ⟨?_, hi⟩
            intro e he
            obtain ⟨c, hc, hsc⟩ := derivative_start_mem he
            simpa only [SignedEvent.hull, hsc] using ha c hc
          · simpa using hi

private theorem neighbors_iff_consecutive {xs : List SignedEvent}
    (h : xs.Pairwise (fun a b => a.start < b.start)) (a b : SignedEvent) :
    ListNeighbors a b xs ↔ ConsecutiveIn (fun e => e ∈ xs) a b := by
  induction xs with
  | nil => simp [ListNeighbors, ConsecutiveIn]
  | cons c xs ih =>
      obtain ⟨hc, ht⟩ := List.pairwise_cons.mp h
      rw [neighbors_cons]
      constructor
      · rintro (⟨rfl, post, rfl⟩ | hn)
        · refine ⟨by simp, by simp, hc b (by simp), ?_⟩
          intro g hg hcg hgb
          simp only [List.mem_cons] at hg
          rcases hg with rfl | rfl | hg
          · omega
          · omega
          · have := (List.pairwise_cons.mp ht).1 g hg
            omega
        · obtain ⟨ha, hb, hab, hgap⟩ := (ih ht).mp hn
          refine ⟨by simp [ha], by simp [hb], hab, ?_⟩
          intro g hg hag hgb
          rcases List.mem_cons.mp hg with rfl | hg
          · have := hc a ha
            omega
          · exact hgap g hg hag hgb
      · rintro ⟨ha, hb, hab, hgap⟩
        rcases List.mem_cons.mp ha with rfl | ha
        · cases xs with
          | nil => simp at hb; subst b; omega
          | cons d ys =>
              have hdb : d = b := by
                rcases List.mem_cons.mp hb with hbc | hb
                · subst b; omega
                rcases List.mem_cons.mp hb with rfl | hb
                · rfl
                · have hcd := hc d (by simp)
                  have hdb := (List.pairwise_cons.mp ht).1 b hb
                  exact False.elim (hgap d (by simp) hcd hdb)
              exact Or.inl ⟨rfl, ys, by rw [hdb]⟩
        · have hb' : b ∈ xs := by
            rcases List.mem_cons.mp hb with hbc | hb
            · have := hc a ha
              have := congrArg SignedEvent.start hbc
              omega
            · exact hb
          exact Or.inr ((ih ht).mpr ⟨ha, hb', hab, fun g hg => hgap g (by simp [hg])⟩)

/-- The active list contains exactly the level-zero events contained in the host. -/
theorem mem_activeEvents {x : ℕ → M2.LazyLetter} {J : M2.Window} {e : SignedEvent} :
    e ∈ activeEvents x J ↔ IsEvent x 0 e ∧ e.Within J := by
  simp only [activeEvents, List.mem_filterMap, List.mem_range'_1]
  constructor
  · rintro ⟨i, ⟨hlo, hhi⟩, hi⟩
    cases hx : x i with
    | none => simp [hx] at hi
    | some b =>
        simp only [hx, Option.map_some, Option.some.injEq] at hi
        subst e
        exact ⟨⟨rfl, hx⟩, hlo, by dsimp; dsimp [M2.Window.length] at hhi; omega⟩
  · rintro ⟨⟨hf, hx⟩, hlo, hhi⟩
    refine ⟨e.start, ⟨hlo, ?_⟩, ?_⟩
    · dsimp [M2.Window.length]
      omega
    · rw [hx]
      simp only [Option.map_some, Option.some.injEq]
      cases e
      simp_all

/-- Active singletons have strictly increasing physical starts. -/
theorem activeEvents_pairwise (x : ℕ → M2.LazyLetter) (J : M2.Window) :
    (activeEvents x J).Pairwise (fun a b => a.start < b.start) := by
  apply List.Pairwise.filterMap
  · intro i j hij a ha b hb
    cases hx : x i <;> simp [hx] at ha
    cases hy : x j <;> simp [hy] at hb
    subst a; subst b
    exact hij
  · exact List.pairwise_lt_range' _ (by decide)

/-- Derivation enumerates exactly the next event level when the source list
contains all and only the current events in the host, in strict start order. -/
theorem mem_eventDerivative_iff {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {q : ℕ} {xs : List SignedEvent}
    (henum : ∀ e, e ∈ xs ↔ IsEvent x q e ∧ e.Within J)
    (horder : xs.Pairwise (fun a b => a.start < b.start)) (e : SignedEvent) :
    e ∈ eventDerivative xs ↔ IsEvent x (q + 1) e ∧ e.Within J := by
  rw [mem_eventDerivative]
  constructor
  · rintro ⟨a, b, hab, hs, rfl⟩
    obtain ⟨ha, hb, hablt, hgap⟩ := (neighbors_iff_consecutive horder a b).mp hab
    obtain ⟨hae, haJ⟩ := (henum a).mp ha
    obtain ⟨hbe, hbJ⟩ := (henum b).mp hb
    refine ⟨⟨a, b, ⟨hae, hbe, hablt, ?_⟩, hs, rfl⟩, haJ.1, hbJ.2⟩
    intro g hg hag hgb
    have hgJ : g.Within J := ⟨haJ.1.trans (Nat.le_of_lt hag),
      (event_finish_strictMono hg hbe hgb).trans hbJ.2⟩
    exact hgap g ((henum g).mpr ⟨hg, hgJ⟩) hag hgb
  · rintro ⟨⟨a, b, hab, hs, rfl⟩, heJ⟩
    have haJ : a.Within J := ⟨heJ.1,
      (event_finish_strictMono hab.1 hab.2.1 hab.2.2.1).trans heJ.2⟩
    have hbJ : b.Within J := ⟨heJ.1.trans (Nat.le_of_lt hab.2.2.1), heJ.2⟩
    refine ⟨a, b, (neighbors_iff_consecutive horder a b).mpr ?_, hs, rfl⟩
    exact ⟨(henum a).mpr ⟨hab.1, haJ⟩, (henum b).mpr ⟨hab.2.1, hbJ⟩,
      hab.2.2.1, fun g hg => hab.2.2.2 g ((henum g).mp hg).1⟩

/-- Every physical event list is strictly increasing in the original starts. -/
theorem physicalEvents_pairwise (x : ℕ → M2.LazyLetter) (J : M2.Window) (q : ℕ) :
    (physicalEvents x J q).Pairwise (fun a b => a.start < b.start) := by
  induction q with
  | zero => exact activeEvents_pairwise x J
  | succ q ih => exact eventDerivative_pairwise ih

/-- Iterated adjacent equal-sign derivation enumerates exactly all physical
level-`q` events whose entire hull lies in the host. -/
theorem mem_physicalEvents {x : ℕ → M2.LazyLetter} {J : M2.Window} {q : ℕ}
    {e : SignedEvent} : e ∈ physicalEvents x J q ↔ IsEvent x q e ∧ e.Within J := by
  induction q generalizing e with
  | zero => exact mem_activeEvents
  | succ q ih =>
      exact mem_eventDerivative_iff (fun e => ih)
        (physicalEvents_pairwise x J q) e

/-- Mapping physical event signs commutes exactly with the algebraic
junction transformation. No physical indices are reinterpreted as query indices. -/
theorem eventDerivative_map_sign (xs : List SignedEvent) :
    (eventDerivative xs).map SignedEvent.sign = junctions (xs.map SignedEvent.sign) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      cases xs with
      | nil => rfl
      | cons b xs =>
          simp only [eventDerivative, List.map_append]
          rw [ih]
          simp only [List.map_cons, junctions, junctionTail]
          split_ifs with hs
          · simp [SignedEvent.hull, hs]
          · simp

end MonoidProduct.FixedHeight
