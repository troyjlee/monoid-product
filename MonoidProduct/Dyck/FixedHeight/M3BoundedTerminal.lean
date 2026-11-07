import MonoidProduct.Dyck.FixedHeight.EventTwoSearchSpec

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact fixed-count M₃ terminal evaluation by overlapping first-event cuts

Only full M₂ products and canonical first level-two events are evaluated.
The retained suffix begins at the first event's START plus one, so overlapping
hulls remain present. The discarded prefix has nonzero M₂ product and hence
lifts exactly to M₃. The recursion depth is the public event-count cap.
-/
namespace MonoidProduct.FixedHeight
attribute [local instance] Classical.propDecidable

/-- Number of all level-two events fully contained in a physical host. -/
noncomputable def levelTwoCount (x : ℕ → M2.LazyLetter) (J : M2.Window) : ℕ :=
  (eventStarts x J 2).card

/-- Dense public eligibility counts exactly all contained level-two events. -/
theorem levelTwoCount_eq_eventCount (x : ℕ → M2.LazyLetter) (J : M2.Window) :
    levelTwoCount x J = eventCount x J J.positions 2 := by
  classical
  unfold levelTwoCount eventCount eligibleEventStarts
  congr 1
  symm
  apply Finset.inter_eq_left.mpr
  intro i hi
  obtain ⟨e,he,hs,heJ⟩ := mem_eventStarts.mp hi
  exact M2.mem_positions.mpr ⟨hs ▸ heJ.1,hs ▸ ((event_start_le_finish he).trans_lt heJ.2)⟩

/-- Keeping the suffix after the first START removes exactly that event and no
other event, including events whose hulls overlap the removed one. -/
theorem FirstEventIn.eventStarts_after_start {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {q : ℕ} {e : SignedEvent} (he : FirstEventIn x J q e) :
    eventStarts x ⟨e.start+1,J.hi⟩ q = (eventStarts x J q).erase e.start := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨f,hf,hs,hfJ⟩ := mem_eventStarts.mp hi
    have hsf : e.start < f.start := by have := hfJ.1; dsimp at this; omega
    refine Finset.mem_erase.mpr ⟨?_,mem_eventStarts.mpr ⟨f,hf,hs,he.2.1.1.trans hsf.le,hfJ.2⟩⟩
    omega
  · intro hi
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨f,hf,hs,hfJ⟩ := mem_eventStarts.mp hi
    have hsf := he.2.2 f hf hfJ
    exact mem_eventStarts.mpr ⟨f,hf,hs,by dsimp; omega,hfJ.2⟩

/-- Retained-start recursion decreases the exact physical event count by one. -/
theorem FirstEventIn.levelTwoCount_after_start {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {e : SignedEvent} (he : FirstEventIn x J 2 e) :
    levelTwoCount x ⟨e.start+1,J.hi⟩ + 1 = levelTwoCount x J := by
  classical
  unfold levelTwoCount
  rw [he.eventStarts_after_start]
  exact Finset.card_erase_add_one (mem_eventStarts.mpr ⟨e,he.1,rfl,he.2.1⟩)

/-- Zero count is exactly absence of a contained physical level-two event. -/
theorem levelTwoCount_zero_iff (x : ℕ → M2.LazyLetter) (J : M2.Window) :
    levelTwoCount x J = 0 ↔ ¬∃ e, IsEvent x 2 e ∧ e.Within J := by
  classical
  simp only [levelTwoCount,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem,mem_eventStarts]
  constructor
  · intro h ⟨e,he,heJ⟩
    exact h e.start ⟨e,he,rfl,heJ⟩
  · intro h i ⟨e,he,_,heJ⟩
    exact h ⟨e,he,heJ⟩

/-- Public retained-start guard used even on erroneous or malformed finder labels. -/
def boundedTerminalGuard {n : ℕ} (J : M2.Window) (e : SourceHull n) : Prop :=
  J.lo ≤ e.1.val ∧ e.1.val < J.hi

/-- Exact capped M₃ product. NONE means that the physical level-two count reaches
the public cap; the construction recursively uses only lower-height products. -/
noncomputable def boundedTerminalProduct {n : ℕ} : (M : ℕ) →
    (J : M2.Window) → J.hi ≤ n → Word n → Option (DyckNF 3)
  | 0, _, _, _ => none
  | M+1, J, hhi, x =>
    match eventTwoSearchSpec J hhi x with
    | none => some (liftTwo (physicalProduct 2 (M2.extendWord x) J))
    | some e => if h : boundedTerminalGuard J e then
        (boundedTerminalProduct M ⟨e.1.val+1,J.hi⟩ hhi x).map
          (fun p => liftTwo (physicalProduct 2 (M2.extendWord x) ⟨J.lo,e.1.val+1⟩)*p)
      else none

/-- A genuine first event always satisfies the public retained-start guard. -/
theorem boundedTerminalGuard_of_first {n : ℕ} {J : M2.Window} {x : Word n} {e : SourceHull n}
    (he : FirstEventIn (M2.extendWord x) J 2 e.event) : boundedTerminalGuard J e :=
  ⟨he.2.1.1,(event_start_le_finish he.1).trans_lt he.2.1.2⟩

/-- The concrete lower-height recursion is exactly the capped full M₃ product,
on every input, including those at or above the cap. -/
theorem boundedTerminalProduct_eq {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n)
    (x : Word n) : boundedTerminalProduct M J hhi x =
      if levelTwoCount (M2.extendWord x) J < M then
        some (physicalProduct 3 (M2.extendWord x) J) else none := by
  induction M generalizing J with
  | zero => simp [boundedTerminalProduct]
  | succ M ih =>
    rw [boundedTerminalProduct]
    cases hs : eventTwoSearchSpec J hhi x with
    | none =>
      have hn := (eventTwoSearchSpec_none J hhi x).mp hs
      have hc := (levelTwoCount_zero_iff _ _).mpr hn
      have hp : physicalProduct 2 (M2.extendWord x) J ≠ DyckNF.zero :=
        fun hz => hn ((physicalProduct_two_zero_iff_event _ _).mp hz)
      simp only [hc,Nat.zero_lt_succ,ite_true]
      rw [physicalProduct_three_of_two_ne_zero _ _ hp]
    | some e =>
      have he := eventTwoSearchSpec_some J hhi x e hs
      have hg := boundedTerminalGuard_of_first he
      simp only [dif_pos hg]
      rw [ih]
      have hc := he.levelTwoCount_after_start
      change levelTwoCount (M2.extendWord x) ⟨e.1.val+1,J.hi⟩ + 1 =
        levelTwoCount (M2.extendWord x) J at hc
      have hcount : levelTwoCount (M2.extendWord x) ⟨e.1.val+1,J.hi⟩ < M ↔
          levelTwoCount (M2.extendWord x) J < M+1 := by omega
      simp only [hcount]
      split_ifs with hsmall
      · simp only [Option.map_some]
        congr 1
        rw [physicalProduct_cut 3 _ J (e.1.val+1) (by have := hg.1; omega) (by have := hg.2; omega)]
        congr 1
        exact (physicalProduct_three_of_two_ne_zero _ ⟨J.lo,e.1.val+1⟩
          he.two_retained_prefix_nonzero).symm
      · rfl

/-- Total terminal verification of both the strict count threshold and claimed product. -/
noncomputable def boundedTerminalValidity {n : ℕ} (M : ℕ) (J : M2.Window) (p : DyckNF 3)
    (x : Word n) : Bool := decide (levelTwoCount (M2.extendWord x) J < M ∧
      physicalProduct 3 (M2.extendWord x) J = p)

/-- Total terminal validity is finite classical postprocessing of the capped evaluator. -/
theorem boundedTerminalValidity_product {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n)
    (p : DyckNF 3) (x : Word n) : boundedTerminalValidity M J p x =
      (boundedTerminalProduct M J hhi x).any (fun v => decide (v=p)) := by
  rw [boundedTerminalProduct_eq]
  by_cases h : levelTwoCount (M2.extendWord x) J < M <;> simp [boundedTerminalValidity,h]

end MonoidProduct.FixedHeight
