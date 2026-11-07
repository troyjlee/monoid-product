import MonoidProduct.Dyck.FixedHeight.GeneralEventSearchSpec
import MonoidProduct.Dyck.FixedHeight.GeneralEventLift

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact fixed-count M_(q+1) terminal evaluation by overlapping first-event cuts

Only full M_q products and canonical first level-q events are evaluated.
The retained suffix begins at the first event's START plus one, so overlapping
hulls remain present. The discarded prefix has nonzero M_q product and hence
lifts exactly to M_(q+1). The recursion depth is the public event-count cap.
-/
namespace MonoidProduct.FixedHeight.GeneralTerminal
variable {q : ℕ}
attribute [local instance] Classical.propDecidable

/-- Number of all level-q events fully contained in a physical host. -/
noncomputable def eventLevelCount (q : ℕ) (x : ℕ → M2.LazyLetter) (J : M2.Window) : ℕ :=
  (eventStarts x J q).card

/-- Dense public eligibility counts exactly all contained level-q events. -/
theorem eventLevelCount_eq_eventCount (x : ℕ → M2.LazyLetter) (J : M2.Window) :
    eventLevelCount q x J = eventCount x J J.positions q := by
  classical
  unfold eventLevelCount eventCount eligibleEventStarts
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
theorem FirstEventIn.eventLevelCount_after_start {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {e : SignedEvent} (he : FirstEventIn x J q e) :
    eventLevelCount q x ⟨e.start+1,J.hi⟩ + 1 = eventLevelCount q x J := by
  classical
  unfold eventLevelCount
  rw [FirstEventIn.eventStarts_after_start he]
  exact Finset.card_erase_add_one (mem_eventStarts.mpr ⟨e,he.1,rfl,he.2.1⟩)

/-- Zero count is exactly absence of a contained physical level-q event. -/
theorem eventLevelCount_zero_iff (x : ℕ → M2.LazyLetter) (J : M2.Window) :
    eventLevelCount q x J = 0 ↔ ¬∃ e, IsEvent x q e ∧ e.Within J := by
  classical
  simp only [eventLevelCount,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem,mem_eventStarts]
  constructor
  · intro h ⟨e,he,heJ⟩
    exact h e.start ⟨e,he,rfl,heJ⟩
  · intro h i ⟨e,he,_,heJ⟩
    exact h ⟨e,he,heJ⟩

/-- A positive-level first event starts strictly before its finish, so the
retained-start prefix survives at the lower height. -/
theorem retained_prefix_nonzero (hq : 0 < q) {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {e : SignedEvent} (he : FirstEventIn x J q e) :
    physicalProduct q x ⟨J.lo,e.start+1⟩ ≠ DyckNF.zero := by
  intro hz
  have hh := (he.general_prefix_threshold (e.start+1)).mp hz
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  have := event_start_lt_finish_succ he.1
  omega

/-- Public retained-start guard used even on erroneous or malformed finder labels. -/
def boundedTerminalGuard {n : ℕ} (J : M2.Window) (e : SourceHull n) : Prop :=
  J.lo ≤ e.1.val ∧ e.1.val < J.hi

/-- Exact capped M_(q+1) product. NONE means that the physical level-q count reaches
the public cap; the construction recursively uses only lower-height products. -/
noncomputable def boundedTerminalProduct (q : ℕ) {n : ℕ} : (M : ℕ) →
    (J : M2.Window) → J.hi ≤ n → Word n → Option (DyckNF (q+1))
  | 0, _, _, _ => none
  | M+1, J, hhi, x =>
    match generalEventSearchSpec q J hhi x with
    | none => some (generalLift (physicalProduct q (M2.extendWord x) J))
    | some e => if h : boundedTerminalGuard J e then
        (boundedTerminalProduct q M ⟨e.1.val+1,J.hi⟩ hhi x).map
          (fun p => generalLift (physicalProduct q (M2.extendWord x) ⟨J.lo,e.1.val+1⟩)*p)
      else none

/-- A genuine first event always satisfies the public retained-start guard. -/
theorem boundedTerminalGuard_of_first {n : ℕ} {J : M2.Window} {x : Word n} {e : SourceHull n}
    (he : FirstEventIn (M2.extendWord x) J q e.event) : boundedTerminalGuard J e :=
  ⟨he.2.1.1,(event_start_le_finish he.1).trans_lt he.2.1.2⟩

/-- The concrete lower-height recursion is exactly the capped full M_(q+1) product,
on every input, including those at or above the cap. -/
theorem boundedTerminalProduct_eq (hq : 0 < q) {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n)
    (x : Word n) : boundedTerminalProduct q M J hhi x =
      if eventLevelCount q (M2.extendWord x) J < M then
        some (physicalProduct (q+1) (M2.extendWord x) J) else none := by
  induction M generalizing J with
  | zero => simp [boundedTerminalProduct]
  | succ M ih =>
    rw [boundedTerminalProduct]
    cases hs : generalEventSearchSpec q J hhi x with
    | none =>
      have hn := (generalEventSearchSpec_none q J hhi x).mp hs
      have hc := (eventLevelCount_zero_iff (q := q) _ _).mpr hn
      have hp : physicalProduct q (M2.extendWord x) J ≠ DyckNF.zero :=
        fun hz => hn ((physicalProduct_q_zero_iff_event q _ _).mp hz)
      simp only [hc,Nat.zero_lt_succ,ite_true]
      rw [physicalProduct_succ_of_no_event q _ _ hn]
    | some e =>
      have he := generalEventSearchSpec_some q J hhi x e hs
      have hg := boundedTerminalGuard_of_first he
      simp only [dif_pos hg]
      rw [ih]
      have hc := FirstEventIn.eventLevelCount_after_start he
      change eventLevelCount q (M2.extendWord x) ⟨e.1.val+1,J.hi⟩ + 1 =
        eventLevelCount q (M2.extendWord x) J at hc
      have hcount : eventLevelCount q (M2.extendWord x) ⟨e.1.val+1,J.hi⟩ < M ↔
          eventLevelCount q (M2.extendWord x) J < M+1 := by omega
      simp only [hcount]
      split_ifs with hsmall
      · simp only [Option.map_some]
        congr 1
        rw [physicalProduct_cut (q+1) _ J (e.1.val+1) (by have := hg.1; omega) (by have := hg.2; omega)]
        congr 1
        exact (physicalProduct_succ_of_no_event q _ ⟨J.lo,e.1.val+1⟩
          ((physicalProduct_q_ne_zero_iff_no_event q _ _).mp (retained_prefix_nonzero hq he))).symm
      · rfl

/-- Total terminal verification of both the strict count threshold and claimed product. -/
noncomputable def boundedTerminalValidity (q : ℕ) {n : ℕ} (M : ℕ) (J : M2.Window) (p : DyckNF (q+1))
    (x : Word n) : Bool := decide (eventLevelCount q (M2.extendWord x) J < M ∧
      physicalProduct (q+1) (M2.extendWord x) J = p)

/-- Total terminal validity is finite classical postprocessing of the capped evaluator. -/
theorem boundedTerminalValidity_product (hq : 0 < q) {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n)
    (p : DyckNF (q+1)) (x : Word n) : boundedTerminalValidity q M J p x =
      (boundedTerminalProduct q M J hhi x).any (fun v => decide (v=p)) := by
  rw [boundedTerminalProduct_eq hq]
  by_cases h : eventLevelCount q (M2.extendWord x) J < M <;> simp [boundedTerminalValidity,h]

end MonoidProduct.FixedHeight.GeneralTerminal
