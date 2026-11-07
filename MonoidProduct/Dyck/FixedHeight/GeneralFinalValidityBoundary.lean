import MonoidProduct.Dyck.FixedHeight.EventSemanticsReindex
import MonoidProduct.Dyck.FixedHeight.GeneralBoundaryRecursion
import MonoidProduct.Dyck.FixedHeight.GeneralEventHull

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual level-q events supply the physical M_(q+1) boundary labels

These adapters discharge singleton validity and strict actual child-count
decrease from the recursive event definition. They assert no separator
preparation or query bound beyond the already-proved conditional recursion.
-/
namespace MonoidProduct.FixedHeight.GeneralTerminal
variable {q : ℕ}
open MonoidProduct.Infix

/-- The boundary label of a contained physical level-q event. -/
def eventHullLabel (q : ℕ) {n : ℕ} (e : SignedEvent) (hn : e.finish < n)
    (he : e.start ≤ e.finish) : GeneralBoundary.HullLabel (q+1) n :=
  (⟨e.start, by omega⟩, ⟨e.finish, hn⟩, generalHullInput q e.sign, generalHullOutput q e.sign)

/-- The actual recursive event supplies the certified singleton interval
required by the M_(q+1) physical continuation vectors. -/
theorem eventHullLabel_valid {n : ℕ} (x : Word n) (e : SignedEvent)
    (he : IsEvent (M2.extendWord x) q e) (hn : e.finish < n) :
    GeneralBoundary.hullLabelValid x (eventHullLabel q e hn (event_start_le_finish he)) := by
  refine ⟨event_start_le_finish he, ?_⟩
  exact event_q_product_singleton he

/-- The finite strict-prefix event count is its count on the original carrier window. -/
theorem finiteEventCount_hullLeftWord {n : ℕ} (q : ℕ) (x : Word n) (i : Fin n) :
    finiteEventCount q (GeneralBoundary.hullLeftWord x i) =
      (eventStarts (M2.extendWord x) ⟨0, i.val⟩ q).card := by
  have he : GeneralBoundary.hullLeftWord x i = M2.physicalWindowWord (M2.extendWord x) ⟨0, i.val⟩ := by
    funext a
    simpa only [GeneralBoundary.hullLeftWord, M2.physicalWindowWord, Function.comp_apply,
      Nat.zero_add, leftEmb] using (M2.extendWord_fin x (leftEmb i a)).symm
  rw [he]
  exact finiteEventCount_physicalWindowWord _ _ q

/-- The finite strict-suffix event count is its count on the original carrier window. -/
theorem finiteEventCount_hullRightWord {n : ℕ} (q : ℕ) (x : Word n) (j : Fin n) :
    finiteEventCount q (GeneralBoundary.hullRightWord x j) =
      (eventStarts (M2.extendWord x) ⟨j.val + 1, n⟩ q).card := by
  have he : GeneralBoundary.hullRightWord x j =
      M2.physicalWindowWord (M2.extendWord x) ⟨j.val + 1, n⟩ := by
    funext a
    exact (M2.extendWord_fin x (rightEmb j a)).symm
  rw [he]
  exact finiteEventCount_physicalWindowWord _ _ q

/-- Both actual finite children strictly reduce the level-q event count. -/
theorem eventHullLabel_count_decreases {n : ℕ} (x : Word n) (e : SignedEvent)
    (he : IsEvent (M2.extendWord x) q e) (hn : e.finish < n) :
    let p := eventHullLabel q e hn (event_start_le_finish he)
    finiteEventCount q (GeneralBoundary.hullLeftWord x p.1) < finiteEventCount q x ∧
      finiteEventCount q (GeneralBoundary.hullRightWord x p.2.1) < finiteEventCount q x := by
  dsimp only
  rw [finiteEventCount_hullLeftWord, finiteEventCount_hullRightWord]
  exact ⟨eventStarts_before_card_lt (J := M2.hostWindow n) he ⟨Nat.zero_le _, hn⟩,
    eventStarts_after_card_lt (J := M2.hostWindow n) he ⟨Nat.zero_le _, hn⟩⟩

/-- An actual E₂ event discharges every nonterminal support condition of the
local M_(q+1) separator-Gram interface with the actual finite E₂ count. -/
theorem eventHullLabel_outputValid {n : ℕ} (M : ℕ) (x : Word n) (e : SignedEvent)
    (he : IsEvent (M2.extendWord x) q e) (hn : e.finish < n) :
    GeneralBoundary.hullOutputValid (finiteEventCount q) M x
      (some (.inl (eventHullLabel q e hn (event_start_le_finish he)))) :=
  ⟨eventHullLabel_valid x e he hn, eventHullLabel_count_decreases x e he hn⟩

/-- Actual E₂ event count agrees with the arbitrary-eligibility count at the
full physical host and all source coordinates. -/
theorem finiteEventCount_eq_eventCount {n : ℕ} (q : ℕ) (x : Word n) :
    finiteEventCount q x = eventCount (M2.extendWord x) (M2.hostWindow n) (Finset.range n) q := by
  unfold finiteEventCount eventCount eligibleEventStarts
  congr 1
  symm
  apply Finset.inter_eq_left.mpr
  intro i hi
  obtain ⟨e, he, hei, heJ⟩ := mem_eventStarts.mp hi
  apply Finset.mem_range.mpr
  have := event_start_le_finish he
  have hf : e.finish < n := heJ.2
  omega

end MonoidProduct.FixedHeight.GeneralTerminal
