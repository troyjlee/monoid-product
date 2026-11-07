import MonoidProduct.Dyck.FixedHeight.EventSemanticsReindex
import MonoidProduct.Dyck.M3.BoundaryRecursion

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual level-two events supply the physical M₃ boundary labels

These adapters discharge singleton validity and strict actual child-count
decrease from the recursive event definition. They assert no separator
preparation or query bound beyond the already-proved conditional recursion.
-/
namespace MonoidProduct.FixedHeight
open MonoidProduct.Infix

/-- The boundary label of a contained physical level-two event. -/
def eventHullLabel {n : ℕ} (e : SignedEvent) (hn : e.finish < n)
    (he : e.start ≤ e.finish) : M3.HullLabel n :=
  (⟨e.start, by omega⟩, ⟨e.finish, hn⟩, hullInputThree e.sign, hullOutputThree e.sign)

/-- The actual recursive event supplies the certified singleton interval
required by the M₃ physical continuation vectors. -/
theorem eventHullLabel_valid {n : ℕ} (x : Word n) (e : SignedEvent)
    (he : IsEvent (M2.extendWord x) 2 e) (hn : e.finish < n) :
    M3.hullLabelValid x (eventHullLabel e hn (event_start_le_finish he)) := by
  refine ⟨event_start_le_finish he, ?_⟩
  exact event_two_product_singleton he

/-- The finite strict-prefix event count is its count on the original carrier window. -/
theorem finiteEventCount_hullLeftWord {n : ℕ} (q : ℕ) (x : Word n) (i : Fin n) :
    finiteEventCount q (M3.hullLeftWord x i) =
      (eventStarts (M2.extendWord x) ⟨0, i.val⟩ q).card := by
  have he : M3.hullLeftWord x i = M2.physicalWindowWord (M2.extendWord x) ⟨0, i.val⟩ := by
    funext a
    simpa only [M3.hullLeftWord, M2.physicalWindowWord, Function.comp_apply,
      Nat.zero_add, leftEmb] using (M2.extendWord_fin x (leftEmb i a)).symm
  rw [he]
  exact finiteEventCount_physicalWindowWord _ _ q

/-- The finite strict-suffix event count is its count on the original carrier window. -/
theorem finiteEventCount_hullRightWord {n : ℕ} (q : ℕ) (x : Word n) (j : Fin n) :
    finiteEventCount q (M3.hullRightWord x j) =
      (eventStarts (M2.extendWord x) ⟨j.val + 1, n⟩ q).card := by
  have he : M3.hullRightWord x j =
      M2.physicalWindowWord (M2.extendWord x) ⟨j.val + 1, n⟩ := by
    funext a
    exact (M2.extendWord_fin x (rightEmb j a)).symm
  rw [he]
  exact finiteEventCount_physicalWindowWord _ _ q

/-- Both actual finite children strictly reduce the level-two event count. -/
theorem eventHullLabel_count_decreases {n : ℕ} (x : Word n) (e : SignedEvent)
    (he : IsEvent (M2.extendWord x) 2 e) (hn : e.finish < n) :
    let p := eventHullLabel e hn (event_start_le_finish he)
    finiteEventCount 2 (M3.hullLeftWord x p.1) < finiteEventCount 2 x ∧
      finiteEventCount 2 (M3.hullRightWord x p.2.1) < finiteEventCount 2 x := by
  dsimp only
  rw [finiteEventCount_hullLeftWord, finiteEventCount_hullRightWord]
  exact ⟨eventStarts_before_card_lt (J := M2.hostWindow n) he ⟨Nat.zero_le _, hn⟩,
    eventStarts_after_card_lt (J := M2.hostWindow n) he ⟨Nat.zero_le _, hn⟩⟩

/-- An actual E₂ event discharges every nonterminal support condition of the
local M₃ separator-Gram interface with the actual finite E₂ count. -/
theorem eventHullLabel_outputValid {n : ℕ} (M : ℕ) (x : Word n) (e : SignedEvent)
    (he : IsEvent (M2.extendWord x) 2 e) (hn : e.finish < n) :
    M3.hullOutputValid (finiteEventCount 2) M x
      (some (.inl (eventHullLabel e hn (event_start_le_finish he)))) :=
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

end MonoidProduct.FixedHeight
