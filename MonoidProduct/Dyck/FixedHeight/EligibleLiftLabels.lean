import MonoidProduct.Dyck.FixedHeight.EligibleBaseGeometry
import MonoidProduct.Dyck.FixedHeight.EventEnd
import MonoidProduct.Dyck.M2.BoundaryFamily

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Finite labels and exact predicates for the higher eligible-event lift

The first source start is eligible; its successor need not be. Physical letters
outside eligibility remain blockers. Deleting eligibility never deletes a
carrier address. END is relative to the actual host, not a capped search window.
-/
namespace MonoidProduct.FixedHeight
open CarrierBase

/-- Finite physical endpoints and the measured common sign of a source hull. -/
abbrev SourceHull (n : ℕ) := M2.ResetLabel n

/-- Interpret a finite signed hull on the original natural-number coordinates. -/
def SourceHull.event {n : ℕ} (e : SourceHull n) : SignedEvent :=
  ⟨e.1.val, e.2.1.val, e.2.2⟩

/-- The complete output alphabet for one higher-eligible separator preparation. -/
inductive EligibleLiftOutput (n : ℕ) where
  | fail
  | empty
  | pair (e f : SourceHull n)
  | split (e f : SourceHull n)
  | endEvent (e : SourceHull n)
  deriving DecidableEq, Fintype

/-- Exact public eligibility and source-pair geometry, independent of error paths. -/
def SourcePairValid {n : ℕ} (q : ℕ) (J : M2.Window) (S : PublicMask)
    (x : M2.M2Word n) (e f : SourceHull n) : Prop :=
  e.event.start ∈ S.starts ∧ e.event.Within J ∧ f.event.Within J ∧
    ConsecutiveEvent (M2.extendWord x) q e.event f.event

/-- Actual finite physical-query event-existence predicate. -/
noncomputable def eventPredicate {n : ℕ} (q : ℕ) (J : M2.Window) (S : PublicMask)
    (x : M2.M2Word n) : Bool := decide (0 < eventCount (M2.extendWord x) J S.starts q)

/-- Validity is total on all inputs, including malformed endpoints and bad searches. -/
def EligibleLiftOutput.Valid {n : ℕ} (q : ℕ) (J : M2.Window) (S : PublicMask)
    (x : M2.M2Word n) : EligibleLiftOutput n → Prop
  | .fail => False
  | .empty => eventCount (M2.extendWord x) J S.starts q = 0
  | .pair e f => SourcePairValid q J S x e f ∧ e.event.sign = f.event.sign
  | .split e f => SourcePairValid q J S x e f ∧ e.event.sign ≠ f.event.sign
  | .endEvent e => e.event.start ∈ S.starts ∧ IsLastEvent (M2.extendWord x) J q e.event

/-- The left continuation deletes only the first source's eligible start. -/
def deleteSourceStart {n : ℕ} (S : PublicMask) (e : SourceHull n) : PublicMask :=
  S.restrictStarts (S.starts.erase e.event.start) (Finset.erase_subset _ _)

/-- Deleting source eligibility preserves the public carrier literally. -/
@[simp] theorem deleteSourceStart_carrier {n : ℕ} (S : PublicMask) (e : SourceHull n) :
    (deleteSourceStart S e).carrier = S.carrier := rfl

/-- A valid equal-sign source pair is a positive target-existence terminal. -/
theorem lift_pair_positive {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} {e f : SourceHull n}
    (h : (EligibleLiftOutput.pair e f).Valid q J S x) :
    eventPredicate (q + 1) J S x = true := by
  obtain ⟨⟨heE, heJ, hfJ, hef⟩, hs⟩ := h
  apply decide_eq_true
  apply Finset.card_pos.mpr
  exact ⟨e.event.start, mem_eligibleEventStarts.mpr
    ⟨heE, e.event.hull f.event, ⟨e.event, f.event, hef, hs, rfl⟩, rfl, heJ.1, hfJ.2⟩⟩

/-- Empty source count is a negative target-existence terminal. -/
theorem lift_empty_negative {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} (h : (EligibleLiftOutput.empty (n := n)).Valid q J S x) :
    eventPredicate (q + 1) J S x = false := by
  have hc := eventCount_succ_le (M2.extendWord x) J S.starts q
  change eventCount (M2.extendWord x) J S.starts q = 0 at h
  simp only [eventPredicate, decide_eq_false_iff_not, not_lt]
  omega

/-- Exact OR semantics for the opposite-sign two-child continuation. -/
theorem lift_split_predicate {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} {e f : SourceHull n}
    (h : (EligibleLiftOutput.split e f).Valid q J S x) :
    eventPredicate (q + 1) J S x =
      (eventPredicate (q + 1) (eventPrefix J e.event) (deleteSourceStart S e) x ||
        eventPredicate (q + 1) (eventSuffix J f.event) S x) := by
  have hc := eventCount_split_target h.1.2.2.2 h.2 h.1.2.1 h.1.2.2.1 (E := S.starts)
  change decide (0 < eventCount (M2.extendWord x) J S.starts (q + 1)) =
    (decide (0 < eventCount (M2.extendWord x) (eventPrefix J e.event)
      (S.starts.erase e.event.start) (q + 1)) ||
      decide (0 < eventCount (M2.extendWord x) (eventSuffix J f.event) S.starts (q + 1)))
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- END preserves the target predicate in its one retained child. -/
theorem lift_end_predicate {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} {e : SourceHull n}
    (h : (EligibleLiftOutput.endEvent e).Valid q J S x) :
    eventPredicate (q + 1) J S x =
      eventPredicate (q + 1) (eventPrefix J e.event) (deleteSourceStart S e) x := by
  have hc := eventCount_end_target h.2 (E := S.starts)
  unfold eventPredicate deleteSourceStart PublicMask.restrictStarts
  rw [hc]

end MonoidProduct.FixedHeight
