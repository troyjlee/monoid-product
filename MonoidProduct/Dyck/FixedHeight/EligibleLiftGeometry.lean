import MonoidProduct.Dyck.FixedHeight.EligibleLiftLabels

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Physical geometry and termination for the higher eligible-event lift

All continuations retain the original physical query coordinates and the public
carrier. The left continuation deletes only one eligible source start. Exact
source-count progress is input dependent; the public termination measure combines
physical window length with the finite number of eligible starts.
-/

namespace MonoidProduct.FixedHeight
open CarrierBase

/-- Deleting the first source changes eligibility by precisely one finite-set erasure. -/
@[simp] theorem deleteSourceStart_starts {n : ℕ} (S : PublicMask) (e : SourceHull n) :
    (deleteSourceStart S e).starts = S.starts.erase e.event.start := rfl

/-- The public carrier scale does not change when source eligibility is deleted. -/
@[simp] theorem carrierSize_deleteSourceStart {n : ℕ} (J : M2.Window)
    (S : PublicMask) (e : SourceHull n) :
    carrierSize J (deleteSourceStart S e) = carrierSize J S := rfl

/-- Positive event existence is exactly positive eligible event count. -/
@[simp] theorem eventPredicate_true {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} :
    eventPredicate q J S x = true ↔ 0 < eventCount (M2.extendWord x) J S.starts q := by
  simp [eventPredicate]

/-- Negative event existence is exactly zero eligible event count. -/
@[simp] theorem eventPredicate_false {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} :
    eventPredicate q J S x = false ↔ eventCount (M2.extendWord x) J S.starts q = 0 := by
  simp [eventPredicate]

/-- Eligible events at every level are bounded by the fixed public carrier count. -/
theorem eventCount_le_carrierSize (x : ℕ → M2.LazyLetter) (J : M2.Window)
    (S : PublicMask) (q : ℕ) : eventCount x J S.starts q ≤ carrierSize J S :=
  (eventCount_le_eligibleSize x J S.starts q).trans (startsSize_le J S)

/-- A valid split conserves all target events, deletes exactly one source event,
and contracts both the full lower-level physical volume and the public carrier budget. -/
theorem lift_split_geometry {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} {e f : SourceHull n}
    (h : (EligibleLiftOutput.split e f).Valid q J S x) :
    eventCount (M2.extendWord x) (eventPrefix J e.event) (deleteSourceStart S e).starts (q + 1) +
        eventCount (M2.extendWord x) (eventSuffix J f.event) S.starts (q + 1) =
      eventCount (M2.extendWord x) J S.starts (q + 1) ∧
    eventCount (M2.extendWord x) (eventPrefix J e.event) (deleteSourceStart S e).starts q +
        eventCount (M2.extendWord x) (eventSuffix J f.event) S.starts q + 1 =
      eventCount (M2.extendWord x) J S.starts q ∧
    lowerEventVolume (M2.extendWord x) (eventPrefix J e.event) (deleteSourceStart S e).starts
        (q + 1) +
        lowerEventVolume (M2.extendWord x) (eventSuffix J f.event) S.starts (q + 1) ≤
      lowerEventVolume (M2.extendWord x) J S.starts (q + 1) ∧
    carrierSize (eventPrefix J e.event) (deleteSourceStart S e) +
        carrierSize (eventSuffix J f.event) S ≤ carrierSize J S := by
  obtain ⟨⟨heE, heJ, hfJ, hef⟩, hs⟩ := h
  have hg := opposite_event_split hef hs heJ hfJ heE
  exact ⟨hg.1, hg.2.1, hg.2.2,
    eligibleSize_children_le (eventPrefix_within heJ) (eventSuffix_within hfJ)
      (opposite_children_disjoint hef hs) (Finset.Subset.refl S.carrier)
      (Finset.Subset.refl S.carrier)⟩

/-- Each retained split child contains strictly fewer eligible source events. -/
theorem lift_split_source_lt {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} {e f : SourceHull n}
    (h : (EligibleLiftOutput.split e f).Valid q J S x) :
    eventCount (M2.extendWord x) (eventPrefix J e.event) (deleteSourceStart S e).starts q <
        eventCount (M2.extendWord x) J S.starts q ∧
      eventCount (M2.extendWord x) (eventSuffix J f.event) S.starts q <
        eventCount (M2.extendWord x) J S.starts q := by
  have hc := (lift_split_geometry h).2.1
  omega

/-- A valid split produces disjoint, strictly shorter physical subwindows. -/
theorem lift_split_windows {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} {e f : SourceHull n}
    (h : (EligibleLiftOutput.split e f).Valid q J S x) :
    (eventPrefix J e.event).Within J ∧ (eventSuffix J f.event).Within J ∧
      (eventPrefix J e.event).hi ≤ (eventSuffix J f.event).lo ∧
      (eventPrefix J e.event).length < J.length ∧
      (eventSuffix J f.event).length < J.length := by
  obtain ⟨⟨_, heJ, hfJ, hef⟩, hs⟩ := h
  refine ⟨eventPrefix_within heJ, eventSuffix_within hfJ,
    opposite_children_disjoint hef hs, ?_, ?_⟩
  all_goals
    have he := event_start_le_finish hef.1
    have hf := event_start_le_finish hef.2.1
    have hdisj := opposite_event_disjoint hef.1 hef.2.1 hef.2.2.1 hs
    have hstart := hef.2.2.1
    dsimp [SignedEvent.Within] at heJ hfJ
    dsimp [M2.Window.length, eventPrefix, eventSuffix]
    omega

/-- A valid END preserves every target, deletes one eligible source, and contracts
both the lower-level physical volume and the public carrier scale. -/
theorem lift_end_geometry {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} {e : SourceHull n}
    (h : (EligibleLiftOutput.endEvent e).Valid q J S x) :
    eventCount (M2.extendWord x) (eventPrefix J e.event) (deleteSourceStart S e).starts (q + 1) =
      eventCount (M2.extendWord x) J S.starts (q + 1) ∧
    eventCount (M2.extendWord x) (eventPrefix J e.event) (deleteSourceStart S e).starts q + 1 =
      eventCount (M2.extendWord x) J S.starts q ∧
    lowerEventVolume (M2.extendWord x) (eventPrefix J e.event) (deleteSourceStart S e).starts
        (q + 1) ≤ lowerEventVolume (M2.extendWord x) J S.starts (q + 1) ∧
    carrierSize (eventPrefix J e.event) (deleteSourceStart S e) ≤ carrierSize J S := by
  have hg := last_event_end h.2 h.1
  refine ⟨hg.1, hg.2.1, hg.2.2, ?_⟩
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hiS, hlo, hhi⟩ := M2.mem_eligible.mp hi
  have hw := eventPrefix_within h.2.2.1
  exact M2.mem_eligible.mpr ⟨hiS, hw.1.trans hlo, hhi.trans_le hw.2⟩

/-- END strictly decreases the eligible source count even if its physical host is unchanged. -/
theorem lift_end_source_lt {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} {e : SourceHull n}
    (h : (EligibleLiftOutput.endEvent e).Valid q J S x) :
    eventCount (M2.extendWord x) (eventPrefix J e.event) (deleteSourceStart S e).starts q <
      eventCount (M2.extendWord x) J S.starts q := by
  have hc := (lift_end_geometry h).2.1
  omega

/-- The END child is a physical subwindow whose length can equal its parent's. -/
theorem lift_end_window {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} {e : SourceHull n}
    (h : (EligibleLiftOutput.endEvent e).Valid q J S x) :
    (eventPrefix J e.event).Within J ∧ (eventPrefix J e.event).length ≤ J.length := by
  refine ⟨eventPrefix_within h.2.2.1, ?_⟩
  have hh := h.2.2.1.2
  dsimp [M2.Window.length, eventPrefix]
  omega

/-- A public natural-valued recursion measure: physical length plus eligible starts. -/
def eligibleLiftMeasure (J : M2.Window) (S : PublicMask) : ℕ := J.length + S.starts.card

/-- A valid split strictly decreases the public measure in both retained children. -/
theorem lift_split_measure {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} {e f : SourceHull n}
    (h : (EligibleLiftOutput.split e f).Valid q J S x) :
    eligibleLiftMeasure (eventPrefix J e.event) (deleteSourceStart S e) <
        eligibleLiftMeasure J S ∧
      eligibleLiftMeasure (eventSuffix J f.event) S < eligibleLiftMeasure J S := by
  have hw := lift_split_windows h
  have he := Finset.card_le_card (Finset.erase_subset e.event.start S.starts)
  simp only [eligibleLiftMeasure, deleteSourceStart_starts]
  omega

/-- A valid END strictly decreases the public measure by deleting an eligible start,
including the case in which its physical prefix has the original length. -/
theorem lift_end_measure {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} {e : SourceHull n}
    (h : (EligibleLiftOutput.endEvent e).Valid q J S x) :
    eligibleLiftMeasure (eventPrefix J e.event) (deleteSourceStart S e) <
      eligibleLiftMeasure J S := by
  have hw := (lift_end_window h).2
  have he := Finset.card_erase_add_one h.1
  simp only [eligibleLiftMeasure, deleteSourceStart_starts]
  omega

end MonoidProduct.FixedHeight
