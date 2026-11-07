import MonoidProduct.Dyck.FixedHeight.GeneralFinderPhysical
import MonoidProduct.Dyck.FixedHeight.GeneralEventCrossing

set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace MonoidProduct.FixedHeight.GeneralFinder
open MonoidProduct.M2 CarrierBase
attribute [local instance] Classical.propDecidable

/-- Actual eligible event semantics on an unchanged physical host. -/
def EligibleHull (q : ℕ) {n : ℕ} (J : Window) (S : PublicMask) (x : Word n)
    (h : SignedEvent) : Prop :=
  IsEvent (extendWord x) q h ∧ h.Within J ∧ h.start ∈ S.starts

/-- A canonical pivot is sound independently of any volume promise. -/
theorem pivotSpec_some_valid (q : ℕ) {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (i : Fin n) (x : Word n) (z : SourceHull n)
    (hz : pivotSpec q J S hhi W i x = some z) :
    EligibleHull q J S x z.event ∧ z.event.start = i.val := by
  unfold pivotSpec at hz
  split_ifs at hz with hi
  cases he : generalEventSearchSpec q (pivotWindow J W i) ((Nat.min_le_left _ _).trans hhi) x with
  | none => simp [he, authenticate] at hz
  | some e =>
    have hv := generalEventSearchSpec_some q _ ((Nat.min_le_left _ _).trans hhi) x e he
    simp only [he, authenticate] at hz
    split_ifs at hz with hg
    have hez := Option.some.inj hz
    subst z
    exact ⟨⟨hv.1, ⟨(mem_eligible.mp hi).2.1.trans (by
      simpa only [pivotWindow] using hv.2.1.1),
      hv.2.1.2.trans_le (Nat.min_le_left _ _)⟩,
      by simpa only [SourceHull.event, hg.1] using (mem_eligible.mp hi).1⟩,
      congrArg Fin.val hg.1⟩

/-- Every actual eligible hull fits the pivot cap under cumulative lower volume;
level zero needs only a nonempty carrier budget. -/
theorem pivotSpec_complete (q : ℕ) {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (i : Fin n) (x : Word n)
    (hV : lowerEventVolume (extendWord x) J S.starts q ≤ W)
    (hKW : carrierSize J S ≤ W) (h : SignedEvent) (hh : EligibleHull q J S x h)
    (hi : h.start = i.val) :
    ∃ z, pivotSpec q J S hhi W i x = some z ∧ z.event = h := by
  have hiE : i.val ∈ eligible J S.starts := mem_eligible.mpr
    ⟨hi ▸ hh.2.2, hi ▸ hh.2.1.1, hi ▸ (event_start_le_finish hh.1).trans_lt hh.2.1.2⟩
  have hspan : h.finish + 1 - h.start ≤ W := by
    cases q with
    | zero =>
      have hk : 0 < carrierSize J S := Finset.card_pos.mpr
        ⟨h.start, Finset.mem_inter.mpr ⟨S.subset hh.2.2,
          mem_positions.mpr ⟨hh.2.1.1, (event_start_le_finish hh.1).trans_lt hh.2.1.2⟩⟩⟩
      have hs := hh.1.1
      omega
    | succ q => exact (general_event_hull_span_le_lowerVolume hh.1 hh.2.1 hh.2.2).trans hV
  have hhP : h.Within (pivotWindow J W i) :=
    ⟨by dsimp [pivotWindow]; omega, lt_min hh.2.1.2 (by have := event_start_le_finish hh.1; omega)⟩
  let z : SourceHull n := (i, ⟨h.finish, hh.2.1.2.trans_le hhi⟩, h.sign)
  have hze : z.event = h := by cases h; simp_all [z, SourceHull.event]
  have hf : FirstEventIn (extendWord x) (pivotWindow J W i) q z.event := by
    rw [hze]
    exact ⟨hh.1, hhP, fun f _ hf => by have := hf.1; dsimp [pivotWindow] at this; omega⟩
  refine ⟨z, ?_, hze⟩
  have hspec := generalEventSearchSpec_of_first q _ ((Nat.min_le_left _ _).trans hhi) x z hf
  simp only [pivotSpec, if_pos hiE, hspec, authenticate]
  rw [if_pos]
  exact ⟨rfl, by simpa only [hze] using hhP,
    by simpa only [hze] using event_start_le_finish hh.1, hiE⟩

/-- Directional comparison of physical event starts. -/
def Before (right : Bool) (a b : ℕ) : Prop := if right then b ≤ a else a ≤ b

/-- Every chosen hull is one of the supplied physical candidates. -/
theorem chooseHull_some {n : ℕ} (right : Bool) {a b : Option (SourceHull n)}
    {z : SourceHull n} (hz : chooseHull right a b = some z) : a = some z ∨ b = some z := by
  cases a <;> cases b <;> simp_all [chooseHull]
  split_ifs at hz <;> simp_all

/-- Choosing extrema preserves a present candidate and improves its start. -/
theorem chooseHull_left {n : ℕ} (right : Bool) (a : SourceHull n) (b : Option (SourceHull n)) :
    ∃ z, chooseHull right (some a) b = some z ∧ Before right z.event.start a.event.start := by
  cases b with
  | none => exact ⟨a, rfl, by cases right <;> simp [Before]⟩
  | some b =>
    cases right <;> dsimp [chooseHull, Before, SourceHull.event] <;> split_ifs with h
    · exact ⟨a,rfl,le_rfl⟩
    · exact ⟨b,rfl,by omega⟩
    · exact ⟨a,rfl,le_rfl⟩
    · exact ⟨b,rfl,by omega⟩

/-- Choosing extrema preserves a right candidate and improves its start. -/
theorem chooseHull_right {n : ℕ} (right : Bool) (a : Option (SourceHull n)) (b : SourceHull n) :
    ∃ z, chooseHull right a (some b) = some z ∧ Before right z.event.start b.event.start := by
  cases a with
  | none => exact ⟨b, rfl, by cases right <;> simp [Before]⟩
  | some a =>
    cases right <;> dsimp [chooseHull, Before, SourceHull.event] <;> split_ifs with h
    · exact ⟨a,rfl,h⟩
    · exact ⟨b,rfl,le_rfl⟩
    · exact ⟨a,rfl,h⟩
    · exact ⟨b,rfl,le_rfl⟩

/-- Directional start comparisons compose. -/
theorem Before.trans {right : Bool} {a b c : ℕ} (h : Before right a b)
    (h' : Before right b c) : Before right a c := by
  cases right <;> simp_all [Before] <;> omega

end MonoidProduct.FixedHeight.GeneralFinder
