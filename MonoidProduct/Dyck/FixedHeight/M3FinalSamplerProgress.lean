import MonoidProduct.Dyck.FixedHeight.M3FinalSamplerIsolation
import MonoidProduct.Dyck.FixedHeight.M3FinalSamplerTerminal

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Central level-two physical hulls give M₃ recursive progress -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase CarrierThinning EligibleTwoPhysicalStage EligibleOneIsolation
open MonoidProduct.Infix.CappedQueryStopped
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Dense eligibility keeps every event fully contained in the original host. -/
theorem m3FinalSources_eq_eventStarts {n : ℕ} (p : Parameters n) (x : Word n) :
    m3FinalSources p x = eventStarts (extendWord x) p.J 2 := by
  unfold m3FinalSources eligibleEventStarts
  apply Finset.inter_eq_left.mpr
  intro i hi
  obtain ⟨e,he,hs,heJ⟩ := mem_eventStarts.mp hi
  exact mem_positions.mpr ⟨hs ▸ heJ.1,hs ▸ (event_start_le_finish he).trans_lt heJ.2⟩

/-- A finite rank cut immediately after a present address includes that address once. -/
theorem m3Final_cut_succ {R : Finset ℕ} {i : ℕ} (hi : i ∈ R) :
    cut R (i+1) = rank R i+1 := by
  have he : R.filter (fun j => j < i+1) = insert i (R.filter fun j => j < i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨hj,hji⟩
      by_cases he : j=i
      · exact Or.inl he
      · exact Or.inr ⟨hj,by omega⟩
    · rintro (rfl|⟨hj,hji⟩)
      · exact ⟨hi,by omega⟩
      · exact ⟨hj,by omega⟩
  unfold cut
  rw [he,Finset.card_insert_of_notMem (by simp)]
  exact congrArg (·+1) (cut_eq_rank hi)

/-- Strict physical prefix and suffix event counts are bounded by the original
start rank and complementary start rank, without deleting overlapping events. -/
theorem m3FinalHull_child_rank_bounds {n : ℕ} (x : Word n) (e : SourceHull n)
    (he : IsEvent (extendWord x) 2 e.event) :
    let R := eventStarts (extendWord x) (hostWindow n) 2
    finiteEventCount 2 (M3.hullLeftWord x e.1) ≤ rank R e.1.val ∧
      finiteEventCount 2 (M3.hullRightWord x e.2.1)+rank R e.1.val+1 ≤ R.card := by
  let R := eventStarts (extendWord x) (hostWindow n) 2
  have heJ : e.event.Within (hostWindow n) := ⟨Nat.zero_le _,e.2.1.isLt⟩
  have heR : e.1.val ∈ R := mem_eventStarts.mpr ⟨e.event,he,rfl,heJ⟩
  have ho := event_start_le_finish he
  change e.1.val ≤ e.2.1.val at ho
  rw [finiteEventCount_hullLeftWord,finiteEventCount_hullRightWord]
  have hl : eventStarts (extendWord x) ⟨0,e.1.val⟩ 2 ⊆ R.filter (fun j => j<e.1.val) := by
    intro i hi
    obtain ⟨f,hf,hs,hfJ⟩ := mem_eventStarts.mp hi
    have hf' := event_start_le_finish hf
    refine Finset.mem_filter.mpr ⟨mem_eventStarts.mpr ⟨f,hf,hs,Nat.zero_le _,?_⟩,?_⟩
    · have := hfJ.2; have := e.1.isLt; dsimp [hostWindow] at *; omega
    · have := hfJ.2; dsimp at this; omega
  have hr : eventStarts (extendWord x) ⟨e.2.1.val+1,n⟩ 2 ⊆ R.filter (fun j => ¬j<e.1.val+1) := by
    intro i hi
    obtain ⟨f,hf,hs,hfJ⟩ := mem_eventStarts.mp hi
    refine Finset.mem_filter.mpr ⟨mem_eventStarts.mpr ⟨f,hf,hs,Nat.zero_le _,hfJ.2⟩,?_⟩
    have := hfJ.1
    dsimp at this
    omega
  have hlc := Finset.card_le_card hl
  have hrc := Finset.card_le_card hr
  have hsum := Finset.card_filter_add_card_filter_not (s:=R) (fun j => j<e.1.val+1)
  have hcut := m3Final_cut_succ heR
  change (R.filter fun j => j<e.1.val+1).card = rank R e.1.val+1 at hcut
  have hleft := cut_eq_rank heR
  change (R.filter fun j => j<e.1.val).card = rank R e.1.val at hleft
  dsimp only [R] at *
  constructor <;> omega

/-- Every true centrally ranked physical level-two hull is valid and makes
recursive M₃ progress for every public cutoff. -/
theorem m3FinalHull_central_good {n : ℕ} (M : ℕ) (x : Word n) (e : SourceHull n)
    (he : IsEvent (extendWord x) 2 e.event)
    (hc : e.1.val ∈ centralStarts (eventStarts (extendWord x) (hostWindow n) 2)) :
    m3FinalGood M x (some (.inl (m3FinalHullLabel e))) := by
  have hv := m3FinalHullLabel_outputValid M e x he
  refine ⟨?_,?_⟩
  · change m3FinalHullValidity (m3FinalHullLabel e) x = true
    rw [m3FinalHullValidity_label]
    exact decide_eq_true he
  · by_cases hs : finiteEventCount 2 x < M
    · exact M3.hullProgress_small x _ hs hv
    · have hr := centralStarts_rank hc
      have hb := m3FinalHull_child_rank_bounds x e he
      dsimp only at hb
      have hL : 4*finiteEventCount 2 (M3.hullLeftWord x e.1) ≤ 3*finiteEventCount 2 x := by
        change 4*finiteEventCount 2 _ ≤ 3*(eventStarts (extendWord x) (hostWindow n) 2).card
        omega
      have hR : 4*finiteEventCount 2 (M3.hullRightWord x e.2.1) ≤ 3*finiteEventCount 2 x := by
        change 4*finiteEventCount 2 _ ≤ 3*(eventStarts (extendWord x) (hostWindow n) 2).card
        omega
      exact M3.hullProgress_large x (m3FinalHullLabel e) (by omega) hL hR

/-- On a full physical host, the actual centrally isolated hull event is included
in exact final validity and recursive progress after signed-hull relabeling. -/
theorem m3FinalSampledHulls_good_mass {n : ℕ} (M : ℕ) (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (hhost : p.J = hostWindow n) (t : ℕ) (x : Word n) :
    prepEventMass (m3FinalSampledHulls p hJ t) x
      (M3HullIn p.J (centralStarts (m3FinalSources p x)) x) ≤
      prepEventMass (m3FinalHulls (m3FinalSampledHulls p hJ t)) x (m3FinalGood M x) := by
  rw [m3FinalHulls,prepEventMass_relabel]
  apply prepEventMass_mono
  intro o ho
  cases o with
  | none => exact False.elim ho
  | some e =>
    apply m3FinalHull_central_good M x e ho.1
    have hc := ho.2.2
    rw [m3FinalSources_eq_eventStarts,hhost] at hc
    exact hc

end MonoidProduct.FixedHeight
