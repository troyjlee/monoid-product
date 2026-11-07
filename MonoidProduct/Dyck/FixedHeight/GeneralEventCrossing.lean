import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderCrossing
import MonoidProduct.Dyck.FixedHeight.EventSuccessorWindow

set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace MonoidProduct.FixedHeight
open MonoidProduct.M2

/-- A crossing event starts at a rightmost complete eligible event of some
strictly lower level in the left window. Level zero includes active letters. -/
theorem general_crossing_rightmost_anchor {x : ℕ → LazyLetter} {q c : ℕ}
    {J : Window} {E : Finset ℕ} {h : SignedEvent} (hh : IsEvent x q h)
    (hhJ : h.Within J) (hhE : h.start ∈ E)
    (hstart : h.start < c) (hfinish : c ≤ h.finish) :
    ∃ r, r < q ∧ ∃ e, EligibleTwoFinder.RightmostEvent x r ⟨J.lo,c⟩ E e ∧
      e.start = h.start := by
  induction q generalizing h with
  | zero => have := hh.1; omega
  | succ q ih =>
    obtain ⟨e,f,hef,_,rfl⟩ := hh
    have heJ : e.Within J :=
      ⟨hhJ.1, (event_finish_strictMono hef.1 hef.2.1 hef.2.2.1).trans hhJ.2⟩
    by_cases hec : e.finish < c
    · exact ⟨q, by omega, e,
        EligibleTwoFinder.crossing_complete_source_rightmost hef heJ hhE hec hfinish, rfl⟩
    · obtain ⟨r,hr,a,ha,hs⟩ := ih hef.1 heJ hhE hstart (by omega)
      exact ⟨r, by omega, a, ha, hs⟩

/-- A positive-level hull is funded by the outgoing span of its first source,
so its whole physical span fits the cumulative strictly lower-level volume. -/
theorem general_event_hull_span_le_lowerVolume {x : ℕ → LazyLetter} {q : ℕ}
    {J : Window} {E : Finset ℕ} {h : SignedEvent} (hh : IsEvent x (q+1) h)
    (hhJ : h.Within J) (hhE : h.start ∈ E) :
    h.finish + 1 - h.start ≤ lowerEventVolume x J E (q+1) := by
  obtain ⟨e,f,hef,_,rfl⟩ := hh
  have heJ : e.Within J :=
    ⟨hhJ.1, (event_finish_strictMono hef.1 hef.2.1 hef.2.2.1).trans hhJ.2⟩
  have hc := eventOutgoingCells_card_le_volume hef.1 heJ hhE
  rw [eventOutgoingCells_of_consecutive hef hhJ.2, Nat.card_Icc] at hc
  exact hc.trans (eventVolume_le_lower_succ x J E q)

end MonoidProduct.FixedHeight
