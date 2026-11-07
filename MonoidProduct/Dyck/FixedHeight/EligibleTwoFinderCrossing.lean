import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderPivotCorrect

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact two-candidate physical midpoint geometry for level-two finding

A crossing target starts either at the last complete eligible source event in
the left window, or at the unique crossing level-one source. The latter starts
at the actual rightmost eligible active letter of that window. These are two
physical searches; they are not requests for hidden event ranks.
-/
namespace MonoidProduct.FixedHeight.EligibleTwoFinder
open MonoidProduct.M2 CarrierBase

/-- A rightmost complete eligible source hull in a physical window. -/
def RightmostEvent (x : ℕ → LazyLetter) (q : ℕ) (J : Window) (E : Finset ℕ)
    (e : SignedEvent) : Prop :=
  IsEvent x q e ∧ e.Within J ∧ e.start ∈ E ∧
    ∀ f, IsEvent x q f → f.Within J → f.start ∈ E → f.start ≤ e.start

/-- If the first source ends before a cut but its successor reaches the cut,
it is the rightmost complete eligible source on the left, at every level. -/
theorem crossing_complete_source_rightmost {x : ℕ → LazyLetter} {q c : ℕ}
    {J : Window} {E : Finset ℕ} {e f : SignedEvent}
    (hef : ConsecutiveEvent x q e f) (heJ : e.Within J) (heE : e.start ∈ E)
    (hec : e.finish < c) (hcf : c ≤ f.finish) :
    RightmostEvent x q ⟨J.lo, c⟩ E e := by
  refine ⟨hef.1, ⟨heJ.1, hec⟩, heE, ?_⟩
  intro g hg hgJ _
  by_contra hn
  have hfg := hef.no_between hg (by omega)
  have hfinish := event_finish_mono hef.2.1 hg hfg
  have hgc : g.finish < c := hgJ.2
  omega

/-- A level-one source crossing a cut begins at the rightmost eligible active
physical letter on the left, despite arbitrary ineligible active blockers. -/
theorem crossing_one_rightmost_active {x : ℕ → LazyLetter} {c : ℕ}
    {J : Window} {E : Finset ℕ} {e : SignedEvent} (he : IsEvent x 1 e)
    (heJ : e.Within J) (heE : e.start ∈ E) (hec : e.start < c) (hce : c ≤ e.finish) :
    RightmostEligible x ⟨J.lo, c⟩ E e.start := by
  have hgap := (isEvent_one_iff.mp he).1
  refine ⟨mem_eligibleActive.mpr ⟨mem_eligible.mpr ⟨heE, heJ.1, hec⟩, hgap.2.1⟩, ?_⟩
  intro i hi
  obtain ⟨hiE, hia⟩ := mem_eligibleActive.mp hi
  have hic : i < c := (mem_eligible.mp hiE).2.2
  by_contra hn
  exact hia (hgap.2.2.2 i (by omega) (by omega))

/-- Every eligible crossing level-two hull starts at one of precisely the two
physical candidate types: last complete left source, or rightmost active left
letter. This is the geometric routing fact needed by shrinking-window search. -/
theorem crossing_two_candidates {x : ℕ → LazyLetter} {c : ℕ} {J : Window}
    {E : Finset ℕ} {h : SignedEvent} (hh : IsEvent x 2 h) (hhJ : h.Within J)
    (hhE : h.start ∈ E) (hstart : h.start < c) (hfinish : c ≤ h.finish) :
    (∃ e, RightmostEvent x 1 ⟨J.lo,c⟩ E e ∧ e.start = h.start) ∨
      RightmostEligible x ⟨J.lo,c⟩ E h.start := by
  obtain ⟨e, f, hef, _, rfl⟩ := hh
  have heJ : e.Within J :=
    ⟨hhJ.1, (event_finish_strictMono hef.1 hef.2.1 hef.2.2.1).trans hhJ.2⟩
  by_cases hec : e.finish < c
  · exact Or.inl ⟨e, crossing_complete_source_rightmost hef heJ hhE hec hfinish, rfl⟩
  · exact Or.inr (crossing_one_rightmost_active (e := e) hef.1 heJ hhE hstart (by omega))

/-- Rightmost complete eligible source hulls are unique. This rules out an
arbitrary witness substitute for the required physical rightmost search. -/
theorem RightmostEvent.unique {x : ℕ → LazyLetter} {q : ℕ} {J : Window}
    {E : Finset ℕ} {e f : SignedEvent}
    (he : RightmostEvent x q J E e) (hf : RightmostEvent x q J E f) : e = f :=
  event_start_injective he.1 hf.1
    (le_antisymm (hf.2.2.2 e he.1 he.2.1 he.2.2.1) (he.2.2.2 f hf.1 hf.2.1 hf.2.2.1))

/-- Every target in a split physical host is wholly left, wholly right, or
has one of the two canonical crossing-start types. -/
theorem event_two_split_routes {x : ℕ → LazyLetter} {c : ℕ} {J : Window}
    {E : Finset ℕ} {h : SignedEvent} (hh : IsEvent x 2 h) (hhJ : h.Within J)
    (hhE : h.start ∈ E) :
    h.Within ⟨J.lo,c⟩ ∨ h.Within ⟨c,J.hi⟩ ∨
      (∃ e, RightmostEvent x 1 ⟨J.lo,c⟩ E e ∧ e.start = h.start) ∨
        RightmostEligible x ⟨J.lo,c⟩ E h.start := by
  by_cases hs : c ≤ h.start
  · exact Or.inr (Or.inl ⟨hs, hhJ.2⟩)
  · by_cases hf : h.finish < c
    · exact Or.inl ⟨hhJ.1, hf⟩
    · exact Or.inr (Or.inr (crossing_two_candidates hh hhJ hhE (by omega) (by omega)))

end MonoidProduct.FixedHeight.EligibleTwoFinder
