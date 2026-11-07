import MonoidProduct.Dyck.FixedHeight.EventSuccessorWindow

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual capped level-one successor and finite lift classifier

The single physical search starts after the source start, including overlaps.
A truncated absence is FAIL. END requires reaching the actual host endpoint.
-/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation MonoidProduct.ColoredInversion
attribute [local instance] Classical.propDecidable

/-- Entirely public source guard. A purported source outside the cap is rejected
before any physical query; eligible starts never replace the physical carrier. -/
def eventOneSuccessorGuard {n : ℕ} (J : Window) (S : PublicMask) (W : ℕ)
    (e : SourceHull n) : Prop :=
  e.event.start ∈ eligible J S.starts ∧ e.event.start ≤ e.event.finish ∧
    e.event.finish < min J.hi (e.event.start + W) ∧ 1 ≤ W

/-- The public guard makes the single whole successor window ordered. -/
theorem eventOneSuccessor_ordered {n : ℕ} {J : Window} {S : PublicMask} {W : ℕ}
    {e : SourceHull n} (h : eventOneSuccessorGuard J S W e) :
    (cappedSuccessorWindow J W e.event.start).lo ≤
      (cappedSuccessorWindow J W e.event.start).hi := by
  have hi := (mem_eligible.mp h.1).2
  dsimp [cappedSuccessorWindow]
  have hw := h.2.2.2
  omega

/-- Public classification of the searched successor. Both final hull endpoints
are range checked even on erroneous measurement paths. -/
noncomputable def classifyEventOneSuccessor {n : ℕ} (J : Window) (S : PublicMask)
    (W : ℕ) (e : SourceHull n) (o : EligibleLabel n) : EligibleLiftOutput n :=
  if eventOneSuccessorGuard J S W e then
    match o with
    | .pair i j b =>
        let f : SourceHull n := (i,j,b)
        if f.event.start ≤ f.event.finish ∧
            f.event.Within (cappedSuccessorWindow J W e.event.start) then
          if e.event.sign = f.event.sign then .pair e f else .split e f
        else .fail
    | .zero => if (cappedSuccessorWindow J W e.event.start).hi = J.hi then .endEvent e else .fail
    | _ => .fail
  else .fail

/-- One actual physical first-event search, followed by query-free public classification. -/
noncomputable def eventOneSuccessor {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (e : SourceHull n) :
    Preparation (Fin n) LazyLetter (EligibleLiftOutput n) :=
  if h : eventOneSuccessorGuard J S W e then
    (eventOneSearch (cappedSuccessorWindow J W e.event.start) (eventOneSuccessor_ordered h)
      (cappedSuccessorWindow_hi J hhi W e.event.start) t).relabel
      (classifyEventOneSuccessor J S W e)
  else Preparation.pure .fail

/-- The canonical output of the same whole-window successor and public classifier. -/
noncomputable def eventOneSuccessorSpec {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (e : SourceHull n) (x : M2Word n) : EligibleLiftOutput n :=
  if h : eventOneSuccessorGuard J S W e then
    classifyEventOneSuccessor J S W e
      (eventOneSearchSpec (cappedSuccessorWindow J W e.event.start) (eventOneSuccessor_ordered h)
        (cappedSuccessorWindow_hi J hhi W e.event.start) x)
  else .fail

/-- Physical enclosing span charged to a final lift output. END runs to the actual host end. -/
def eventOneOutputSpan {n : ℕ} (J : Window) : EligibleLiftOutput n → ℕ
  | .pair e f | .split e f =>
      max e.event.finish f.event.finish + 1 - min e.event.start f.event.start
  | .endEvent e => J.hi - e.event.start
  | _ => 0

/-- Every classified path has final physical span at most the public W,
including outputs obtained from erroneous or malformed search labels. -/
theorem classifyEventOneSuccessor_span {n : ℕ} (J : Window) (S : PublicMask)
    (W : ℕ) (e : SourceHull n) (o : EligibleLabel n) :
    eventOneOutputSpan J (classifyEventOneSuccessor J S W e o) ≤ W := by
  unfold classifyEventOneSuccessor
  by_cases hg : eventOneSuccessorGuard J S W e
  · rw [ite_eq_left hg]
    cases o with
    | pair i j b =>
        dsimp only
        split_ifs with hf hs
        · have he := hg.2.2.1
          have hfw := hf.2
          dsimp [SignedEvent.Within, cappedSuccessorWindow] at hfw
          dsimp [eventOneOutputSpan]
          omega
        · have he := hg.2.2.1
          have hfw := hf.2
          dsimp [SignedEvent.Within, cappedSuccessorWindow] at hfw
          dsimp [eventOneOutputSpan]
          omega
        · exact Nat.zero_le _
    | zero =>
        dsimp only
        split_ifs with hh
        · dsimp [cappedSuccessorWindow] at hh
          dsimp [eventOneOutputSpan]
          omega
        · exact Nat.zero_le _
    | split i j => exact Nat.zero_le _
    | fail => exact Nat.zero_le _
  · rw [ite_eq_right hg]
    exact Nat.zero_le _

/-- Every supported final label inherits the public span bound, with no input promise. -/
theorem eventOneSuccessor_span {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W t : ℕ) (e : SourceHull n) (x : M2Word n) (p : EligibleLiftOutput n)
    (hp : 0 < (eventOneSuccessor J S hhi W t e).prob x p) : eventOneOutputSpan J p ≤ W := by
  unfold eventOneSuccessor at hp
  split_ifs at hp with hg
  · obtain ⟨o,ho,he⟩ := relabel_support _ _ x p hp
    rw [← he]
    exact classifyEventOneSuccessor_span J S W e o
  · have he : p = .fail := by
      by_contra h
      simp [pure_prob, Ne.symm h] at hp
    subst p
    exact Nat.zero_le _

/-- The finite procedure pays root physical cap length on every input.
No event-success or volume promise is used to bound its expected query cost. -/
theorem eventOneSuccessor_cost {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W t : ℕ) (e : SourceHull n) (x : M2Word n) :
    (eventOneSuccessor J S hhi W t e).cost x ≤
      32 * cappedFinderLocalConstant 1 * ((t : ℝ)+32) * Real.sqrt (min J.length W : ℝ) := by
  unfold eventOneSuccessor
  split_ifs with hg
  · change (eventOneSearch _ _ _ t).cost x ≤ _
    apply (eventOneSearch_cost _ _ _ t x).trans
    have hlen := (cappedSuccessorWindow_bounds (W := W)
      (mem_positions.mpr (mem_eligible.mp hg.1).2)).1
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hlen))
    have := cappedFinderLocalConstant_nonneg (C := 1) (by norm_num)
    positivity
  · change (0 : ℝ) ≤ _
    have := cappedFinderLocalConstant_nonneg (C := 1) (by norm_num)
    positivity

/-- The canonical successor/classification output has the same all-input accuracy
as the one whole-window first-event search. -/
theorem eventOneSuccessor_correct {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W t : ℕ) (e : SourceHull n) (x : M2Word n) :
    1 - 6 * (1 / 4 : ℝ)^t ≤
      (eventOneSuccessor J S hhi W t e).prob x (eventOneSuccessorSpec J S hhi W e x) := by
  unfold eventOneSuccessor eventOneSuccessorSpec
  split_ifs with hg
  · exact (eventOneSearch_correct _ _ _ t x).trans (relabel_prob_ge _ _ x _)
  · simp only [pure_prob, ite_true]
    have hn : 0 ≤ (1 / 4 : ℝ)^t := by positivity
    linarith

end MonoidProduct.FixedHeight
