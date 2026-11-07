import MonoidProduct.Dyck.FixedHeight.GeneralEventSearchCorrect
import MonoidProduct.Dyck.FixedHeight.GeneralEventSearchCost
import MonoidProduct.Dyck.FixedHeight.EventOneSuccessorCorrect

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Height-parametric capped physical successor

The successor starts after START, not after FINISH. Every erroneous history is
range checked, and truncated absence is never certified as END. Native block
products remain an explicit lower-height induction input.
-/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.ColoredInversion
attribute [local instance] Classical.propDecidable

/-- Convert a full signed hull to the existing finite public label alphabet. -/
def generalHullLabel {n : ℕ} : Option (SourceHull n) → EligibleLabel n
  | none => .zero
  | some e => .pair e.1 e.2.1 e.2.2

/-- Actual successor search in the publicly capped physical window. -/
noncomputable def generalSuccessor {q n : ℕ} (F : NativeBlockFamily q)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ) (e : SourceHull n) :
    Preparation (Fin n) LazyLetter (EligibleLiftOutput n) :=
  if eventOneSuccessorGuard J S W e then
    (generalEventSearch F (cappedSuccessorWindow J W e.event.start)
      (cappedSuccessorWindow_hi J hhi W e.event.start) t).relabel
      (fun o => classifyEventOneSuccessor J S W e (generalHullLabel o))
  else Preparation.pure .fail

/-- Canonical capped successor, including explicit failure and actual host END. -/
noncomputable def generalSuccessorSpec (q : ℕ) {n : ℕ}
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W : ℕ)
    (e : SourceHull n) (x : Word n) : EligibleLiftOutput n :=
  if eventOneSuccessorGuard J S W e then
    classifyEventOneSuccessor J S W e (generalHullLabel
      (generalEventSearchSpec q (cappedSuccessorWindow J W e.event.start)
        (cappedSuccessorWindow_hi J hhi W e.event.start) x))
  else .fail

/-- Every input and every measured source obeys the public root-cap bound. -/
theorem generalSuccessor_cost {q n : ℕ} (F : NativeBlockFamily q)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ)
    (e : SourceHull n) (x : Word n) :
    (generalSuccessor F J S hhi W t e).cost x ≤
      generalEventSearchConstant F * (t+16) * Real.sqrt (min J.length W : ℝ) := by
  unfold generalSuccessor
  split_ifs with hg
  · change (generalEventSearch F _ _ t).cost x ≤ _
    apply (generalEventSearch_cost F _ _ t x).trans
    have hlen := (cappedSuccessorWindow_bounds (W := W)
      (mem_positions.mpr (mem_eligible.mp hg.1).2)).1
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hlen))
    positivity [generalEventSearchConstant_pos F]
  · change (0 : ℝ) ≤ _
    positivity [generalEventSearchConstant_pos F]

/-- Direct fourth-root charging of the public cap adds no height logarithms. -/
theorem generalSuccessor_fourthRoot_cost {q n : ℕ} (F : NativeBlockFamily q)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ)
    (e : SourceHull n) (x : Word n) :
    (generalSuccessor F J S hhi W t e).cost x ≤
      generalEventSearchConstant F * (t+16) * finderRoot J.length W := by
  apply (generalSuccessor_cost F J S hhi W t e x).trans
  rw [← Nat.cast_min]
  apply mul_le_mul_of_nonneg_left (sqrt_min_le_finderRoot J.length W)
  positivity [generalEventSearchConstant_pos F]

/-- Canonical measured correctness is uniform, including malformed supplied sources. -/
theorem generalSuccessor_correct {q n : ℕ} (F : NativeBlockFamily q)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ)
    (e : SourceHull n) (x : Word n) :
    1 - 5*(1/8:ℝ)^(t+3) ≤ (generalSuccessor F J S hhi W t e).prob x
      (generalSuccessorSpec q J S hhi W e x) := by
  unfold generalSuccessor generalSuccessorSpec
  split_ifs with hg
  · exact (generalEventSearch_correct F _ _ t x).trans (relabel_prob_ge _ _ x _)
  · simp only [Preparation.pure_prob, ite_true]
    have hn : 0 ≤ (1/8:ℝ)^(t+3) := by positivity
    linarith

/-- Every final measured successor label has physical span at most W. -/
theorem generalSuccessor_span {q n : ℕ} (F : NativeBlockFamily q)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ)
    (e : SourceHull n) (x : Word n) (p : EligibleLiftOutput n)
    (hp : 0 < (generalSuccessor F J S hhi W t e).prob x p) :
    eventOneOutputSpan J p ≤ W := by
  unfold generalSuccessor at hp
  split_ifs at hp with hg
  · obtain ⟨o, _, he⟩ := relabel_support _ _ x p hp
    rw [← he]
    exact classifyEventOneSuccessor_span J S W e _
  · have he : p = .fail := by
      by_contra h
      simp [Preparation.pure_prob, Ne.symm h] at hp
    subst p
    exact Nat.zero_le _

/-- A genuine eligible source passes the cap guard at every height. -/
theorem generalSuccessorGuard_of_source {q n : ℕ} {J : Window} {S : PublicMask} {W : ℕ}
    {e : SourceHull n} {x : Word n} (he : IsEvent (extendWord x) q e.event)
    (heJ : e.event.Within J) (heE : e.event.start ∈ S.starts)
    (hV : lowerEventVolume (extendWord x) J S.starts (q+1) ≤ W) :
    eventOneSuccessorGuard J S W e := by
  have horder := event_start_le_finish he
  have hspan := (event_hull_span_le_volume he heJ heE).trans
    ((eventVolume_le_lower_succ (extendWord x) J S.starts q).trans hV)
  exact ⟨mem_eligible.mpr ⟨heE, heJ.1, horder.trans_lt heJ.2⟩, horder,
    lt_min heJ.2 (by omega), by omega⟩

/-- First complete event after START is the true consecutive successor, even
when the two hulls overlap. No hidden event-rank oracle occurs. -/
theorem generalEventSearchSpec_successor {q n : ℕ} {J : Window} {S : PublicMask} {W : ℕ}
    {e f : SourceHull n} {x : Word n} (hhi : J.hi ≤ n)
    (hg : eventOneSuccessorGuard J S W e) (he : IsEvent (extendWord x) q e.event)
    (hp : generalEventSearchSpec q (cappedSuccessorWindow J W e.event.start)
      (cappedSuccessorWindow_hi J hhi W e.event.start) x = some f) :
    SourcePairValid q J S x e f := by
  obtain ⟨hf, hfH, hfirst⟩ := generalEventSearchSpec_some q _ _ x f hp
  have heJ : e.event.Within J :=
    ⟨(mem_eligible.mp hg.1).2.1, (lt_min_iff.mp hg.2.2.1).1⟩
  have hstart : e.event.start < f.event.start := by
    have hh := hfH.1
    dsimp [cappedSuccessorWindow] at hh
    omega
  refine ⟨(mem_eligible.mp hg.1).1, heJ, ?_, he, hf, hstart, ?_⟩
  · exact ⟨heJ.1.trans hstart.le, hfH.2.trans_le (Nat.min_le_left _ _)⟩
  · intro g hge heg hgf
    have hfinish := event_finish_strictMono hge hf hgf
    have hwithin : g.Within (cappedSuccessorWindow J W e.event.start) :=
      ⟨by dsimp [cappedSuccessorWindow]; omega, hfinish.trans hfH.2⟩
    have hh := hfirst g hge hwithin
    omega

/-- The single cumulative-volume promise makes the classified canonical label
valid, with absence certified only at the actual host endpoint. -/
theorem generalSuccessorSpec_valid {q n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (e : SourceHull n) (x : Word n)
    (he : IsEvent (extendWord x) q e.event) (heJ : e.event.Within J)
    (heE : e.event.start ∈ S.starts)
    (hV : lowerEventVolume (extendWord x) J S.starts (q+1) ≤ W) :
    (generalSuccessorSpec q J S hhi W e x).Valid q J S x := by
  have hg := generalSuccessorGuard_of_source he heJ heE hV
  let H := cappedSuccessorWindow J W e.event.start
  let hn := cappedSuccessorWindow_hi J hhi W e.event.start
  rw [generalSuccessorSpec, ite_eq_left hg]
  cases hp : generalEventSearchSpec q H hn x with
  | none =>
    have hnone : ∀ f, IsEvent (extendWord x) q f → ¬f.Within H := by
      intro f hf hfH
      exact (generalEventSearchSpec_none q H hn x).mp hp ⟨f, hf, hfH⟩
    have hfull := capped_no_event_reaches_host he heJ heE hV hnone
    have hlast : IsLastEvent (extendWord x) J q e.event := by
      refine ⟨he, heJ, ?_⟩
      intro f hf hfJ hef
      exact hnone f hf ⟨by dsimp [H, cappedSuccessorWindow]; omega,
        by rw [hfull]; exact hfJ.2⟩
    simpa only [generalHullLabel, classifyEventOneSuccessor,
      ite_eq_left hg, ite_eq_left hfull]
      using (show (EligibleLiftOutput.endEvent e).Valid q J S x from ⟨heE, hlast⟩)
  | some f =>
    have hv := generalEventSearchSpec_successor hhi hg he hp
    have hh := generalEventSearchSpec_some q H hn x f hp
    have hguard : f.event.start ≤ f.event.finish ∧ f.event.Within H :=
      ⟨event_start_le_finish hh.1, hh.2.1⟩
    simp only [generalHullLabel, classifyEventOneSuccessor, ite_eq_left hg]
    rw [ite_eq_left hguard]
    split_ifs with hs
    · exact ⟨hv, hs⟩
    · exact ⟨hv, hs⟩

end MonoidProduct.FixedHeight
