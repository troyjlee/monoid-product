import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderPhysicalSound
import MonoidProduct.Dyck.FixedHeight.EventOneSuccessorCharge

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2000

/-! # All-supported-path physical span cap for E₂ finding -/
namespace MonoidProduct.FixedHeight.EligibleTwoFinder
open MonoidProduct.M2 CarrierBase
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
open MonoidProduct.ColoredInversion

/-- A target hull is no wider than the enclosing pair measured by its successor routine. -/
theorem targetHull_width {n : ℕ} (J : Window) (o : EligibleLiftOutput n) (z : SourceHull n)
    (hz : targetHull o = some z) : eventHullWidth z.1 z.2.1 ≤ eventOneOutputSpan J o := by
  cases o with
  | pair e f =>
      cases hz
      dsimp [eventHullWidth,eventOneOutputSpan,SourceHull.event]
      omega
  | fail => cases hz
  | empty => cases hz
  | split e f => cases hz
  | endEvent e => cases hz

/-- Every measured target from a pivot, even an incorrect one, obeys both public span caps. -/
theorem pivot_span {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W t : ℕ) (i : Fin n) (x : M2Word n) (z : SourceHull n)
    (hz : 0 < (pivot J S hhi W t i).prob x (some z)) :
    eventHullWidth z.1 z.2.1 ≤ min J.length W := by
  obtain ⟨o,_,ho⟩ := bind_support (cappedAfterPivot J S hhi W t i)
    (afterSource J S hhi W t) x (some z) hz
  cases o with
  | pair a c sign =>
      obtain ⟨p,hp,he⟩ := relabel_support (eventOneSuccessor J S hhi W t (a,c,sign))
        targetHull x (some z) ho
      exact (targetHull_width J p z he).trans
        (eventOneSuccessor_support J S hhi W t (a,c,sign) x p hp).2
  | zero => have he := pure_support none (some z) x ho; cases he
  | fail => have he := pure_support none (some z) x ho; cases he
  | split a c => have he := pure_support none (some z) x ho; cases he

/-- Optional candidate checks retain the same all-path span bound. -/
theorem finishAddress_span {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W t : ℕ) (a : Option (Fin n)) (x : M2Word n) (z : SourceHull n)
    (hz : 0 < (finishAddress J S hhi W t a).prob x (some z)) :
    eventHullWidth z.1 z.2.1 ≤ min J.length W := by
  cases a with
  | none => have he := pure_support none (some z) x hz; cases he
  | some i => exact pivot_span J S hhi W t i x z hz

/-- Choosing the earlier supported candidate does not enlarge its physical span. -/
theorem checkCandidates_span {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W t : ℕ) (a c : Option (Fin n)) (x : M2Word n) (z : SourceHull n)
    (hz : 0 < (checkCandidates J S hhi W t a c).prob x (some z)) :
    eventHullWidth z.1 z.2.1 ≤ min J.length W := by
  obtain ⟨u,hu,hv⟩ := bind_support (finishAddress J S hhi W t a)
    (fun u => (finishAddress J S hhi W t c).relabel (leastHull u)) x (some z) hz
  obtain ⟨v,hv,he⟩ := relabel_support (finishAddress J S hhi W t c)
    (leastHull u) x (some z) hv
  rcases leastHull_some he with rfl | rfl
  · exact finishAddress_span J S hhi W t a x z hu
  · exact finishAddress_span J S hhi W t c x z hv

/-- Both physical crossing searches retain the same cap on every measured history. -/
theorem crossing_span {n b : ℕ} (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : CarrierDensity b J S)
    (W t : ℕ) (x : M2Word n) (z : SourceHull n)
    (hz : 0 < (crossing J S hJ hhi hD W t).prob x (some z)) :
    eventHullWidth z.1 z.2.1 ≤ min J.length W := by
  unfold crossing at hz
  obtain ⟨o,_,ho⟩ := bind_support _ _ x (some z) hz
  obtain ⟨a,_,ha⟩ := bind_support _ _ x (some z) ho
  exact checkCandidates_span J S hhi W t (labelStart o) a x z ha

/-- Every measured base-scan result inherits its actual pivot span cap. -/
theorem base_span {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W t : ℕ) (xs : List (Fin n)) (x : M2Word n) (z : SourceHull n)
    (hz : 0 < (base J S hhi W t xs).prob x (some z)) :
    eventHullWidth z.1 z.2.1 ≤ min J.length W := by
  induction xs with
  | nil => have he := pure_support none (some z) x hz; cases he
  | cons i xs ih =>
      obtain ⟨o,ho,hcont⟩ := bind_support (pivot J S hhi W t i)
        (fun o => match o with
        | none => base J S hhi W t xs
        | some e => Preparation.pure (some e)) x (some z) hz
      cases o with
      | none => exact ih hcont
      | some e =>
          have he := Option.some.inj (pure_support (some e) (some z) x hcont)
          subst e
          exact pivot_span J S hhi W t i x z ho

/-- Every supported physical-finder hull, on every input and every erroneous
history, has width at most min(host length, public allowance). -/
theorem physicalFinder_span (F : DetectorFamily) {n : ℕ} (b W : ℕ)
    (J : Window) (S : PublicMask) (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n)
    (hD : CarrierDensity b J S) (t : ℕ) (x : M2Word n) (z : SourceHull n)
    (hz : 0 < (physicalFinder F b W J S hJ hhi hD t).prob x (some z)) :
    eventHullWidth z.1 z.2.1 ≤ min J.length W := by
  by_cases hk : carrierSize J S = 0
  · rw [physicalFinder,dite_eq_left hk] at hz
    have he := pure_support none (some z) x hz; cases he
  · by_cases hn : J.length ≤ b
    · rw [physicalFinder,dite_eq_right hk,dite_eq_left hn] at hz
      exact base_span J S hhi W t _ x z hz
    · have hL := firstHalf_within J hJ
      have hR := secondHalf_within J hJ
      let left := physicalFinder F b W J.firstHalf S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.restrict hL) (t+1)
      let right := physicalFinder F b W J.secondHalf S (secondHalf_ordered J hJ)
        (hR.2.trans hhi) (hD.restrict hR) (t+1)
      have hl (hz : 0 < left.prob x (some z)) : eventHullWidth z.1 z.2.1 ≤ min J.length W := by
        have h := physicalFinder_span F b W J.firstHalf S (firstHalf_ordered J)
          (hL.2.trans hhi) (hD.restrict hL) (t+1) x z hz
        apply h.trans (min_le_min _ le_rfl)
        dsimp [Window.firstHalf,Window.midpoint,Window.length]; omega
      have hr (hz : 0 < right.prob x (some z)) : eventHullWidth z.1 z.2.1 ≤ min J.length W := by
        have h := physicalFinder_span F b W J.secondHalf S (secondHalf_ordered J hJ)
          (hR.2.trans hhi) (hD.restrict hR) (t+1) x z hz
        apply h.trans (min_le_min _ le_rfl)
        dsimp [Window.secondHalf,Window.midpoint,Window.length]; omega
      let after : Option (SourceHull n) → Preparation (Fin n) LazyLetter (Option (SourceHull n)) :=
        fun o => match o with
        | none => right
        | some e => Preparation.pure (some e)
      let Q := fun yes : Bool => if yes then left else (crossing J S hJ hhi hD W t).bind after
      rw [physicalFinder,dite_eq_right hk,dite_eq_right hn] at hz
      change 0 < ((detector F J.firstHalf S (hL.2.trans hhi)
        (hD.restrict hL) W t).bind Q).prob x (some z) at hz
      obtain ⟨yes,_,hyes⟩ := bind_support _ Q x (some z) hz
      cases yes with
      | true => exact hl hyes
      | false =>
          obtain ⟨o,ho,hcont⟩ := bind_support (crossing J S hJ hhi hD W t) after x (some z) hyes
          cases o with
          | none => exact hr hcont
          | some e =>
              have he := Option.some.inj (pure_support (some e) (some z) x hcont)
              subst e
              exact crossing_span J S hJ hhi hD W t x z ho
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.lower.1 hn).1
  · exact (finderHalf_bounds J hD.lower.1 hn).2.1

end MonoidProduct.FixedHeight.EligibleTwoFinder
