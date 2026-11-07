import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderPhysical

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2000

/-! # Depth-summable correctness of the physical E₂ finder -/
namespace MonoidProduct.FixedHeight.EligibleTwoFinder
open MonoidProduct.M2 CarrierBase
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
open MonoidProduct.ColoredInversion

/-- Restricting a physical host can only decrease its lower-event volume. -/
theorem liftVolume_two_restrict {n : ℕ} {J H : Window} {S : PublicMask}
    (hH : H.Within J) (x : M2Word n) : liftVolume 2 H S x ≤ liftVolume 2 J S x :=
  lowerEventVolume_restrict hH (Finset.Subset.refl _) 2

/-- The physical recursion attains its canonical output with a summable error,
independent of carrier cardinality and physical word length. -/
theorem physicalFinder_correct (F : DetectorFamily) {n : ℕ} (b W : ℕ)
    (J : Window) (S : PublicMask) (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n)
    (hD : CarrierDensity b J S) (t : ℕ) (x : M2Word n)
    (hV : liftVolume 2 J S x ≤ W) :
    1 - physicalError t ≤ (physicalFinder F b W J S hJ hhi hD t).prob x
      (physicalFinderSpec b W J S hJ hhi hD x) := by
  by_cases hk : carrierSize J S = 0
  · rw [physicalFinder, dite_eq_left hk, physicalFinderSpec, dite_eq_left hk,
      Preparation.pure_prob]
    simp only [ite_true]
    have h : 0 ≤ physicalError t := by unfold physicalError; positivity
    linarith
  · by_cases hn : J.length ≤ b
    · rw [physicalFinder, dite_eq_right hk, dite_eq_left hn,
        physicalFinderSpec, dite_eq_right hk, dite_eq_left hn]
      have hc := base_correct J S hhi W t (cappedBaseList J S hhi) x
      have hcard := hD.finderUpper.small hD.lower.1
        (show J.Within J from ⟨le_rfl,le_rfl⟩) hn
      have hlen : ((cappedBaseList J S hhi).length : ℝ) ≤ 32 := by
        have hh : ((cappedBaseList J S hhi).length : ℝ) ≤ carrierSize J S := by
          exact_mod_cast cappedBaseList_length J S hhi hJ
        linarith
      have hp := pivotError_le t
      have hnon : 0 ≤ pivotError t := by unfold pivotError; positivity
      unfold physicalError
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/4) t]
    · have hL := firstHalf_within J hJ
      have hR := secondHalf_within J hJ
      let left := physicalFinder F b W J.firstHalf S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.restrict hL) (t+1)
      let right := physicalFinder F b W J.secondHalf S (secondHalf_ordered J hJ)
        (hR.2.trans hhi) (hD.restrict hR) (t+1)
      let ls := physicalFinderSpec b W J.firstHalf S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.restrict hL) x
      let rs := physicalFinderSpec b W J.secondHalf S (secondHalf_ordered J hJ)
        (hR.2.trans hhi) (hD.restrict hR) x
      let cs := crossingSpec J S hJ hhi hD W x
      have hl : 1 - physicalError (t+1) ≤ left.prob x ls :=
        physicalFinder_correct F b W J.firstHalf S (firstHalf_ordered J)
          (hL.2.trans hhi) (hD.restrict hL) (t+1) x
          ((liftVolume_two_restrict hL x).trans hV)
      have hr : 1 - physicalError (t+1) ≤ right.prob x rs :=
        physicalFinder_correct F b W J.secondHalf S (secondHalf_ordered J hJ)
          (hR.2.trans hhi) (hD.restrict hR) (t+1) x
          ((liftVolume_two_restrict hR x).trans hV)
      let after : Option (SourceHull n) → Preparation (Fin n) LazyLetter (Option (SourceHull n)) :=
        fun o => match o with
        | none => right
        | some e => Preparation.pure (some e)
      have he0 : 0 ≤ physicalError (t+1) := by unfold physicalError; positivity
      have hc0 : 0 ≤ crossingError t := by
        unfold crossingError cappedFinderError pivotError; positivity
      have ha : 1 - physicalError (t+1) ≤ (after cs).prob x (cs.or rs) := by
        cases hc : cs with
        | none => simpa only [after, Option.or] using hr
        | some e =>
            simp only [after, Option.or, Preparation.pure_prob, ite_true]
            linarith
      have hcross := bind_correct_of_label (crossing J S hJ hhi hD W t) after x cs
        (cs.or rs) he0 (crossing_correct J S hJ hhi hD W t x hV) ha
      let Q := fun yes : Bool => if yes then left else (crossing J S hJ hhi hD W t).bind after
      have hQ : 1 - (crossingError t + physicalError (t+1)) ≤
          (Q (eventPredicate 2 J.firstHalf S x)).prob x
            (if eventPredicate 2 J.firstHalf S x then ls else cs.or rs) := by
        cases hd : eventPredicate 2 J.firstHalf S x with
        | false => simpa only [Q, Bool.false_eq_true, ite_false, sub_add_eq_sub_sub] using hcross
        | true =>
            simp only [Q, ite_true]
            linarith
      have hd := detector_correct F J.firstHalf S (hL.2.trans hhi)
        (hD.restrict hL) W t x (Or.inr ((liftVolume_two_restrict hL x).trans hV))
      have hwhole := bind_correct_of_label
        (detector F J.firstHalf S (hL.2.trans hhi) (hD.restrict hL) W t) Q x
        (eventPredicate 2 J.firstHalf S x) _ (add_nonneg hc0 he0) hd hQ
      rw [physicalFinder, dite_eq_right hk, dite_eq_right hn,
        physicalFinderSpec, dite_eq_right hk, dite_eq_right hn]
      change _ ≤ ((detector F J.firstHalf S (hL.2.trans hhi)
        (hD.restrict hL) W t).bind Q).prob x _
      have hlocal := crossingError_le t
      have hrec : physicalError (t+1) = 64 * (1/4:ℝ)^t := by
        unfold physicalError
        rw [pow_succ]
        ring
      have hpay : (1/4:ℝ)^t + (crossingError t + physicalError (t+1)) ≤ physicalError t := by
        rw [hrec]
        unfold physicalError
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/4) t]
      exact (sub_le_sub_left hpay 1).trans (by
        simpa only [sub_add_eq_sub_sub] using hwhole)
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.lower.1 hn).1
  · exact (finderHalf_bounds J hD.lower.1 hn).2.1

end MonoidProduct.FixedHeight.EligibleTwoFinder
