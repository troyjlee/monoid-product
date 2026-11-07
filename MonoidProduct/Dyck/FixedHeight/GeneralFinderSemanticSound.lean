import MonoidProduct.Dyck.FixedHeight.GeneralFinderSemanticLists

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

namespace MonoidProduct.FixedHeight.GeneralFinder
open MonoidProduct.M2 CarrierBase

/-- Every present canonical extremal output is a genuine eligible event,
without correctness or volume promises. -/
theorem extremalSpec_some_valid {G D n : ℕ} (q : ℕ) (right : Bool) (b W : ℕ)
    (J : Window) (S : PublicMask) (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n)
    (hD : GeneralCarrier G D b J S) (x : Word n) (z : SourceHull n)
    (hz : extremalSpec q right b W J S hJ hhi hD x = some z) :
    EligibleHull q J S x z.event := by
  by_cases hk : carrierSize J S = 0
  · rw [extremalSpec,dite_eq_left hk] at hz
    cases hz
  · by_cases hn : J.length ≤ b
    · rw [extremalSpec,dite_eq_right hk,dite_eq_left hn] at hz
      obtain ⟨i,_,hi⟩ := scanSpec_some q right J S hhi W x _ z hz
      exact (pivotSpec_some_valid q J S hhi W i x z hi).1
    · have hL := firstHalf_within J hJ
      have hR := secondHalf_within J hJ
      have left (hz : extremalSpec q right b W J.firstHalf S (firstHalf_ordered J)
          (hL.2.trans hhi) (hD.restrict hL) x = some z) : EligibleHull q J S x z.event :=
        (extremalSpec_some_valid q right b W J.firstHalf S (firstHalf_ordered J)
          (hL.2.trans hhi) (hD.restrict hL) x z hz).host_mono hL
      have rightChild (hz : extremalSpec q right b W J.secondHalf S (secondHalf_ordered J hJ)
          (hR.2.trans hhi) (hD.restrict hR) x = some z) : EligibleHull q J S x z.event :=
        (extremalSpec_some_valid q right b W J.secondHalf S (secondHalf_ordered J hJ)
          (hR.2.trans hhi) (hD.restrict hR) x z hz).host_mono hR
      have cross (xs : List (Option (SourceHull n)))
          (hc : crossingListSpec q right J S hhi W x xs = some z) : EligibleHull q J S x z.event := by
        obtain ⟨a,_,ha⟩ := crossingListSpec_some q right J S hhi W x xs z hc
        exact (pivotSpec_some_valid q J S hhi W a.1 x z ha).1
      rw [extremalSpec,dite_eq_right hk,dite_eq_right hn] at hz
      dsimp only at hz
      cases right <;> simp only [Bool.false_eq_true,↓reduceIte] at hz left rightChild cross
      · split_ifs at hz
        · exact left hz
        · cases hc : crossingListSpec q false J S hhi W x (List.ofFn fun r : Fin q =>
            extremalSpec r.val true b W J.firstHalf S (firstHalf_ordered J)
              (hL.2.trans hhi) (hD.restrict hL) x) with
          | none => exact rightChild (by simpa only [hc,Option.or] using hz)
          | some a =>
            have haz : a = z := by simpa only [hc,Option.or,Option.some.injEq] using hz
            subst a
            exact cross _ hc
      · split_ifs at hz
        · exact rightChild hz
        · cases hc : crossingListSpec q true J S hhi W x (List.ofFn fun r : Fin q =>
            extremalSpec r.val true b W J.firstHalf S (firstHalf_ordered J)
              (hL.2.trans hhi) (hD.restrict hL) x) with
          | none => exact left (by simpa only [hc,Option.or] using hz)
          | some a =>
            have haz : a = z := by simpa only [hc,Option.or,Option.some.injEq] using hz
            subst a
            exact cross _ hc
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.scale_pos hn).1
  · exact (finderHalf_bounds J hD.scale_pos hn).2.1

end MonoidProduct.FixedHeight.GeneralFinder
