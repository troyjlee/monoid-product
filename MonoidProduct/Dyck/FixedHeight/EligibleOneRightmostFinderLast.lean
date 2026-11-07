import MonoidProduct.Dyck.FixedHeight.EligibleOneRightmostFinderSound

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 1500

/-! # Maximal physical start of the canonical rightmost eligible event -/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2 MonoidProduct.Infix.CappedQueryStopped

/-- Under the closed-volume promise, the returned complete eligible reset
has maximal physical start, for every public spacing parameter b. -/
theorem rightmostFinderSpec_last {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S) (x : M2Word n)
    (hV : localClosedVolume x J S ≤ W) (i j : Fin n) (sign : Bool)
    (he : rightmostFinderSpec b W J S hJ hhi hD x = .pair i j sign)
    (a : ℕ) (ha : IsEligibleReset (extendWord x) J S.starts a) : a ≤ i.val := by
  by_cases hk : carrierSize J S = 0
  · rw [rightmostFinderSpec, dite_eq_left hk] at he
    cases he
  · by_cases hn : J.length ≤ b
    · rw [rightmostFinderSpec, dite_eq_right hk, dite_eq_left hn] at he
      exact cappedBaseSpec_reverse_max J S hhi W x hV i j sign he a ha
    · have hL := firstHalf_within J hJ
      have hR := secondHalf_within J hJ
      have left (he : rightmostFinderSpec b W J.firstHalf S (firstHalf_ordered J)
          (hL.2.trans hhi) (hD.restrict hL) x = .pair i j sign)
          (haL : IsEligibleReset (extendWord x) J.firstHalf S.starts a) : a ≤ i.val :=
        rightmostFinderSpec_last b W J.firstHalf S (firstHalf_ordered J)
          (hL.2.trans hhi) (hD.restrict hL) x
          ((localClosedVolume_restrict hL x).trans hV) i j sign he a haL
      have right (he : rightmostFinderSpec b W J.secondHalf S (secondHalf_ordered J hJ)
          (hR.2.trans hhi) (hD.restrict hR) x = .pair i j sign) : a ≤ i.val := by
        have hvR := rightmostFinderSpec_pair_valid b W J.secondHalf S (secondHalf_ordered J hJ)
          (hR.2.trans hhi) (hD.restrict hR) x i j sign he
        have hi := (mem_eligible.mp hvR.1).2.1
        change J.midpoint ≤ i.val at hi
        rcases eligibleReset_midpoint_cases ha with haL | ⟨z, hcross⟩ | haR
        · have ha0 := (mem_eligible.mp haL.1).2.2
          change a < J.midpoint at ha0
          omega
        · have ha0 := (mem_eligible.mp hcross.1).2.2
          change a < J.midpoint at ha0
          omega
        · exact rightmostFinderSpec_last b W J.secondHalf S (secondHalf_ordered J hJ)
            (hR.2.trans hhi) (hD.restrict hR) x
            ((localClosedVolume_restrict hR x).trans hV) i j sign he a haR
      rw [rightmostFinderSpec, dite_eq_right hk, dite_eq_right hn] at he
      dsimp only at he
      split_ifs at he with hr
      · exact right he
      · have hz := eligiblePredicate_false.mp (Bool.eq_false_of_not_eq_true hr)
        have notRight : ¬IsEligibleReset (extendWord x) J.secondHalf S.starts a := by
          intro hh
          have hp : 0 < localResetCount x J.secondHalf S :=
            Finset.card_pos.mpr ⟨a, mem_eligibleResets.mpr hh⟩
          omega
        cases hm : canonicalRightmost (finderList J.firstHalf S.starts (hL.2.trans hhi)) x with
        | none =>
            rw [hm] at he
            rcases eligibleReset_midpoint_cases ha with haL | ⟨z, hc⟩ | haR
            · exact left he haL
            · have hm0 := finderList_rightmost_none J.firstHalf S.starts (hL.2.trans hhi) x hm
              have hp := (eligibleCrossing_rightmost hc).1
              rw [hm0] at hp
              exact False.elim (Finset.notMem_empty _ hp)
            · exact False.elim (notRight haR)
        | some p =>
            rw [hm] at he
            dsimp only at he
            have hpiv := finderList_rightmost_spec J.firstHalf S.starts (hL.2.trans hhi) x p hm
            split_ifs at he with hpair
            · have hip := cappedAfterPivotSpec_pair_start J S hhi W p i j sign x he
              rcases eligibleReset_midpoint_cases ha with haL | ⟨z, hc⟩ | haR
              · obtain ⟨ha0, z, hz, hactive, hs⟩ := haL
                have hle := hpiv.2 a (mem_eligibleActive.mpr ⟨ha0, hactive.2.1⟩)
                have hipv := congrArg Fin.val hip
                omega
              · have heq := hpiv.unique (eligibleCrossing_rightmost hc)
                have hipv := congrArg Fin.val hip
                omega
              · exact False.elim (notRight haR)
            · rcases eligibleReset_midpoint_cases ha with haL | ⟨z, hc⟩ | haR
              · exact left he haL
              · have heq := hpiv.unique (eligibleCrossing_rightmost hc)
                exact False.elim (cappedPivot_no_crossing J S hJ hhi W x p hV hpair z
                  (by simpa only [heq] using hc))
              · exact False.elim (notRight haR)
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.1 hn).1
  · exact (finderHalf_bounds J hD.1 hn).2.1

end MonoidProduct.FixedHeight.CarrierBase
