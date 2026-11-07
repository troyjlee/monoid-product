import MonoidProduct.Dyck.FixedHeight.EligibleBaseFinderComplete

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2000

/-! # The dense canonical finder returns the first physical reset

The successor search used by a higher-event sampler starts strictly after a
source event's start. It must find the first reset, not an arbitrary witness.
-/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2

/-- A canonical pair always retains its explicitly queried pivot as its start. -/
theorem cappedAfterPivotSpec_pair_start {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (i a z : Fin n) (sign : Bool) (x : M2Word n)
    (he : cappedAfterPivotSpec J S hhi W i x = .pair a z sign) : a = i := by
  have hc := cappedAfterPivot_correct J S hhi W 0 i x
  rw [he] at hc
  have hp : 0 < (cappedAfterPivot J S hhi W 0 i).prob x (.pair a z sign) := by
    norm_num at hc
    linarith
  exact (cappedAfterPivot_pair_support J S hhi W 0 i a z sign x hp).1

/-- A specified canonical pair is valid on all inputs, without a volume premise. -/
theorem cappedFinderSpec_pair_valid {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S) (x : M2Word n)
    (i j : Fin n) (sign : Bool)
    (he : cappedFinderSpec b W J S hJ hhi hD x = .pair i j sign) :
    (EligibleLabel.pair i j sign).LocalValid J S.starts 0 x := by
  rcases cappedFinderSpec_sound b W J S hJ hhi hD x with hz | ⟨hp, hv⟩
  · rw [he] at hz
    cases hz
  · rwa [he] at hv

/-- A reset wholly in the left half precedes every midpoint-crossing reset. -/
theorem left_pair_before_crossing {n : ℕ} {J : Window} {S : PublicMask}
    {x : M2Word n} {i j : Fin n} {sign : Bool} {a z : ℕ}
    (hp : (EligibleLabel.pair i j sign).LocalValid J.firstHalf S.starts 0 x)
    (hc : EligibleCrossing (extendWord x) J S.starts a z) : i.val ≤ a := by
  have hi := (mem_eligible.mp hp.1).2.2
  have hz := (mem_positions.mp hc.2.1).1
  by_contra hn
  have hnone := hc.2.2.1.2.2.2 i.val (by omega) (by
    change J.midpoint ≤ z at hz
    change i.val < J.midpoint at hi
    omega)
  have hact := hp.2.2.1.2.1
  exact hact hnone

/-- For scale one, the canonical shrinking finder returns the earliest eligible
physical reset on the good-volume event. This is not an ordinal-event oracle. -/
theorem cappedFinderSpec_first {n : ℕ} (W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity 1 J S) (x : M2Word n)
    (hV : localClosedVolume x J S ≤ W) (i j : Fin n) (sign : Bool)
    (he : cappedFinderSpec 1 W J S hJ hhi hD x = .pair i j sign)
    (a : ℕ) (ha : IsEligibleReset (extendWord x) J S.starts a) : i.val ≤ a := by
  have hv := cappedFinderSpec_pair_valid 1 W J S hJ hhi hD x i j sign he
  by_cases hk : carrierSize J S = 0
  · rw [cappedFinderSpec, dite_eq_left hk] at he
    cases he
  · by_cases hn : J.length ≤ 1
    · have hi := (mem_eligible.mp hv.1).2
      have hj := mem_positions.mp hv.2.1
      have hij := hv.2.2.1.1
      dsimp [Window.length] at hn
      omega
    · have hL := firstHalf_within J hJ
      have hR := secondHalf_within J hJ
      have left (he : cappedFinderSpec 1 W J.firstHalf S (firstHalf_ordered J)
          (hL.2.trans hhi) (hD.restrict hL) x = .pair i j sign) : i.val ≤ a := by
        have hvL := cappedFinderSpec_pair_valid 1 W J.firstHalf S (firstHalf_ordered J)
          (hL.2.trans hhi) (hD.restrict hL) x i j sign he
        rcases eligibleReset_midpoint_cases ha with haL | ⟨z, hcross⟩ | haR
        · exact cappedFinderSpec_first W J.firstHalf S (firstHalf_ordered J)
            (hL.2.trans hhi) (hD.restrict hL) x
            ((localClosedVolume_restrict hL x).trans hV) i j sign he a haL
        · exact left_pair_before_crossing hvL hcross
        · have hi := (mem_eligible.mp hvL.1).2.2
          have ha0 := (mem_eligible.mp haR.1).2.1
          change i.val < J.midpoint at hi
          change J.midpoint ≤ a at ha0
          omega
      have right (he : cappedFinderSpec 1 W J.secondHalf S (secondHalf_ordered J hJ)
          (hR.2.trans hhi) (hD.restrict hR) x = .pair i j sign)
          (haR : IsEligibleReset (extendWord x) J.secondHalf S.starts a) : i.val ≤ a :=
        cappedFinderSpec_first W J.secondHalf S (secondHalf_ordered J hJ)
          (hR.2.trans hhi) (hD.restrict hR) x
          ((localClosedVolume_restrict hR x).trans hV) i j sign he a haR
      rw [cappedFinderSpec, dite_eq_right hk, dite_eq_right hn] at he
      dsimp only at he
      split_ifs at he with hl
      · exact left he
      · have hz := eligiblePredicate_false.mp (Bool.eq_false_of_not_eq_true hl)
        have notLeft : ¬IsEligibleReset (extendWord x) J.firstHalf S.starts a := by
          intro hh
          have hp : 0 < localResetCount x J.firstHalf S :=
            Finset.card_pos.mpr ⟨a, mem_eligibleResets.mpr hh⟩
          omega
        cases hm : canonicalRightmost (finderList J.firstHalf S.starts (hL.2.trans hhi)) x with
        | none =>
            rw [hm] at he
            rcases eligibleReset_midpoint_cases ha with haL | ⟨z, hc⟩ | haR
            · exact False.elim (notLeft haL)
            · have hm0 := finderList_rightmost_none J.firstHalf S.starts (hL.2.trans hhi) x hm
              have hp := (eligibleCrossing_rightmost hc).1
              rw [hm0] at hp
              exact False.elim (Finset.notMem_empty _ hp)
            · exact right he haR
        | some p =>
            rw [hm] at he
            dsimp only at he
            have hpiv := finderList_rightmost_spec J.firstHalf S.starts (hL.2.trans hhi) x p hm
            split_ifs at he with hpair
            · have hip := cappedAfterPivotSpec_pair_start J S hhi W p i j sign x he
              rcases eligibleReset_midpoint_cases ha with haL | ⟨z, hc⟩ | haR
              · exact False.elim (notLeft haL)
              · exact hip ▸ (hpiv.unique (eligibleCrossing_rightmost hc)).le
              · have hi := (mem_eligible.mp (mem_eligibleActive.mp hpiv.1).1).2.2
                have ha0 := (mem_eligible.mp haR.1).2.1
                change p.val < J.midpoint at hi
                change J.midpoint ≤ a at ha0
                have hipv := congrArg Fin.val hip
                omega
            · rcases eligibleReset_midpoint_cases ha with haL | ⟨z, hc⟩ | haR
              · exact False.elim (notLeft haL)
              · have heq := hpiv.unique (eligibleCrossing_rightmost hc)
                exact False.elim (cappedPivot_no_crossing J S hJ hhi W x p hV hpair z
                  (by simpa only [heq] using hc))
              · exact right he haR
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.1 hn).1
  · exact (finderHalf_bounds J hD.1 hn).2.1

end MonoidProduct.FixedHeight.CarrierBase
