import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderPhysicalSound

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2000

/-! # Canonical first physical target selected by the shrinking E₂ finder -/
namespace MonoidProduct.FixedHeight.EligibleTwoFinder
open MonoidProduct.M2 CarrierBase

/-- Public base addresses are ordered by their original physical starts. -/
theorem cappedBaseList_pairwise {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) :
    (cappedBaseList J S hhi).Pairwise (fun a b => a.val ≤ b.val) := by
  rw [cappedBaseList,List.pairwise_map]
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [List.length_finRange] at hi hj
  simp only [List.getElem_finRange]
  exact (finderList_strictMono J S.starts hhi hij).le

/-- The first successful base pivot precedes every successful pivot in its public list. -/
theorem baseSpec_first_pivot {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W : ℕ) (x : M2Word n) (hV : liftVolume 2 J S x ≤ W) (xs : List (Fin n))
    (horder : xs.Pairwise (fun a b => a.val ≤ b.val)) (z : SourceHull n)
    (hz : baseSpec J S hhi W x xs = some z) (a : Fin n) (ha : a ∈ xs)
    (hp : ∃ u, pivotSpec J S hhi W a x = some u) : z.event.start ≤ a.val := by
  induction xs with
  | nil => simp at ha
  | cons i xs ih =>
      obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp horder
      rw [baseSpec] at hz
      cases hi : pivotSpec J S hhi W i x with
      | none =>
          have hzt : baseSpec J S hhi W x xs = some z := by
            simpa only [hi,Option.or] using hz
          rcases List.mem_cons.mp ha with rfl | ha
          · obtain ⟨u,hu⟩ := hp
            rw [hi] at hu
            cases hu
          · exact ih htail hzt ha
      | some u =>
          have huz : u = z := by simpa only [hi,Option.or,Option.some.injEq] using hz
          subst u
          have hzi := (pivotSpec_some_valid J S hhi W i x hV z hi).2.2.2
          rw [hzi]
          rcases List.mem_cons.mp ha with rfl | ha
          · exact le_rfl
          · exact hhead a ha

/-- The canonical base result is the first complete eligible target in its physical node. -/
theorem baseSpec_first {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W : ℕ) (x : M2Word n) (hV : liftVolume 2 J S x ≤ W) (z : SourceHull n)
    (hz : baseSpec J S hhi W x (cappedBaseList J S hhi) = some z)
    (h : SignedEvent) (hh : IsEvent (extendWord x) 2 h)
    (hhJ : h.Within J) (hhE : h.start ∈ S.starts) : z.event.start ≤ h.start := by
  let a : Fin n := ⟨h.start,(event_start_le_finish hh).trans_lt hhJ.2 |>.trans_le hhi⟩
  have ha : a.val ∈ eligible J S.starts :=
    mem_eligible.mpr ⟨hhE,hhJ.1,(event_start_le_finish hh).trans_lt hhJ.2⟩
  obtain ⟨u,hu,_⟩ := pivotSpec_complete J S hhi W a x hV h hh hhJ hhE rfl
  exact baseSpec_first_pivot J S hhi W x hV _ (cappedBaseList_pairwise J S hhi) z hz a
    (mem_cappedBaseList J S hhi a ha) ⟨u,hu⟩

/-- The canonical physical shrinking procedure returns the first complete eligible
level-two event in original start order, with arbitrary ineligible blockers intact. -/
theorem physicalFinderSpec_first {n : ℕ} (b W : ℕ)
    (J : Window) (S : PublicMask) (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n)
    (hD : CarrierDensity b J S) (x : M2Word n) (hV : liftVolume 2 J S x ≤ W)
    (z : SourceHull n) (hz : physicalFinderSpec b W J S hJ hhi hD x = some z)
    (h : SignedEvent) (hh : IsEvent (extendWord x) 2 h)
    (hhJ : h.Within J) (hhE : h.start ∈ S.starts) : z.event.start ≤ h.start := by
  by_cases hk : carrierSize J S = 0
  · rw [physicalFinderSpec,dite_eq_left hk] at hz
    cases hz
  · by_cases hn : J.length ≤ b
    · rw [physicalFinderSpec,dite_eq_right hk,dite_eq_left hn] at hz
      exact baseSpec_first J S hhi W x hV z hz h hh hhJ hhE
    · have hL := firstHalf_within J hJ
      have hR := secondHalf_within J hJ
      have left (hz : physicalFinderSpec b W J.firstHalf S (firstHalf_ordered J)
          (hL.2.trans hhi) (hD.restrict hL) x = some z) : z.event.start ≤ h.start := by
        by_cases hf : h.finish < J.midpoint
        · exact physicalFinderSpec_first b W J.firstHalf S (firstHalf_ordered J)
            (hL.2.trans hhi) (hD.restrict hL) x ((liftVolume_two_restrict hL x).trans hV)
            z hz h hh ⟨hhJ.1,hf⟩ hhE
        · have hv := physicalFinderSpec_some_valid b W J.firstHalf S (firstHalf_ordered J)
            (hL.2.trans hhi) (hD.restrict hL) x ((liftVolume_two_restrict hL x).trans hV) z hz
          by_contra hs
          have hf' := event_finish_strictMono hh hv.1 (by omega)
          have hzfin : z.event.finish < J.midpoint := hv.2.1.2
          omega
      have right (hz : physicalFinderSpec b W J.secondHalf S (secondHalf_ordered J hJ)
          (hR.2.trans hhi) (hD.restrict hR) x = some z)
          (hs : J.midpoint ≤ h.start) : z.event.start ≤ h.start :=
        physicalFinderSpec_first b W J.secondHalf S (secondHalf_ordered J hJ)
          (hR.2.trans hhi) (hD.restrict hR) x ((liftVolume_two_restrict hR x).trans hV)
          z hz h hh ⟨hs,hhJ.2⟩ hhE
      rw [physicalFinderSpec,dite_eq_right hk,dite_eq_right hn] at hz
      dsimp only at hz
      split_ifs at hz with hd
      · exact left hz
      · have notLeft : ¬h.Within J.firstHalf := by
          intro hhL
          exact hd (eventPredicate_two_of_event J.firstHalf S x h hh hhL hhE)
        cases hc : crossingSpec J S hJ hhi hD W x with
        | none =>
            have hs : J.midpoint ≤ h.start := by
              by_contra hs
              have hf : J.midpoint ≤ h.finish := by
                by_contra hf
                exact notLeft ⟨hhJ.1,by change h.finish < J.midpoint; omega⟩
              obtain ⟨u,hu,_⟩ := crossingSpec_covers J S hJ hhi hD W x hV h hh hhJ hhE
                (by omega) hf
              rw [hc] at hu
              cases hu
            exact right (by simpa only [hc,Option.or] using hz) hs
        | some u =>
            have huz : u = z := by simpa only [hc,Option.or,Option.some.injEq] using hz
            subst u
            by_cases hs : J.midpoint ≤ h.start
            · exact (crossingSpec_start_left J S hJ hhi hD W x hV z hc).le.trans hs
            · have hf : J.midpoint ≤ h.finish := by
                by_contra hf
                exact notLeft ⟨hhJ.1,by change h.finish < J.midpoint; omega⟩
              obtain ⟨u,hu,hus⟩ := crossingSpec_covers J S hJ hhi hD W x hV h hh hhJ hhE
                (by omega) hf
              rw [hc] at hu
              have he := Option.some.inj hu
              simpa only [← he] using hus
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.lower.1 hn).1
  · exact (finderHalf_bounds J hD.lower.1 hn).2.1

end MonoidProduct.FixedHeight.EligibleTwoFinder
