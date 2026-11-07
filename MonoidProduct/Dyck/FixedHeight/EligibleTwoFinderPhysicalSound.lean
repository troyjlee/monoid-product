import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderCandidatesSound

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2000

/-! # Exact completeness and signed-hull semantics of physical E₂ finding -/
namespace MonoidProduct.FixedHeight.EligibleTwoFinder
open MonoidProduct.M2 CarrierBase

/-- The base scan returns an actual checked pivot from its public list. -/
theorem baseSpec_some {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W : ℕ) (x : M2Word n) (xs : List (Fin n)) (z : SourceHull n)
    (hz : baseSpec J S hhi W x xs = some z) :
    ∃ i ∈ xs, pivotSpec J S hhi W i x = some z := by
  induction xs with
  | nil => cases hz
  | cons i xs ih =>
      rw [baseSpec] at hz
      cases hp : pivotSpec J S hhi W i x with
      | none =>
          obtain ⟨a,ha,haz⟩ := ih (by simpa only [hp,Option.or] using hz)
          exact ⟨a,List.mem_cons_of_mem _ ha,haz⟩
      | some a =>
          have haz : a = z := by simpa only [hp,Option.or,Option.some.injEq] using hz
          exact ⟨i,List.mem_cons_self,by simpa only [haz] using hp⟩

/-- A successful pivot anywhere in the finite base list forces a base result. -/
theorem baseSpec_some_of_mem {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W : ℕ) (x : M2Word n) (xs : List (Fin n)) (i : Fin n) (hi : i ∈ xs)
    (z : SourceHull n) (hz : pivotSpec J S hhi W i x = some z) :
    ∃ a, baseSpec J S hhi W x xs = some a := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
      rw [baseSpec]
      cases hj : pivotSpec J S hhi W j x with
      | some a => exact ⟨a,rfl⟩
      | none =>
          rcases List.mem_cons.mp hi with rfl | hi
          · rw [hj] at hz; cases hz
          · simpa only [Option.or] using ih hi

/-- Every eligible target in a small physical node occurs in the public base scan. -/
theorem baseSpec_complete {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W : ℕ) (x : M2Word n) (hV : liftVolume 2 J S x ≤ W) (h : SignedEvent)
    (hh : IsEvent (extendWord x) 2 h) (hhJ : h.Within J) (hhE : h.start ∈ S.starts) :
    ∃ a, baseSpec J S hhi W x (cappedBaseList J S hhi) = some a := by
  let i : Fin n := ⟨h.start,(event_start_le_finish hh).trans_lt hhJ.2 |>.trans_le hhi⟩
  have hi : i.val ∈ eligible J S.starts :=
    mem_eligible.mpr ⟨hhE,hhJ.1,(event_start_le_finish hh).trans_lt hhJ.2⟩
  obtain ⟨z,hz,_⟩ := pivotSpec_complete J S hhi W i x hV h hh hhJ hhE rfl
  exact baseSpec_some_of_mem J S hhi W x _ i (mem_cappedBaseList J S hhi i hi) z hz

/-- Positive event count means there is a complete signed eligible hull in the host. -/
theorem eventPredicate_two_exists {n : ℕ} (J : Window) (S : PublicMask) (x : M2Word n)
    (hp : eventPredicate 2 J S x = true) :
    ∃ h, IsEvent (extendWord x) 2 h ∧ h.Within J ∧ h.start ∈ S.starts := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (eventPredicate_true.mp hp)
  obtain ⟨hi,h,hh,he,hhJ⟩ := mem_eligibleEventStarts.mp hi
  exact ⟨h,hh,hhJ,he ▸ hi⟩

/-- A complete eligible signed target forces a positive event predicate. -/
theorem eventPredicate_two_of_event {n : ℕ} (J : Window) (S : PublicMask) (x : M2Word n)
    (h : SignedEvent) (hh : IsEvent (extendWord x) 2 h)
    (hhJ : h.Within J) (hhE : h.start ∈ S.starts) : eventPredicate 2 J S x = true :=
  eventPredicate_true.mpr (Finset.card_pos.mpr ⟨h.start,
    mem_eligibleEventStarts.mpr ⟨hhE,h,hh,rfl,hhJ⟩⟩)

/-- Every canonical present result is an actual signed eligible level-two hull.
Only the single host-volume promise is used throughout the physical recursion. -/
theorem physicalFinderSpec_some_valid {n : ℕ} (b W : ℕ)
    (J : Window) (S : PublicMask) (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n)
    (hD : CarrierDensity b J S) (x : M2Word n) (hV : liftVolume 2 J S x ≤ W)
    (z : SourceHull n) (hz : physicalFinderSpec b W J S hJ hhi hD x = some z) :
    IsEvent (extendWord x) 2 z.event ∧ z.event.Within J ∧ z.event.start ∈ S.starts := by
  by_cases hk : carrierSize J S = 0
  · rw [physicalFinderSpec,dite_eq_left hk] at hz
    cases hz
  · by_cases hn : J.length ≤ b
    · rw [physicalFinderSpec,dite_eq_right hk,dite_eq_left hn] at hz
      obtain ⟨i,_,hi⟩ := baseSpec_some J S hhi W x _ z hz
      have hv := pivotSpec_some_valid J S hhi W i x hV z hi
      exact ⟨hv.1,hv.2.1,hv.2.2.1⟩
    · have hL := firstHalf_within J hJ
      have hR := secondHalf_within J hJ
      have left (hz : physicalFinderSpec b W J.firstHalf S (firstHalf_ordered J)
          (hL.2.trans hhi) (hD.restrict hL) x = some z) :=
        physicalFinderSpec_some_valid b W J.firstHalf S (firstHalf_ordered J)
          (hL.2.trans hhi) (hD.restrict hL) x ((liftVolume_two_restrict hL x).trans hV) z hz
      have right (hz : physicalFinderSpec b W J.secondHalf S (secondHalf_ordered J hJ)
          (hR.2.trans hhi) (hD.restrict hR) x = some z) :=
        physicalFinderSpec_some_valid b W J.secondHalf S (secondHalf_ordered J hJ)
          (hR.2.trans hhi) (hD.restrict hR) x ((liftVolume_two_restrict hR x).trans hV) z hz
      have transfer {H : Window} (hH : H.Within J)
          (hv : IsEvent (extendWord x) 2 z.event ∧ z.event.Within H ∧ z.event.start ∈ S.starts) :
          IsEvent (extendWord x) 2 z.event ∧ z.event.Within J ∧ z.event.start ∈ S.starts :=
        ⟨hv.1,⟨hH.1.trans hv.2.1.1,hv.2.1.2.trans_le hH.2⟩,hv.2.2⟩
      rw [physicalFinderSpec,dite_eq_right hk,dite_eq_right hn] at hz
      dsimp only at hz
      split_ifs at hz with hd
      · exact transfer hL (left hz)
      · cases hc : crossingSpec J S hJ hhi hD W x with
        | none => exact transfer hR (right (by simpa only [hc,Option.or] using hz))
        | some a =>
            have he : a = z := by simpa only [hc,Option.or,Option.some.injEq] using hz
            subst a
            exact crossingSpec_some_valid J S hJ hhi hD W x hV z hc
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.lower.1 hn).1
  · exact (finderHalf_bounds J hD.lower.1 hn).2.1

/-- Every positive input is routed to an actual target by physical halving and
both crossing checks. No target ordinal or compressed input is queried. -/
theorem physicalFinderSpec_positive {n : ℕ} (b W : ℕ)
    (J : Window) (S : PublicMask) (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n)
    (hD : CarrierDensity b J S) (x : M2Word n) (hV : liftVolume 2 J S x ≤ W)
    (hp : eventPredicate 2 J S x = true) :
    ∃ z, physicalFinderSpec b W J S hJ hhi hD x = some z := by
  have hk : carrierSize J S ≠ 0 := by
    have he := eventPredicate_true.mp hp
    have hc := eventCount_le_carrierSize (extendWord x) J S 2
    change 0 < eventCount (extendWord x) J S.starts 2 at he
    omega
  obtain ⟨h,hh,hhJ,hhE⟩ := eventPredicate_two_exists J S x hp
  by_cases hn : J.length ≤ b
  · rw [physicalFinderSpec,dite_eq_right hk,dite_eq_left hn]
    exact baseSpec_complete J S hhi W x hV h hh hhJ hhE
  · have hL := firstHalf_within J hJ
    have hR := secondHalf_within J hJ
    have left (hp : eventPredicate 2 J.firstHalf S x = true) :=
      physicalFinderSpec_positive b W J.firstHalf S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.restrict hL) x ((liftVolume_two_restrict hL x).trans hV) hp
    have right (hp : eventPredicate 2 J.secondHalf S x = true) :=
      physicalFinderSpec_positive b W J.secondHalf S (secondHalf_ordered J hJ)
        (hR.2.trans hhi) (hD.restrict hR) x ((liftVolume_two_restrict hR x).trans hV) hp
    rw [physicalFinderSpec,dite_eq_right hk,dite_eq_right hn]
    dsimp only
    split_ifs with hd
    · exact left hd
    · cases hc : crossingSpec J S hJ hhi hD W x with
      | some z => exact ⟨z,rfl⟩
      | none =>
          simp only [Option.or]
          have hs : J.midpoint ≤ h.start := by
            by_contra hs
            by_cases hf : h.finish < J.midpoint
            · exact hd (eventPredicate_two_of_event J.firstHalf S x h hh ⟨hhJ.1,hf⟩ hhE)
            · obtain ⟨z,hz,_⟩ := crossingSpec_covers J S hJ hhi hD W x hV h hh hhJ hhE
                (by omega) (by omega)
              rw [hc] at hz
              cases hz
          exact right (eventPredicate_two_of_event J.secondHalf S x h hh ⟨hs,hhJ.2⟩ hhE)
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.lower.1 hn).1
  · exact (finderHalf_bounds J hD.lower.1 hn).2.1

/-- Canonical absence is equivalent to actual absence of eligible target hulls. -/
theorem physicalFinderSpec_none_iff {n : ℕ} (b W : ℕ)
    (J : Window) (S : PublicMask) (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n)
    (hD : CarrierDensity b J S) (x : M2Word n) (hV : liftVolume 2 J S x ≤ W) :
    physicalFinderSpec b W J S hJ hhi hD x = none ↔ eventPredicate 2 J S x = false := by
  constructor
  · intro hz
    by_contra hp
    obtain ⟨z,hz'⟩ := physicalFinderSpec_positive b W J S hJ hhi hD x hV
      (Bool.eq_true_of_not_eq_false hp)
    rw [hz] at hz'
    cases hz'
  · intro hp
    cases hz : physicalFinderSpec b W J S hJ hhi hD x with
    | none => rfl
    | some z =>
        have hv := physicalFinderSpec_some_valid b W J S hJ hhi hD x hV z hz
        have ht := eventPredicate_two_of_event J S x z.event hv.1 hv.2.1 hv.2.2
        rw [hp] at ht
        cases ht

end MonoidProduct.FixedHeight.EligibleTwoFinder
