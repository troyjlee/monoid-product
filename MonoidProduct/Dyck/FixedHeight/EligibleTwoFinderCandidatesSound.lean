import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderPhysicalCorrect
import MonoidProduct.Dyck.FixedHeight.EligibleOneRightmostFinderLast

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact physical semantics of the two crossing candidates -/
namespace MonoidProduct.FixedHeight.EligibleTwoFinder
open MonoidProduct.M2 CarrierBase

/-- A signed complete first-event hull is an eligible reset exactly at its original start. -/
theorem reset_of_event_one {x : ℕ → LazyLetter} {J : Window} {E : Finset ℕ}
    {e : SignedEvent} (he : IsEvent x 1 e) (hJ : e.Within J) (hE : e.start ∈ E) :
    IsEligibleReset x J E e.start := by
  obtain ⟨hp,hs,hf⟩ := isEvent_one_iff.mp he
  exact ⟨mem_eligible.mpr ⟨hE,hJ.1,(event_start_le_finish he).trans_lt hJ.2⟩,
    e.finish,mem_positions.mpr ⟨hJ.1.trans (event_start_le_finish he),hJ.2⟩,
    hp,hs.trans hf.symm⟩

/-- A true local signed pair names the same complete first-event hull. -/
theorem event_one_of_localPair {n : ℕ} {J : Window} {S : PublicMask} {x : M2Word n}
    {i j : Fin n} {sign : Bool} (hv : (EligibleLabel.pair i j sign).LocalValid J S.starts 0 x) :
    IsEvent (extendWord x) 1 (SourceHull.event (i,j,sign)) ∧
      (SourceHull.event (i,j,sign)).Within J ∧ i.val ∈ S.starts := by
  refine ⟨isEvent_one_iff.mpr ⟨hv.2.2.1,?_,?_⟩,
    ⟨(mem_eligible.mp hv.1).2.1,(mem_positions.mp hv.2.1).2⟩,(mem_eligible.mp hv.1).1⟩
  · simpa only [SourceHull.event,extendWord_fin] using hv.2.2.2.1
  · simpa only [SourceHull.event,extendWord_fin] using hv.2.2.2.2

/-- The concrete canonical rightmost complete source reaches the unique maximal event start. -/
theorem rightmostSpec_attains {n b : ℕ} (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : CarrierBase.EligibleDensity b J S)
    (W : ℕ) (x : M2Word n) (hV : localClosedVolume x J S ≤ W) (e : SignedEvent)
    (he : RightmostEvent (extendWord x) 1 J S.starts e) :
    ∃ i, labelStart (rightmostFinderSpec b W J S hJ hhi hD x) = some i ∧ i.val = e.start := by
  have hre := reset_of_event_one he.1 he.2.1 he.2.2.1
  have hpos : 0 < CarrierBase.localResetCount x J S :=
    Finset.card_pos.mpr ⟨e.start,mem_eligibleResets.mpr hre⟩
  have hp := rightmostFinderSpec_positive b W J S hJ hhi hD x hV hpos
  cases hr : rightmostFinderSpec b W J S hJ hhi hD x with
  | zero => simp [hr,EligibleLabel.isPair] at hp
  | fail => simp [hr,EligibleLabel.isPair] at hp
  | split i j => simp [hr,EligibleLabel.isPair] at hp
  | pair i j sign =>
      have hv := event_one_of_localPair
        (rightmostFinderSpec_pair_valid b W J S hJ hhi hD x i j sign hr)
      have hle := he.2.2.2 _ hv.1 hv.2.1 hv.2.2
      have hge := rightmostFinderSpec_last b W J S hJ hhi hD x hV i j sign hr e.start hre
      exact ⟨i,rfl,le_antisymm hle hge⟩

/-- The physical optional maximum reaches every specified rightmost active eligible start. -/
theorem activeSpec_attains {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (x : M2Word n) (a : ℕ) (ha : RightmostEligible (extendWord x) J S.starts a) :
    ∃ i, canonicalRightmost (finderList J S.starts hhi) x = some i ∧ i.val = a := by
  cases hr : canonicalRightmost (finderList J S.starts hhi) x with
  | none =>
      have hz := finderList_rightmost_none J S.starts hhi x hr
      have hm := ha.1
      rw [hz] at hm
      exact False.elim (Finset.notMem_empty _ hm)
  | some i => exact ⟨i,rfl,(finderList_rightmost_spec J S.starts hhi x i hr).unique ha⟩

/-- A chosen minimum is one of the two measured physical hulls. -/
theorem leastHull_some {n : ℕ} {a b : Option (SourceHull n)} {z : SourceHull n}
    (h : leastHull a b = some z) : a = some z ∨ b = some z := by
  cases a with
  | none => exact Or.inr h
  | some a =>
      cases b with
      | none => exact Or.inl h
      | some b =>
          dsimp [leastHull] at h
          split_ifs at h
          · exact Or.inl h
          · exact Or.inr h

/-- A present left candidate forces a result no later than its physical start. -/
theorem leastHull_le_left {n : ℕ} (a : SourceHull n) (b : Option (SourceHull n)) :
    ∃ z, leastHull (some a) b = some z ∧ z.1.val ≤ a.1.val := by
  cases b with
  | none => exact ⟨a,rfl,le_rfl⟩
  | some b =>
      by_cases h : a.1.val ≤ b.1.val
      · exact ⟨a,by simp [leastHull,h],le_rfl⟩
      · exact ⟨b,by simp [leastHull,h],by omega⟩

/-- A present right candidate forces a result no later than its physical start. -/
theorem leastHull_le_right {n : ℕ} (a : Option (SourceHull n)) (b : SourceHull n) :
    ∃ z, leastHull a (some b) = some z ∧ z.1.val ≤ b.1.val := by
  cases a with
  | none => exact ⟨b,rfl,le_rfl⟩
  | some a =>
      by_cases h : a.1.val ≤ b.1.val
      · exact ⟨a,by simp [leastHull,h],h⟩
      · exact ⟨b,by simp [leastHull,h],le_rfl⟩

/-- A canonical optional pivot is a real target at precisely its queried original address. -/
theorem finishAddressSpec_some_valid {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (x : M2Word n) (hV : liftVolume 2 J S x ≤ W)
    (a : Option (Fin n)) (z : SourceHull n) (hz : finishAddressSpec J S hhi W x a = some z) :
    IsEvent (extendWord x) 2 z.event ∧ z.event.Within J ∧ z.event.start ∈ S.starts ∧
      ∃ i, a = some i ∧ z.event.start = i.val := by
  cases a with
  | none => cases hz
  | some i =>
      have hv := pivotSpec_some_valid J S hhi W i x hV z hz
      exact ⟨hv.1,hv.2.1,hv.2.2.1,i,rfl,hv.2.2.2⟩

/-- Every canonical crossing output is a genuine eligible target in the original host. -/
theorem crossingSpec_some_valid {n b : ℕ} (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : CarrierDensity b J S)
    (W : ℕ) (x : M2Word n) (hV : liftVolume 2 J S x ≤ W) (z : SourceHull n)
    (hz : crossingSpec J S hJ hhi hD W x = some z) :
    IsEvent (extendWord x) 2 z.event ∧ z.event.Within J ∧ z.event.start ∈ S.starts := by
  rcases leastHull_some hz with h | h
  · exact (finishAddressSpec_some_valid J S hhi W x hV _ z h).imp_right
      (fun h => ⟨h.1,h.2.1⟩)
  · exact (finishAddressSpec_some_valid J S hhi W x hV _ z h).imp_right
      (fun h => ⟨h.1,h.2.1⟩)

/-- Every canonical candidate output begins in the literal left half. -/
theorem crossingSpec_start_left {n b : ℕ} (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : CarrierDensity b J S)
    (W : ℕ) (x : M2Word n) (hV : liftVolume 2 J S x ≤ W) (z : SourceHull n)
    (hz : crossingSpec J S hJ hhi hD W x = some z) : z.event.start < J.midpoint := by
  have hL := firstHalf_within J hJ
  rcases leastHull_some hz with h | h
  · obtain ⟨_,_,_,i,hi,hzi⟩ := finishAddressSpec_some_valid J S hhi W x hV _ z h
    cases hr : rightmostFinderSpec b W J.firstHalf S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.lower.restrict hL) x with
    | zero => simp [hr,labelStart] at hi
    | fail => simp [hr,labelStart] at hi
    | split a b => simp [hr,labelStart] at hi
    | pair a c sign =>
        have hv := rightmostFinderSpec_pair_valid b W J.firstHalf S (firstHalf_ordered J)
          (hL.2.trans hhi) (hD.lower.restrict hL) x a c sign hr
        have hai : a = i := by simpa only [hr,labelStart,Option.some.injEq] using hi
        have hb := (mem_eligible.mp hv.1).2.2
        change a.val < J.midpoint at hb
        simpa only [hzi,← hai] using hb
  · obtain ⟨_,_,_,i,hi,hzi⟩ := finishAddressSpec_some_valid J S hhi W x hV _ z h
    have hv := finderList_rightmost_spec J.firstHalf S.starts (hL.2.trans hhi) x i hi
    have hb := (mem_eligible.mp (mem_eligibleActive.mp hv.1).1).2.2
    exact hzi ▸ hb

/-- Every true crossing target forces a canonical candidate result at least as early.
This is an exact two-candidate completeness theorem, not an event-rank assumption. -/
theorem crossingSpec_covers {n b : ℕ} (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : CarrierDensity b J S)
    (W : ℕ) (x : M2Word n) (hV : liftVolume 2 J S x ≤ W) (h : SignedEvent)
    (hh : IsEvent (extendWord x) 2 h) (hhJ : h.Within J) (hhE : h.start ∈ S.starts)
    (hstart : h.start < J.midpoint) (hfinish : J.midpoint ≤ h.finish) :
    ∃ z, crossingSpec J S hJ hhi hD W x = some z ∧ z.event.start ≤ h.start := by
  have hL := firstHalf_within J hJ
  have hvL := (localClosedVolume_restrict hL x).trans
    ((closedVolume_le_liftVolume_two J S x).trans hV)
  rcases crossing_two_candidates hh hhJ hhE hstart hfinish with ⟨e,he,hes⟩ | ha
  · obtain ⟨i,hi,hie⟩ := rightmostSpec_attains J.firstHalf S (firstHalf_ordered J)
      (hL.2.trans hhi) (hD.lower.restrict hL) W x hvL e he
    obtain ⟨a,ha,heq⟩ := pivotSpec_complete J S hhi W i x hV h hh hhJ hhE
      (hes.symm.trans hie.symm)
    unfold crossingSpec
    rw [hi]
    change ∃z, leastHull (pivotSpec J S hhi W i x) _ = some z ∧ z.event.start ≤ h.start
    rw [ha]
    obtain ⟨z,hz,hza⟩ := leastHull_le_left a
      (finishAddressSpec J S hhi W x
        (canonicalRightmost (finderList J.firstHalf S.starts (hL.2.trans hhi)) x))
    exact ⟨z,hz,by simpa only [← heq,SourceHull.event] using hza⟩
  · obtain ⟨i,hi,hie⟩ := activeSpec_attains J.firstHalf S (hL.2.trans hhi) x h.start ha
    obtain ⟨a,ha,heq⟩ := pivotSpec_complete J S hhi W i x hV h hh hhJ hhE hie.symm
    unfold crossingSpec
    rw [hi]
    change ∃z, leastHull _ (pivotSpec J S hhi W i x) = some z ∧ z.event.start ≤ h.start
    rw [ha]
    obtain ⟨z,hz,hza⟩ := leastHull_le_right
      (finishAddressSpec J S hhi W x (labelStart (rightmostFinderSpec b W J.firstHalf S
        (firstHalf_ordered J) (hL.2.trans hhi) (hD.lower.restrict hL) x))) a
    exact ⟨z,hz,by simpa only [← heq,SourceHull.event] using hza⟩

end MonoidProduct.FixedHeight.EligibleTwoFinder
