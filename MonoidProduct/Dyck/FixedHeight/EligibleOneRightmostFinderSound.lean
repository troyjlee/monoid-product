import MonoidProduct.Dyck.FixedHeight.EligibleOneRightmostFinderCorrect
import MonoidProduct.Dyck.FixedHeight.EligibleBaseFinderDescending

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 1500

/-! # Sound canonical outputs of the physical rightmost eligible finder -/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2 MonoidProduct.Infix.CappedQueryStopped

/-- The canonical rightmost output is NONE or a genuine eligible signed reset
on every input, without a volume promise. -/
theorem rightmostFinderSpec_sound {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S) (x : M2Word n) :
    rightmostFinderSpec b W J S hJ hhi hD x = .zero ∨
      ((rightmostFinderSpec b W J S hJ hhi hD x).isPair = true ∧
        (rightmostFinderSpec b W J S hJ hhi hD x).LocalValid J S.starts 0 x) := by
  by_cases hk : carrierSize J S = 0
  · rw [rightmostFinderSpec, dif_pos hk]
    exact Or.inl rfl
  · by_cases hn : J.length ≤ b
    · rw [rightmostFinderSpec, dif_neg hk, dif_pos hn]
      exact cappedBaseSpec_sound J S hhi W x (cappedBaseList J S hhi).reverse
    · have hL := firstHalf_within J hJ
      have hR := secondHalf_within J hJ
      have left := rightmostFinderSpec_sound b W J.firstHalf S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.restrict hL) x
      have right := rightmostFinderSpec_sound b W J.secondHalf S (secondHalf_ordered J hJ)
        (hR.2.trans hhi) (hD.restrict hR) x
      have transfer (H : Window) (hH : H.Within J) (p : EligibleLabel n)
          (hs : p = .zero ∨ p.isPair = true ∧ p.LocalValid H S.starts 0 x) :
          p = .zero ∨ p.isPair = true ∧ p.LocalValid J S.starts 0 x := by
        rcases hs with hz | ⟨hp, hv⟩
        · exact Or.inl hz
        · exact Or.inr ⟨hp, localPair_valid_window hH x p hp hv⟩
      rw [rightmostFinderSpec, dif_neg hk, dif_neg hn]
      dsimp only
      split_ifs with hr
      · exact transfer J.secondHalf hR _ right
      · cases hm : canonicalRightmost (finderList J.firstHalf S.starts (hL.2.trans hhi)) x with
        | none => exact transfer J.firstHalf hL _ left
        | some i =>
            dsimp only
            split_ifs with hp
            · exact Or.inr ⟨hp, cappedAfterPivotSpec_pair_valid J S hhi W i x hp⟩
            · exact transfer J.firstHalf hL _ left
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.1 hn).1
  · exact (finderHalf_bounds J hD.1 hn).2.1

/-- Every positive input yields a genuine pair on the closed-volume promise,
including arbitrary public spacing parameter b. -/
theorem rightmostFinderSpec_positive {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S) (x : M2Word n)
    (hV : localClosedVolume x J S ≤ W) (hr : 0 < localResetCount x J S) :
    (rightmostFinderSpec b W J S hJ hhi hD x).isPair = true := by
  have hk : carrierSize J S ≠ 0 := by
    have hrs := (reset_active_public_bounds (extendWord x) J S.starts)
    have hsize := startsSize_le J S
    intro hz
    change 0 < eligibleResetCount (extendWord x) J S.starts at hr
    omega
  by_cases hn : J.length ≤ b
  · rw [rightmostFinderSpec, dif_neg hk, dif_pos hn]
    exact cappedBaseSpec_reverse_positive J S hhi W x hV hr
  · have hL := firstHalf_within J hJ
    have hR := secondHalf_within J hJ
    have childL (hc : 0 < localResetCount x J.firstHalf S) :
        (rightmostFinderSpec b W J.firstHalf S (firstHalf_ordered J) (hL.2.trans hhi)
          (hD.restrict hL) x).isPair = true :=
      rightmostFinderSpec_positive b W J.firstHalf S (firstHalf_ordered J) (hL.2.trans hhi)
        (hD.restrict hL) x ((localClosedVolume_restrict hL x).trans hV) hc
    have childR (hc : 0 < localResetCount x J.secondHalf S) :
        (rightmostFinderSpec b W J.secondHalf S (secondHalf_ordered J hJ) (hR.2.trans hhi)
          (hD.restrict hR) x).isPair = true :=
      rightmostFinderSpec_positive b W J.secondHalf S (secondHalf_ordered J hJ) (hR.2.trans hhi)
        (hD.restrict hR) x ((localClosedVolume_restrict hR x).trans hV) hc
    rw [rightmostFinderSpec, dif_neg hk, dif_neg hn]
    dsimp only
    split_ifs with hright
    · exact childR (eligiblePredicate_true.mp hright)
    · have hrzero := eligiblePredicate_false.mp (Bool.eq_false_of_not_eq_true hright)
      cases hm : canonicalRightmost (finderList J.firstHalf S.starts (hL.2.trans hhi)) x with
      | none =>
          apply childL
          by_contra hnleft
          have hlzero := Nat.eq_zero_of_not_pos hnleft
          have hh := eligibleFinder_empty_left_route hr hlzero
            (finderList_rightmost_none J.firstHalf S.starts (hL.2.trans hhi) x hm)
          change 0 < localResetCount x J.secondHalf S at hh
          omega
      | some i =>
          dsimp only
          split_ifs with hp
          · exact hp
          · apply childL
            by_contra hnleft
            have hlzero := Nat.eq_zero_of_not_pos hnleft
            have hh := eligibleFinder_right_route hr hlzero
              (finderList_rightmost_spec J.firstHalf S.starts (hL.2.trans hhi) x i hm)
              (cappedPivot_no_crossing J S hJ hhi W x i hV hp)
            change 0 < localResetCount x J.secondHalf S at hh
            omega
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.1 hn).1
  · exact (finderHalf_bounds J hD.1 hn).2.1

/-- Positive source words yield the exact signed local validity promised
by the rightmost finder. -/
theorem rightmostFinderSpec_valid {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S) (x : M2Word n)
    (hV : localClosedVolume x J S ≤ W) (hr : 0 < localResetCount x J S) :
    (rightmostFinderSpec b W J S hJ hhi hD x).isPair = true ∧
      (rightmostFinderSpec b W J S hJ hhi hD x).LocalValid J S.starts 0 x := by
  have hp := rightmostFinderSpec_positive b W J S hJ hhi hD x hV hr
  rcases rightmostFinderSpec_sound b W J S hJ hhi hD x with hz | hs
  · simp [hz, EligibleLabel.isPair] at hp
  · exact hs

/-- Canonical NONE is equivalent to zero eligible reset count on the
closed-volume promise. -/
theorem rightmostFinderSpec_zero_iff {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S) (x : M2Word n)
    (hV : localClosedVolume x J S ≤ W) :
    rightmostFinderSpec b W J S hJ hhi hD x = .zero ↔ localResetCount x J S = 0 := by
  constructor
  · intro hz
    by_contra hn
    have hp := rightmostFinderSpec_positive b W J S hJ hhi hD x hV (Nat.pos_of_ne_zero hn)
    simp [hz, EligibleLabel.isPair] at hp
  · intro hr
    rcases rightmostFinderSpec_sound b W J S hJ hhi hD x with hz | ⟨hp, hv⟩
    · exact hz
    · generalize he : rightmostFinderSpec b W J S hJ hhi hD x = p at hp hv
      cases p with
      | pair i j sign =>
          have hpos := M2.eligible_pair_positive hv
          have hc := M2.eligiblePredicate_true.mp hpos
          change 0 < localResetCount x J S at hc
          omega
      | split i j => simp [EligibleLabel.isPair] at hp
      | zero => simp [EligibleLabel.isPair] at hp
      | fail => simp [EligibleLabel.isPair] at hp

/-- Any canonical pair is a true complete reset with the original physical
start eligibility. -/
theorem rightmostFinderSpec_pair_valid {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S) (x : M2Word n)
    (i j : Fin n) (sign : Bool)
    (he : rightmostFinderSpec b W J S hJ hhi hD x = .pair i j sign) :
    (EligibleLabel.pair i j sign).LocalValid J S.starts 0 x := by
  rcases rightmostFinderSpec_sound b W J S hJ hhi hD x with hz | hs
  · rw [he] at hz
    cases hz
  · simpa only [he] using hs.2

end MonoidProduct.FixedHeight.CarrierBase
