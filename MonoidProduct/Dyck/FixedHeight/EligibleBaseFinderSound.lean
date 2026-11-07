import MonoidProduct.Dyck.FixedHeight.EligibleBaseFinderProcedure

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 1500

/-! # Exact semantics of the capped carrier finder

The specification searches physical windows, preserves every noneligible
blocker, and checks the unique midpoint crossing. Its semantic guarantee uses
only the one host closed-volume allowance.
-/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2

/-- The whole-window canonical minimum has no preceding active position in
that literal window. -/
theorem wholeWindowMinimumSpec_some {n : ℕ} (H : Window) (hhi : H.hi ≤ n)
    (x : M2Word n) (j : Fin n) (hj : wholeWindowMinimumSpec H hhi x = some j) :
    j.val ∈ H.positions ∧ x j ≠ none ∧
      ∀ i, H.lo ≤ i → i < j.val → (extendWord x) i = none := by
  obtain ⟨q, hq, heq⟩ := Option.map_eq_some_iff.mp hj
  have hspec := firstActive_some (x ∘ windowEmb H hhi) q hq
  subst j
  have hqbound := q.isLt
  refine ⟨mem_positions.mpr ⟨?_, ?_⟩, hspec.1, ?_⟩
  · simp only [windowEmb_val]; omega
  · simp only [windowEmb_val]; dsimp [Window.length] at hqbound; omega
  · intro i hlo hi
    let z : Fin H.length := ⟨i - H.lo, by
      simp only [windowEmb_val] at hi
      dsimp [Window.length] at hqbound ⊢
      omega⟩
    have hz : z < q := by
      simp only [windowEmb_val] at hi
      change i - H.lo < q.val
      omega
    have he : (windowEmb H hhi z).val = i := by
      simp only [windowEmb_val]; dsimp [z]; omega
    have hnone := hspec.2 z hz
    simpa only [Function.comp_apply, ← extendWord_fin x (windowEmb H hhi z), he] using hnone

/-- Every canonical pair is a true eligible consecutive-active pair, even
without a host-volume premise. A capped absence is never interpreted as END. -/
theorem cappedAfterPivotSpec_pair_valid {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (i : Fin n) (x : M2Word n)
    (hp : (cappedAfterPivotSpec J S hhi W i x).isPair = true) :
    (cappedAfterPivotSpec J S hhi W i x).LocalValid J S.starts 0 x := by
  unfold cappedAfterPivotSpec at hp ⊢
  split_ifs at hp ⊢ with hi
  · cases hm : wholeWindowMinimumSpec (cappedSuccessorWindow J W i.val)
        (cappedSuccessorWindow_hi J hhi W i.val) x with
    | none => simp [hm, EligibleLabel.isPair] at hp
    | some j =>
        simp only [hm] at hp ⊢
        have hj := wholeWindowMinimumSpec_some _ _ x j hm
        have hb := (cappedSuccessorWindow_bounds (W := W) (Finset.mem_inter.mp hi).2).2 j.val hj.1
        have hij : i < j := hb.1
        simp only [classifyEligible, hij, ite_true] at hp ⊢
        cases hx : x i <;> cases hy : x j <;> simp only [hx, hy] at hp ⊢
        · simp [EligibleLabel.isPair] at hp
        · simp [EligibleLabel.isPair] at hp
        · simp [EligibleLabel.isPair] at hp
        · split_ifs at hp ⊢ with hs
          · subst hs
            refine ⟨hi, hb.2.1, ⟨hij, ?_, ?_, ?_⟩, hx, hy⟩
            · simpa only [extendWord_fin, hx] using Option.some_ne_none _
            · simpa only [extendWord_fin, hy] using Option.some_ne_none _
            · intro z hiz hzj
              exact hj.2.2 z (by dsimp [cappedSuccessorWindow]; omega) hzj
          · simp [EligibleLabel.isPair] at hp
  · simp [EligibleLabel.isPair] at hp

/-- A genuine eligible reset fits the public successor window on the volume
event, and the canonical pivot check therefore returns its correctly signed pair. -/
theorem cappedAfterPivotSpec_of_reset {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (x : M2Word n) (i j : Fin n)
    (hi : i.val ∈ eligible J S.starts) (hj : j.val ∈ J.positions)
    (hpair : ConsecutiveActive (extendWord x) i.val j.val) (hs : x i = x j)
    (hV : localClosedVolume x J S ≤ W) :
    (cappedAfterPivotSpec J S hhi W i x).isPair = true := by
  have hm := wholeWindowMinimumSpec_of_consecutive J hhi W x i j hpair
    (consecutive_mem_cappedWindow hi hpair hj hV)
  have hi' : x i ≠ none := by simpa only [extendWord_fin] using hpair.2.1
  cases hx : x i with
  | none => exact False.elim (hi' hx)
  | some b =>
      have hy : x j = some b := hs.symm.trans hx
      have hij : i < j := hpair.1
      simp [cappedAfterPivotSpec, hi, hm, classifyEligible, hij, hx, hy, EligibleLabel.isPair]

/-- No canonical pair at the rightmost left pivot rules out a midpoint reset crossing. -/
theorem cappedPivot_no_crossing {n : ℕ} (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (W : ℕ) (x : M2Word n) (i : Fin n)
    (hV : localClosedVolume x J S ≤ W)
    (hp : (cappedAfterPivotSpec J S hhi W i x).isPair ≠ true) :
    ∀ j, ¬EligibleCrossing (extendWord x) J S.starts i.val j := by
  intro j hj
  have hi0 := mem_eligible.mp hj.1
  have hj0 := mem_positions.mp hj.2.1
  have hleft := firstHalf_within J hJ
  have hright := secondHalf_within J hJ
  let a : Fin n := ⟨j, hj0.2.trans_le hright.2 |>.trans_le hhi⟩
  apply hp
  apply cappedAfterPivotSpec_of_reset J S hhi W x i a
    (mem_eligible.mpr ⟨hi0.1, hleft.1.trans hi0.2.1, hi0.2.2.trans_le hleft.2⟩)
    (mem_positions.mpr ⟨hright.1.trans hj0.1, hj0.2.trans_le hright.2⟩) hj.2.2.1
  · simpa only [← extendWord_fin x i, ← extendWord_fin x a] using hj.2.2.2
  · exact hV

/-- Every host-eligible coordinate occurs in the public exhaustive base list. -/
theorem mem_cappedBaseList {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (i : Fin n) (hi : i.val ∈ eligible J S.starts) : i ∈ cappedBaseList J S hhi := by
  have hm : i.val ∈ listMask (finderList J S.starts hhi) := by rw [finderList_mask]; exact hi
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hm
  exact List.mem_map.mpr ⟨q, List.mem_finRange _, Fin.ext hq⟩

/-- The exhaustive canonical base scan returns either NONE or a genuine pair. -/
theorem cappedBaseSpec_sound {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (x : M2Word n) (xs : List (Fin n)) :
    cappedBaseSpec J S hhi W x xs = .zero ∨
      ((cappedBaseSpec J S hhi W x xs).isPair = true ∧
        (cappedBaseSpec J S hhi W x xs).LocalValid J S.starts 0 x) := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons i xs ih =>
      rw [cappedBaseSpec]
      split_ifs with hp
      · exact Or.inr ⟨hp, cappedAfterPivotSpec_pair_valid J S hhi W i x hp⟩
      · exact ih

/-- A successful canonical pivot occurring anywhere in the exhaustive list
forces the base scan to return some successful pair. -/
theorem cappedBaseSpec_pair_of_mem {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (x : M2Word n) (xs : List (Fin n))
    (i : Fin n) (hi : i ∈ xs) (hp : (cappedAfterPivotSpec J S hhi W i x).isPair = true) :
    (cappedBaseSpec J S hhi W x xs).isPair = true := by
  induction xs with
  | nil => simp at hi
  | cons a xs ih =>
      rw [cappedBaseSpec]
      split_ifs with ha
      · exact ha
      · rcases List.mem_cons.mp hi with he | hi
        · subst a; exact False.elim (ha hp)
        · exact ih hi

/-- A positive reset count produces a canonical pair in the small-node base scan. -/
theorem cappedBaseSpec_positive {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (x : M2Word n)
    (hV : localClosedVolume x J S ≤ W) (hr : 0 < localResetCount x J S) :
    (cappedBaseSpec J S hhi W x (cappedBaseList J S hhi)).isPair = true := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hr
  obtain ⟨hi, j, hj, hp, hs⟩ := mem_eligibleResets.mp hi
  let a : Fin n := ⟨i, (mem_eligible.mp hi).2.2.trans_le hhi⟩
  let c : Fin n := ⟨j, (mem_positions.mp hj).2.trans_le hhi⟩
  apply cappedBaseSpec_pair_of_mem J S hhi W x _ a (mem_cappedBaseList J S hhi a hi)
  apply cappedAfterPivotSpec_of_reset J S hhi W x a c hi hj hp _ hV
  simpa only [← extendWord_fin x a, ← extendWord_fin x c] using hs

/-- A true signed pair in a child remains valid in its parent window. -/
theorem localPair_valid_window {n : ℕ} {H J : Window} {S : PublicMask}
    (hH : H.Within J) (x : M2Word n) (p : EligibleLabel n)
    (hp : p.isPair = true) (hv : p.LocalValid H S.starts 0 x) :
    p.LocalValid J S.starts 0 x := by
  cases p with
  | pair i j sign =>
      obtain ⟨hi, hj, hrest⟩ := hv
      have hi' := mem_eligible.mp hi
      have hj' := mem_positions.mp hj
      exact ⟨mem_eligible.mpr ⟨hi'.1, hH.1.trans hi'.2.1, hi'.2.2.trans_le hH.2⟩,
        mem_positions.mpr ⟨hH.1.trans hj'.1, hj'.2.trans_le hH.2⟩, hrest⟩
  | split i j => simp [EligibleLabel.isPair] at hp
  | zero => simp [EligibleLabel.isPair] at hp
  | fail => simp [EligibleLabel.isPair] at hp

/-- On every input the canonical shrinking output is NONE or a genuine
eligible signed reset. This soundness does not require any volume promise. -/
theorem cappedFinderSpec_sound {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S) (x : M2Word n) :
    cappedFinderSpec b W J S hJ hhi hD x = .zero ∨
      ((cappedFinderSpec b W J S hJ hhi hD x).isPair = true ∧
        (cappedFinderSpec b W J S hJ hhi hD x).LocalValid J S.starts 0 x) := by
  by_cases hk : carrierSize J S = 0
  · rw [cappedFinderSpec, dif_pos hk]
    exact Or.inl rfl
  · by_cases hn : J.length ≤ b
    · rw [cappedFinderSpec, dif_neg hk, dif_pos hn]
      exact cappedBaseSpec_sound J S hhi W x (cappedBaseList J S hhi)
    · have hL := firstHalf_within J hJ
      have hR := secondHalf_within J hJ
      have left := cappedFinderSpec_sound b W J.firstHalf S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.restrict hL) x
      have right := cappedFinderSpec_sound b W J.secondHalf S (secondHalf_ordered J hJ)
        (hR.2.trans hhi) (hD.restrict hR) x
      have transfer (H : Window) (hH : H.Within J) (p : EligibleLabel n)
          (hs : p = .zero ∨ p.isPair = true ∧ p.LocalValid H S.starts 0 x) :
          p = .zero ∨ p.isPair = true ∧ p.LocalValid J S.starts 0 x := by
        rcases hs with hz | ⟨hp, hv⟩
        · exact Or.inl hz
        · exact Or.inr ⟨hp, localPair_valid_window hH x p hp hv⟩
      rw [cappedFinderSpec, dif_neg hk, dif_neg hn]
      dsimp only
      split_ifs with hl
      · exact transfer J.firstHalf hL _ left
      · cases hm : canonicalRightmost (finderList J.firstHalf S.starts (hL.2.trans hhi)) x with
        | none => exact transfer J.secondHalf hR _ right
        | some i =>
            dsimp only
            split_ifs with hp
            · exact Or.inr ⟨hp, cappedAfterPivotSpec_pair_valid J S hhi W i x hp⟩
            · exact transfer J.secondHalf hR _ right
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.1 hn).1
  · exact (finderHalf_bounds J hD.1 hn).2.1

/-- On the single closed-volume event, every positive input is routed to a
real pair by the physical crossing check and strict halving recursion. -/
theorem cappedFinderSpec_positive {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S) (x : M2Word n)
    (hV : localClosedVolume x J S ≤ W) (hr : 0 < localResetCount x J S) :
    (cappedFinderSpec b W J S hJ hhi hD x).isPair = true := by
  have hk : carrierSize J S ≠ 0 := by
    have hrs := (reset_active_public_bounds (extendWord x) J S.starts)
    have hsize := startsSize_le J S
    intro hz
    change 0 < eligibleResetCount (extendWord x) J S.starts at hr
    omega
  by_cases hn : J.length ≤ b
  · rw [cappedFinderSpec, dif_neg hk, dif_pos hn]
    exact cappedBaseSpec_positive J S hhi W x hV hr
  · have hL := firstHalf_within J hJ
    have hR := secondHalf_within J hJ
    have childL (hc : 0 < localResetCount x J.firstHalf S) :
        (cappedFinderSpec b W J.firstHalf S (firstHalf_ordered J) (hL.2.trans hhi)
          (hD.restrict hL) x).isPair = true :=
      cappedFinderSpec_positive b W J.firstHalf S (firstHalf_ordered J) (hL.2.trans hhi)
        (hD.restrict hL) x ((localClosedVolume_restrict hL x).trans hV) hc
    have childR (hc : 0 < localResetCount x J.secondHalf S) :
        (cappedFinderSpec b W J.secondHalf S (secondHalf_ordered J hJ) (hR.2.trans hhi)
          (hD.restrict hR) x).isPair = true :=
      cappedFinderSpec_positive b W J.secondHalf S (secondHalf_ordered J hJ) (hR.2.trans hhi)
        (hD.restrict hR) x ((localClosedVolume_restrict hR x).trans hV) hc
    rw [cappedFinderSpec, dif_neg hk, dif_neg hn]
    dsimp only
    split_ifs with hl
    · exact childL (eligiblePredicate_true.mp hl)
    · have hlzero := eligiblePredicate_false.mp (Bool.eq_false_of_not_eq_true hl)
      cases hm : canonicalRightmost (finderList J.firstHalf S.starts (hL.2.trans hhi)) x with
      | none =>
          apply childR
          exact eligibleFinder_empty_left_route hr hlzero
            (finderList_rightmost_none J.firstHalf S.starts (hL.2.trans hhi) x hm)
      | some i =>
          dsimp only
          split_ifs with hp
          · exact hp
          · apply childR
            exact eligibleFinder_right_route hr hlzero
              (finderList_rightmost_spec J.firstHalf S.starts (hL.2.trans hhi) x i hm)
              (cappedPivot_no_crossing J S hJ hhi W x i hV hp)
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.1 hn).1
  · exact (finderHalf_bounds J hD.1 hn).2.1

/-- Positive source words yield the exact signed local validity promised by the finder. -/
theorem cappedFinderSpec_valid {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S) (x : M2Word n)
    (hV : localClosedVolume x J S ≤ W) (hr : 0 < localResetCount x J S) :
    (cappedFinderSpec b W J S hJ hhi hD x).isPair = true ∧
      (cappedFinderSpec b W J S hJ hhi hD x).LocalValid J S.starts 0 x := by
  have hp := cappedFinderSpec_positive b W J S hJ hhi hD x hV hr
  rcases cappedFinderSpec_sound b W J S hJ hhi hD x with hz | hs
  · simp [hz, EligibleLabel.isPair] at hp
  · exact hs

/-- Canonical NONE is equivalent to zero eligible reset count on the volume event. -/
theorem cappedFinderSpec_zero_iff {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S) (x : M2Word n)
    (hV : localClosedVolume x J S ≤ W) :
    cappedFinderSpec b W J S hJ hhi hD x = .zero ↔ localResetCount x J S = 0 := by
  constructor
  · intro hz
    by_contra hn
    have hp := cappedFinderSpec_positive b W J S hJ hhi hD x hV (Nat.pos_of_ne_zero hn)
    simp [hz, EligibleLabel.isPair] at hp
  · intro hr
    rcases cappedFinderSpec_sound b W J S hJ hhi hD x with hz | ⟨hp, hv⟩
    · exact hz
    · generalize he : cappedFinderSpec b W J S hJ hhi hD x = p at hp hv
      cases p with
      | pair i j sign =>
          have hpos := M2.eligible_pair_positive hv
          have hc := M2.eligiblePredicate_true.mp hpos
          change 0 < localResetCount x J S at hc
          omega
      | split i j => simp [EligibleLabel.isPair] at hp
      | zero => simp [EligibleLabel.isPair] at hp
      | fail => simp [EligibleLabel.isPair] at hp

end MonoidProduct.FixedHeight.CarrierBase
