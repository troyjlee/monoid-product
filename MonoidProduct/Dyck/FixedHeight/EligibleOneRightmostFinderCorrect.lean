import MonoidProduct.Dyck.FixedHeight.EligibleOneRightmostFinder

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2000
set_option maxHeartbeats 1200000

/-! # Summable canonical error of the physical rightmost first-event finder -/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2 MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation MonoidProduct.ColoredInversion

/-- On the single host closed-volume event, the actual finite preparation returns
its canonical deterministic label with summable depth-dependent error. -/
theorem rightmostFinder_correct {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S)
    (C : ℝ) (hC : FinderUpperDensity C b J S) (t : ℕ) (x : M2Word n)
    (hV : localClosedVolume x J S ≤ W) :
    1 - cappedFinderError C t ≤
      (rightmostFinder b W J S hJ hhi hD t).prob x (rightmostFinderSpec b W J S hJ hhi hD x) := by
  by_cases hk : carrierSize J S = 0
  · rw [rightmostFinder, dite_eq_left hk, rightmostFinderSpec, dite_eq_left hk, pure_prob]
    simp only [ite_true]
    have he := cappedFinderError_nonneg hC.1 t
    linarith
  · by_cases hn : J.length ≤ b
    · rw [rightmostFinder, dite_eq_right hk, dite_eq_left hn, rightmostFinderSpec, dite_eq_right hk, dite_eq_left hn]
      have hc := cappedBase_correct J S hhi W t (cappedBaseList J S hhi).reverse x
      have hk' := hC.small (by have := hD.1; omega) (show J.Within J from ⟨le_rfl, le_rfl⟩) hn
      have hlen : (((cappedBaseList J S hhi).reverse).length : ℝ) ≤ 2 * C := by
        rw [List.length_reverse]
        exact (show ((cappedBaseList J S hhi).length : ℝ) ≤ carrierSize J S by
          exact_mod_cast cappedBaseList_length J S hhi hJ).trans hk'
      have he := (cappedFinderError_search hC.1 t).1
      have he' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 6561)
        (by norm_num : (1 / 6561 : ℝ) ≤ 1 / 4) (t + 1)
      have hp : 0 ≤ (1 / 6561 : ℝ) ^ (t + 1) := by positivity
      have hq : 0 ≤ (1 / 4 : ℝ) ^ (t + 1) := by positivity
      have hC0 := hC.1
      rw [cappedFinderError_step]
      unfold cappedFinderError
      nlinarith
    · let L := J.firstHalf
      let R := J.secondHalf
      have hL := firstHalf_within J hJ
      have hR := secondHalf_within J hJ
      let δ := cappedFinderError C (t + 1)
      have hδ : 0 ≤ δ := cappedFinderError_nonneg hC.1 _
      let left := rightmostFinder b W L S (firstHalf_ordered J) (hL.2.trans hhi)
        (hD.restrict hL) (t + 1)
      let right := rightmostFinder b W R S (secondHalf_ordered J hJ) (hR.2.trans hhi)
        (hD.restrict hR) (t + 1)
      let leftSpec := rightmostFinderSpec b W L S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.restrict hL) x
      let rightSpec := rightmostFinderSpec b W R S (secondHalf_ordered J hJ)
        (hR.2.trans hhi) (hD.restrict hR) x
      have hleft : 1 - δ ≤ left.prob x leftSpec :=
        rightmostFinder_correct b W L S (firstHalf_ordered J) (hL.2.trans hhi)
          (hD.restrict hL) C (hC.restrict hL) (t + 1) x ((localClosedVolume_restrict hL x).trans hV)
      have hright : 1 - δ ≤ right.prob x rightSpec :=
        rightmostFinder_correct b W R S (secondHalf_ordered J hJ) (hR.2.trans hhi)
          (hD.restrict hR) C (hC.restrict hR) (t + 1) x ((localClosedVolume_restrict hR x).trans hV)
      let e := finderList L S.starts (hL.2.trans hhi)
      let maximum := finderMaybeRightmost e t
      let after : Option (Fin n) → Preparation (Fin n) LazyLetter (EligibleLabel n) :=
        fun p => match p with
        | none => left
        | some i => (cappedAfterPivot J S hhi W t i).bind fun o =>
            if o.isPair then Preparation.pure o else left
      let Q : Bool → Preparation (Fin n) LazyLetter (EligibleLabel n) :=
        fun yes => if yes then right else maximum.bind after
      let D := finderDetector R S (hR.2.trans hhi) (hD.restrict hR) W t
      have hDprob : 1 - δ ≤ D.prob x (eligiblePredicate R S x) := by
        have hh := finderDetector_correct R S (hR.2.trans hhi) (hD.restrict hR) W t x
          (Or.inr ((localClosedVolume_restrict hR x).trans hV))
        have he := (cappedFinderError_search hC.1 t).2
        linarith
      have hmax : 1 - δ ≤ maximum.prob x (canonicalRightmost e x) := by
        have h := finderMaybeRightmost_correct e
          (finderList_strictMono L S.starts (hL.2.trans hhi)).injective t x
        have he := (cappedFinderError_search hC.1 t).1
        linarith
      have hQ : 1 - 3 * δ ≤ (Q (eligiblePredicate R S x)).prob x
          (rightmostFinderSpec b W J S hJ hhi hD x) := by
        by_cases hl : eligiblePredicate R S x = true
        · have hs : rightmostFinderSpec b W J S hJ hhi hD x = rightSpec := by
            rw [rightmostFinderSpec, dite_eq_right hk, dite_eq_right hn]
            dsimp only
            rw [ite_eq_left hl]
          rw [hs]
          change 1 - 3 * δ ≤ (if eligiblePredicate R S x then right else maximum.bind after).prob x rightSpec
          simp only [hl, ite_true]
          linarith
        · have hlf : eligiblePredicate R S x = false := Bool.eq_false_of_not_eq_true hl
          have hafter : 1 - 2 * δ ≤ (after (canonicalRightmost e x)).prob x
              (rightmostFinderSpec b W J S hJ hhi hD x) := by
            cases hp : canonicalRightmost e x with
            | none =>
                have hs : rightmostFinderSpec b W J S hJ hhi hD x = leftSpec := by
                  rw [rightmostFinderSpec, dite_eq_right hk, dite_eq_right hn]
                  dsimp only
                  rw [ite_eq_right hl]
                  change (match canonicalRightmost e x with
                    | none => leftSpec
                    | some i => if (cappedAfterPivotSpec J S hhi W i x).isPair then
                        cappedAfterPivotSpec J S hhi W i x else leftSpec) = leftSpec
                  rw [hp]
                rw [hs]
                change 1 - 2 * δ ≤ left.prob x leftSpec
                linarith
            | some i =>
                let o := cappedAfterPivotSpec J S hhi W i x
                let A : EligibleLabel n → Preparation (Fin n) LazyLetter (EligibleLabel n) :=
                  fun p => if p.isPair then Preparation.pure p else left
                have hs : rightmostFinderSpec b W J S hJ hhi hD x = if o.isPair then o else leftSpec := by
                  rw [rightmostFinderSpec, dite_eq_right hk, dite_eq_right hn]
                  dsimp only
                  rw [ite_eq_right hl]
                  change (match canonicalRightmost e x with
                    | none => leftSpec
                    | some i => if (cappedAfterPivotSpec J S hhi W i x).isPair then
                        cappedAfterPivotSpec J S hhi W i x else leftSpec) = _
                  rw [hp]
                have hA : 1 - δ ≤ (A o).prob x (rightmostFinderSpec b W J S hJ hhi hD x) := by
                  rw [hs]
                  dsimp only [A]
                  split_ifs
                  · rw [pure_prob]
                    simp only [ite_true]
                    linarith
                  · exact hleft
                have hi : 1 - δ ≤ (cappedAfterPivot J S hhi W t i).prob x o := by
                  have h := cappedAfterPivot_correct J S hhi W t i x
                  have he := (cappedFinderError_search hC.1 t).1
                  linarith
                have h := bind_correct_of_label (cappedAfterPivot J S hhi W t i) A x o
                  (rightmostFinderSpec b W J S hJ hhi hD x) hδ hi hA
                change 1 - 2 * δ ≤ ((cappedAfterPivot J S hhi W t i).bind A).prob x _
                linarith
          have h := bind_correct_of_label maximum after x (canonicalRightmost e x)
            (rightmostFinderSpec b W J S hJ hhi hD x) (by positivity : 0 ≤ 2 * δ) hmax hafter
          change 1 - 3 * δ ≤ (if eligiblePredicate R S x then right else maximum.bind after).prob x _
          simp only [hlf, Bool.false_eq_true, ite_false]
          linarith
      have h := bind_correct_of_label D Q x (eligiblePredicate R S x)
        (rightmostFinderSpec b W J S hJ hhi hD x) (by positivity : 0 ≤ 3 * δ) hDprob hQ
      rw [rightmostFinder, dite_eq_right hk, dite_eq_right hn]
      change 1 - cappedFinderError C t ≤ (D.bind Q).prob x _
      rw [cappedFinderError_step]
      change 1 - 4 * δ ≤ _
      linarith
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.1 hn).1
  · exact (finderHalf_bounds J hD.1 hn).2.1

end MonoidProduct.FixedHeight.CarrierBase
