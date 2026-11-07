import MonoidProduct.Dyck.M2.EligibleFinderSound

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 1500
set_option maxHeartbeats 1200000

/-! # Summable depth error for the concrete shrinking eligible finder -/
namespace MonoidProduct.M2
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

/-- Public error envelope at recursion depth `t`. -/
noncomputable def finderError (t : ℕ) : ℝ := (1 / 4 : ℝ) ^ t

/-- Every depth error is nonnegative. -/
theorem finderError_nonneg (t : ℕ) : 0 ≤ finderError t := by unfold finderError; positivity

/-- Four subroutine and continuation losses fit the parent error budget exactly. -/
theorem finderError_step (t : ℕ) : finderError t = 4 * finderError (t + 1) := by
  unfold finderError
  rw [pow_succ]
  ring

/-- Verified search amplification fits the common depth envelope. -/
theorem finderSearch_error_le (t : ℕ) : (1 / 6561 : ℝ) ^ (t + 1) ≤ finderError (t + 1) :=
  pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- On the single host-volume event, the actual finite procedure matches its exact
shrinking specification with summable depth error. No correctness is assumed off promise. -/
theorem eligibleFinder_correct (b W : ℕ) : ∀ (n : ℕ) (S : Finset ℕ)
    (hD : EligibleDensity b (hostWindow n) S), FinderSparsity b (hostWindow n) S →
    ∀ (t : ℕ) (x : M2Word n), localVolume x (hostWindow n) S ≤ W →
      1 - finderError t ≤ (eligibleFinder b W n S hD t).prob x (eligibleFinderSpec b n S hD x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro S hD hSparse t x hV
      by_cases hn : n ≤ b
      · rw [eligibleFinder, dite_eq_left hn, eligibleFinderSpec, dite_eq_left hn]
        have hc := finderBase_correct t (finderBaseList n S) x
        have hk := hSparse (hostWindow n) ⟨le_rfl, le_rfl⟩ (by simpa [hostWindow, Window.length])
        have hlen : ((finderBaseList n S).length : ℝ) ≤ 3 := by
          rw [finderBaseList_length]
          exact_mod_cast hk
        have he := finderSearch_error_le t
        have hn := finderError_nonneg (t + 1)
        have hp : 0 ≤ (1 / 6561 : ℝ) ^ (t + 1) := by positivity
        rw [finderError_step]
        nlinarith
      · let L := (hostWindow n).firstHalf
        let R := (hostWindow n).secondHalf
        have hLhi : L.hi ≤ n := (midpoint_host_bounds n).2.1
        have hRhi : R.hi ≤ n := (midpoint_host_bounds n).2.2.2
        have hL : L.lo ≤ L.hi := (midpoint_host_bounds n).1
        have hR : R.lo ≤ R.hi := (midpoint_host_bounds n).2.2.1
        let δ := finderError (t + 1)
        have hδ : 0 ≤ δ := finderError_nonneg _
        let left := finderLift L hLhi
          (eligibleFinder b W L.length (windowMask L S) (finder_left_density hD) (t + 1))
        let right := finderLift R hRhi
          (eligibleFinder b W R.length (windowMask R S) (finder_right_density hD) (t + 1))
        let leftSpec := (eligibleFinderSpec b L.length (windowMask L S) (finder_left_density hD)
          (physicalWindowWord (extendWord x) L)).map (windowEmb L hLhi)
        let rightSpec := (eligibleFinderSpec b R.length (windowMask R S) (finder_right_density hD)
          (physicalWindowWord (extendWord x) R)).map (windowEmb R hRhi)
        have hleft : 1 - δ ≤ left.prob x leftSpec := by
          rw [finderLift_prob]
          apply ih L.length (finder_children_smaller hD.1 hn).1 (windowMask L S)
            (finder_left_density hD)
            ((hSparse.restrict (finder_left_within n)).window_reindex hL) (t + 1)
          rw [(physicalWindowWord_host_geometry (extendWord x) L S hL).2.2.2]
          exact (eligibleVolume_restrict (finder_left_within n)).trans hV
        have hright : 1 - δ ≤ right.prob x rightSpec := by
          rw [finderLift_prob]
          apply ih R.length (finder_children_smaller hD.1 hn).2 (windowMask R S)
            (finder_right_density hD)
            ((hSparse.restrict (finder_right_within n)).window_reindex hR) (t + 1)
          rw [(physicalWindowWord_host_geometry (extendWord x) R S hR).2.2.2]
          exact (eligibleVolume_restrict (finder_right_within n)).trans hV
        let e := finderList L S hLhi
        let maximum := finderMaybeRightmost e t
        let after : Option (Fin n) → Preparation (Fin n) LazyLetter (EligibleLabel n) :=
          fun p => match p with
          | none => right
          | some i => (finderAfterPivot t i).bind fun o =>
              if o.isPair then Preparation.pure o else right
        let Q : Bool → Preparation (Fin n) LazyLetter (EligibleLabel n) :=
          fun yes => if yes then left else maximum.bind after
        let D := finderDetector L S hLhi (hD.restrict (finder_left_within n)) W t
        have hDprob : 1 - δ ≤ D.prob x (eligiblePredicate L S x) :=
          finderDetector_correct_of_host_volume L S hLhi _ W t x hV
        have hmax : 1 - δ ≤ maximum.prob x (canonicalRightmost e x) := by
          have h := finderMaybeRightmost_correct e (finderList_strictMono L S hLhi).injective t x
          have he := finderSearch_error_le t
          linarith
        have hQ : 1 - 3 * δ ≤ (Q (eligiblePredicate L S x)).prob x
            (eligibleFinderSpec b n S hD x) := by
          by_cases hl : eligiblePredicate L S x = true
          · have hs : eligibleFinderSpec b n S hD x = leftSpec := by
              rw [eligibleFinderSpec, dite_eq_right hn]
              dsimp only
              rw [ite_eq_left hl]
            rw [hs]
            change 1 - 3 * δ ≤ (if eligiblePredicate L S x then left else maximum.bind after).prob x leftSpec
            simp only [hl, ite_true]
            linarith
          · have hlf : eligiblePredicate L S x = false := Bool.eq_false_of_not_eq_true hl
            have hafter : 1 - 2 * δ ≤ (after (canonicalRightmost e x)).prob x
                (eligibleFinderSpec b n S hD x) := by
              cases hp : canonicalRightmost e x with
              | none =>
                  have hs : eligibleFinderSpec b n S hD x = rightSpec := by
                    rw [eligibleFinderSpec, dite_eq_right hn]
                    dsimp only
                    rw [ite_eq_right hl]
                    change (match canonicalRightmost e x with
                      | none => rightSpec
                      | some i => if (canonicalEligibleLabel x i).isPair then
                          canonicalEligibleLabel x i else rightSpec) = rightSpec
                    rw [hp]
                  rw [hs]
                  change 1 - 2 * δ ≤ right.prob x rightSpec
                  linarith
              | some i =>
                  let o := canonicalEligibleLabel x i
                  let A : EligibleLabel n → Preparation (Fin n) LazyLetter (EligibleLabel n) :=
                    fun p => if p.isPair then Preparation.pure p else right
                  have hs : eligibleFinderSpec b n S hD x = if o.isPair then o else rightSpec := by
                    rw [eligibleFinderSpec, dite_eq_right hn]
                    dsimp only
                    rw [ite_eq_right hl]
                    change (match canonicalRightmost e x with
                      | none => rightSpec
                      | some i => if (canonicalEligibleLabel x i).isPair then
                          canonicalEligibleLabel x i else rightSpec) = _
                    rw [hp]
                  have hA : 1 - δ ≤ (A o).prob x (eligibleFinderSpec b n S hD x) := by
                    rw [hs]
                    dsimp only [A]
                    split_ifs
                    · rw [pure_prob]
                      simp only [ite_true]
                      linarith
                    · exact hright
                  have hi : 1 - δ ≤ (finderAfterPivot t i).prob x o := by
                    have h := finderAfterPivot_correct t i x
                    have he := finderSearch_error_le t
                    linarith
                  have h := bind_correct_of_label (finderAfterPivot t i) A x o
                    (eligibleFinderSpec b n S hD x) hδ hi hA
                  change 1 - 2 * δ ≤ ((finderAfterPivot t i).bind A).prob x _
                  linarith
            have h := bind_correct_of_label maximum after x (canonicalRightmost e x)
              (eligibleFinderSpec b n S hD x) (by positivity : 0 ≤ 2 * δ) hmax hafter
            change 1 - 3 * δ ≤ (if eligiblePredicate L S x then left else maximum.bind after).prob x _
            simp only [hlf, Bool.false_eq_true, ite_false]
            linarith
        have h := bind_correct_of_label D Q x (eligiblePredicate L S x)
          (eligibleFinderSpec b n S hD x) (by positivity : 0 ≤ 3 * δ) hDprob hQ
        rw [eligibleFinder, dite_eq_right hn]
        change 1 - finderError t ≤ (D.bind Q).prob x (eligibleFinderSpec b n S hD x)
        rw [finderError_step]
        change 1 - 4 * δ ≤ _
        linarith

end MonoidProduct.M2
