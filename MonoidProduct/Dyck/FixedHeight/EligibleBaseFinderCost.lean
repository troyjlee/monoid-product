import MonoidProduct.Dyck.FixedHeight.EligibleBaseFinderCorrect

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2000
set_option maxHeartbeats 1200000

/-! # All-input fourth-root cap for the publicly capped carrier finder -/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2 MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation MonoidProduct.ColoredInversion

/-- No public carrier can contain more coordinates than its physical window. -/
theorem carrierSize_le_length (J : Window) (S : PublicMask) : carrierSize J S ≤ J.length := by
  apply le_trans (Finset.card_le_card (Finset.inter_subset_right))
  simp [Window.positions, Window.length]

/-- Fourth-root products factor into separate nonnegative public scales. -/
theorem finderRoot_mul {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    finderRoot (a * u) (b * v) = finderRoot a b * finderRoot u v := by
  unfold finderRoot
  rw [show a * u * (b * v) = (a * b) * (u * v) by ring,
    Real.sqrt_mul (mul_nonneg ha hb), Real.sqrt_mul (Real.sqrt_nonneg _)]

/-- The internal detector sees at most 2C length/b carrier addresses of the parent. -/
theorem finder_left_carrier_bound {C : ℝ} {b : ℕ} {J : Window} {S : PublicMask}
    (hC : FinderUpperDensity C b J S) (hb : 0 < b) (hJ : J.lo ≤ J.hi)
    (hn : b < J.length) : (b : ℝ) * carrierSize J.firstHalf S ≤ 2 * C * J.length := by
  have hL := firstHalf_within J hJ
  have h := mul_le_mul_of_nonneg_right (hC.2 J.firstHalf hL) (Nat.cast_nonneg b)
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have he : C * (1 + (J.firstHalf.length : ℝ) / b) * b =
      C * (b + J.firstHalf.length) := by field_simp
  rw [he] at h
  have hlen : J.firstHalf.length ≤ J.length := by
    dsimp [Window.firstHalf, Window.midpoint, Window.length]; omega
  have hl : (J.firstHalf.length : ℝ) ≤ J.length := by exact_mod_cast hlen
  have hbr : (b : ℝ) ≤ J.length := by exact_mod_cast hn.le
  have hC0 := hC.1
  nlinarith

/-- Public carrier/volume bounds pay the internal detector entirely at the root scale. -/
theorem finder_detector_root {C : ℝ} {b k L W : ℕ} (hC : 0 ≤ C)
    (hbk : (b : ℝ) * k ≤ 2 * C * L) (hkW : k ≤ W) :
    eligibleDetectorDualCap finderDetectorConstant b k 1 W ≤
      finderDetectorConstant * finderRoot (2 * C) 2 * finderRoot L W := by
  have hK : 0 ≤ finderDetectorConstant := le_trans (by norm_num) finderDetectorConstant_one_le
  rw [eligibleDetectorDualCap_one _ hK]
  have hkWr : (k : ℝ) ≤ W := by exact_mod_cast hkW
  have hroot := finderRoot_mono (show 0 ≤ (b : ℝ) * k by positivity)
    (show 0 ≤ (k : ℝ) + W by positivity) hbk
    (show (k : ℝ) + W ≤ 2 * W by linarith)
  rw [finderRoot_mul (by positivity) (by norm_num) (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hroot
  have hh := mul_le_mul_of_nonneg_right hroot hK
  nlinarith

/-- Every half has at most three quarters of a nonbase parent's physical length. -/
theorem cappedFinder_three_quarters {J : Window} (hn : 1 < J.length) :
    4 * J.firstHalf.length ≤ 3 * J.length ∧
      4 * J.secondHalf.length ≤ 3 * J.length := by
  dsimp [Window.firstHalf, Window.secondHalf, Window.midpoint, Window.length] at *
  omega

/-- Explicit public local coefficient, depending only on upper spacing and the universal dual. -/
noncomputable def cappedFinderLocalConstant (C : ℝ) : ℝ :=
  2 * C * 4718595 + 32768 * (1 + finderDetectorConstant * finderRoot (2 * C) 2) + 9437188

/-- The local coefficient is nonnegative for every valid upper-spacing constant. -/
theorem cappedFinderLocalConstant_nonneg {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ cappedFinderLocalConstant C := by
  have hK := finderDetectorConstant_one_le
  have hK0 : 0 ≤ finderDetectorConstant := le_trans (by norm_num) hK
  have hr := finderRoot_nonneg (2 * C) 2
  unfold cappedFinderLocalConstant
  positivity

/-- Every input obeys a fixed public fourth-root expected-query cap. No input-volume
premise, success event, or correctness of earlier searches is used in this bound. -/
theorem cappedFinder_cost {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S)
    (C : ℝ) (hC : FinderUpperDensity C b J S) (hKW : carrierSize J S ≤ W)
    (t : ℕ) (x : M2Word n) :
    (cappedFinder b W J S hJ hhi hD t).cost x ≤
      16 * cappedFinderLocalConstant C * ((t : ℝ) + 32) * finderRoot J.length W := by
  by_cases hk : carrierSize J S = 0
  · rw [cappedFinder, dite_eq_left hk]
    change (0 : ℝ) ≤ _
    have hA := cappedFinderLocalConstant_nonneg hC.1
    have hr := finderRoot_nonneg (J.length : ℝ) (W : ℝ)
    positivity
  · have hkpos : 0 < carrierSize J S := Nat.pos_of_ne_zero hk
    have hW : 1 ≤ W := hkpos.trans_le hKW
    have hlenpos : 0 < J.length := hkpos.trans_le (carrierSize_le_length J S)
    let F := finderRoot J.length W
    let A := cappedFinderLocalConstant C
    have hF : 1 ≤ F := one_le_finderRoot (by exact_mod_cast hlenpos) (by exact_mod_cast hW)
    have hF0 : 0 ≤ F := le_trans (by norm_num) hF
    have hA : 0 ≤ A := cappedFinderLocalConstant_nonneg hC.1
    by_cases hn : J.length ≤ b
    · rw [cappedFinder, dite_eq_right hk, dite_eq_left hn]
      have hc := cappedBase_cost J S hhi W t (cappedBaseList J S hhi) x
      have hsize := hC.small (by have := hD.1; omega) (show J.Within J from ⟨le_rfl, le_rfl⟩) hn
      have hlist : ((cappedBaseList J S hhi).length : ℝ) ≤ 2 * C :=
        (show ((cappedBaseList J S hhi).length : ℝ) ≤ carrierSize J S by
          exact_mod_cast cappedBaseList_length J S hhi hJ).trans hsize
      have hs := sqrt_min_le_finderRoot J.length W
      have hp : 2 + (t + 1 : ℕ) * (4718593 * Real.sqrt ((min J.length W : ℕ) : ℝ)) ≤
          4718595 * ((t : ℝ) + 1) * F := by
        dsimp only [F] at hF
        simp only [Nat.cast_add, Nat.cast_one]
        nlinarith [Nat.cast_nonneg t (α := ℝ), mul_le_mul_of_nonneg_left hs
          (show 0 ≤ ((t : ℝ) + 1) * 4718593 by positivity)]
      have hh := mul_le_mul hlist hp (by positivity) (by have := hC.1; positivity)
      have hco : 2 * C * 4718595 ≤ A := by
        have hK := finderDetectorConstant_one_le
        dsimp [A, cappedFinderLocalConstant]
        have hroot := finderRoot_nonneg (2 * C) 2
        nlinarith
      have hh' := mul_le_mul_of_nonneg_right hco (show 0 ≤ ((t : ℝ) + 1) * F by positivity)
      change _ ≤ 16 * A * ((t : ℝ) + 32) * F
      nlinarith [mul_nonneg hA hF0,
        mul_nonneg (Nat.cast_nonneg t (α := ℝ)) (mul_nonneg hA hF0)]
    · let L := J.firstHalf
      let R := J.secondHalf
      have hL := firstHalf_within J hJ
      have hR := secondHalf_within J hJ
      let left := cappedFinder b W L S (firstHalf_ordered J) (hL.2.trans hhi)
        (hD.restrict hL) (t + 1)
      let right := cappedFinder b W R S (secondHalf_ordered J hJ) (hR.2.trans hhi)
        (hD.restrict hR) (t + 1)
      let B := 16 * A * ((t : ℝ) + 33) * (15 / 16) * F
      have hB : 0 ≤ B := by dsimp [B]; positivity
      have hcontract (H : Window) (hsize : 4 * H.length ≤ 3 * J.length) :
          finderRoot H.length W ≤ (15 / 16 : ℝ) * F :=
        finderRoot_contract (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (Nat.cast_nonneg _) (by exact_mod_cast hsize) le_rfl
      have hleft : left.cost x ≤ B := by
        have hh := cappedFinder_cost b W L S (firstHalf_ordered J) (hL.2.trans hhi)
          (hD.restrict hL) C (hC.restrict hL) ((carrierSize_restrict hL).trans hKW) (t + 1) x
        have hc := hcontract L (cappedFinder_three_quarters (by have := hD.1; omega)).1
        have hm := mul_le_mul_of_nonneg_left hc
          (show 0 ≤ 16 * A * ((t : ℝ) + 33) by positivity)
        dsimp only [B]
        simp only [Nat.cast_add, Nat.cast_one] at hh
        nlinarith
      have hright : right.cost x ≤ B := by
        have hh := cappedFinder_cost b W R S (secondHalf_ordered J hJ) (hR.2.trans hhi)
          (hD.restrict hR) C (hC.restrict hR) ((carrierSize_restrict hR).trans hKW) (t + 1) x
        have hc := hcontract R (cappedFinder_three_quarters (by have := hD.1; omega)).2
        have hm := mul_le_mul_of_nonneg_left hc
          (show 0 ≤ 16 * A * ((t : ℝ) + 33) by positivity)
        dsimp only [B]
        simp only [Nat.cast_add, Nat.cast_one] at hh
        nlinarith
      let e := finderList L S.starts (hL.2.trans hhi)
      let maximum := finderMaybeRightmost e t
      let D := finderDetector L S (hL.2.trans hhi) (hD.restrict hL) W t
      let pbound := 4718595 * ((t : ℝ) + 1) * F
      have hpbound : 0 ≤ pbound := by dsimp [pbound]; positivity
      have hmax : maximum.cost x ≤ 4718593 * ((t : ℝ) + 1) * F := by
        have hh := finderMaybeRightmost_cost e t x
        conv at hh => rhs; rw [windowMask_card L S.starts (firstHalf_ordered J)]
        have hkL := (startsSize_le L S).trans (carrierSize_restrict hL)
        have hklen := hkL.trans (carrierSize_le_length J S)
        have hkW := hkL.trans hKW
        have hs : Real.sqrt (eligibleSize L S.starts : ℝ) ≤ F :=
          (Real.sqrt_le_sqrt (show (eligibleSize L S.starts : ℝ) ≤ (min J.length W : ℕ) by
            exact_mod_cast le_min hklen hkW)).trans (sqrt_min_le_finderRoot J.length W)
        have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ ((t : ℝ) + 1) * 4718593 by positivity)
        simp only [Nat.cast_add, Nat.cast_one] at hh
        nlinarith
      have hdet : D.cost x ≤ 32768 * (1 + finderDetectorConstant * finderRoot (2 * C) 2) *
          ((t : ℝ) + 1) * F := by
        have hh := finderDetector_cost L S (hL.2.trans hhi) (hD.restrict hL) W t x
        have hc := finder_detector_root hC.1
          (finder_left_carrier_bound hC (by have := hD.1; omega) hJ (by omega))
          ((carrierSize_restrict hL).trans hKW)
        have hp : 1 + eligibleDetectorDualCap finderDetectorConstant b (carrierSize L S) 1 W ≤
            (1 + finderDetectorConstant * finderRoot (2 * C) 2) * F := by nlinarith
        have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ 32768 * ((t : ℝ) + 1) by positivity)
        simp only [Nat.cast_add, Nat.cast_one] at hh
        nlinarith
      have hpiv (i : Fin n) : (cappedAfterPivot J S hhi W t i).cost x ≤ pbound := by
        have hh := cappedAfterPivot_cost J S hhi W t i x
        have hs := sqrt_min_le_finderRoot J.length W
        have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ ((t : ℝ) + 1) * 4718593 by positivity)
        simp only [Nat.cast_add, Nat.cast_one] at hh
        dsimp only [pbound]
        nlinarith [Nat.cast_nonneg t (α := ℝ)]
      let after : Option (Fin n) → Preparation (Fin n) LazyLetter (EligibleLabel n) :=
        fun p => match p with
        | none => right
        | some i => (cappedAfterPivot J S hhi W t i).bind fun p =>
            if p.isPair then Preparation.pure p else right
      have hafter : (maximum.bind after).cost x ≤ maximum.cost x + (pbound + B) := by
        apply bind_cost_le maximum after x (le_refl _)
        intro p
        cases p with
        | none => change right.cost x ≤ pbound + B; linarith
        | some i =>
            apply bind_cost_le (cappedAfterPivot J S hhi W t i) _ x (hpiv i)
            intro p
            split_ifs
            · change (0 : ℝ) ≤ B; exact hB
            · exact hright
      let Q : Bool → Preparation (Fin n) LazyLetter (EligibleLabel n) :=
        fun yes => if yes then left else maximum.bind after
      have hwhole : (D.bind Q).cost x ≤ D.cost x + maximum.cost x + pbound + B := by
        have hh := bind_cost_le D Q x (le_refl _) (D := maximum.cost x + pbound + B) (by
          intro yes
          cases yes with
          | false => simpa only [Q, Bool.false_eq_true, ite_false, add_assoc] using hafter
          | true =>
              change left.cost x ≤ maximum.cost x + pbound + B
              linarith [maximum.cost_nonneg x])
        linarith
      rw [cappedFinder, dite_eq_right hk, dite_eq_right hn]
      change (D.bind Q).cost x ≤ 16 * A * ((t : ℝ) + 32) * F
      have hnode : D.cost x + maximum.cost x + pbound ≤ A * ((t : ℝ) + 1) * F := by
        have hC0 := hC.1
        have hu : 0 ≤ ((t : ℝ) + 1) * F := by positivity
        dsimp only [pbound, A, cappedFinderLocalConstant]
        nlinarith
      have hpay : A * ((t : ℝ) + 1) * F + B ≤ 16 * A * ((t : ℝ) + 32) * F := by
        dsimp only [B]
        nlinarith [mul_nonneg hA hF0]
      linarith
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.1 hn).1
  · exact (finderHalf_bounds J hD.1 hn).2.1

end MonoidProduct.FixedHeight.CarrierBase
