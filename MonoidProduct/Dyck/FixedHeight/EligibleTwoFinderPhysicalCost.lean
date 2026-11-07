import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderLocalCost

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2000

/-! # Geometrically summed all-input E₂ finder cap

The physical root contracts at every recursive call. Amplification increases
only with depth, so there is no uncharged logarithm of carrier count or length.
-/
namespace MonoidProduct.FixedHeight.EligibleTwoFinder
open MonoidProduct.M2 CarrierBase
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
open MonoidProduct.ColoredInversion

/-- The actual physical finder has a public fourth-root cap on all inputs,
including arbitrary erroneous measured histories and inputs outside U₂≤W. -/
theorem physicalFinder_cost (F : DetectorFamily) {n : ℕ} (b W : ℕ)
    (J : Window) (S : PublicMask) (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n)
    (hD : CarrierDensity b J S) (hKW : carrierSize J S ≤ W) (t : ℕ) (x : M2Word n) :
    (physicalFinder F b W J S hJ hhi hD t).cost x ≤
      32 * physicalLocalConstant F b * ((t:ℝ)+64) * finderRoot J.length W := by
  have hA := physicalLocalConstant_nonneg F b
  have hroot0 := finderRoot_nonneg (J.length:ℝ) (W:ℝ)
  by_cases hk : carrierSize J S = 0
  · rw [physicalFinder, dite_eq_left hk]
    change (0:ℝ) ≤ _
    positivity
  · have hkpos := Nat.pos_of_ne_zero hk
    have hlenpos := hkpos.trans_le (carrierSize_le_length J S)
    have hWpos := hkpos.trans_le hKW
    let A := physicalLocalConstant F b
    let R := finderRoot J.length W
    have hbase : 32*pivotCoefficient ≤ A := by
      have hcross := crossingCoefficient_nonneg
      have hr := finderRoot_nonneg (32:ℝ) 2
      dsimp [A,physicalLocalConstant]
      have hpos : 0 ≤ 16384 *
          (1 + Real.sqrt (F.positive b * F.negative b) * finderRoot 32 2) := by positivity
      linarith
    by_cases hn : J.length ≤ b
    · rw [physicalFinder, dite_eq_right hk, dite_eq_left hn]
      have hc := base_cost J S hhi W t (cappedBaseList J S hhi) x
      have hlist : ((cappedBaseList J S hhi).length:ℝ) ≤ 32 := by
        have hs := hD.finderUpper.small hD.lower.1
          (show J.Within J from ⟨le_rfl,le_rfl⟩) hn
        have hh : ((cappedBaseList J S hhi).length:ℝ) ≤ carrierSize J S := by
          exact_mod_cast cappedBaseList_length J S hhi hJ
        linarith
      have hp := pivotCap_le_root hlenpos hWpos t
      have hh := mul_le_mul hlist hp (pivotCap_nonneg _ _ _) (by norm_num : (0:ℝ) ≤ 32)
      have hm := mul_le_mul_of_nonneg_right hbase
        (show 0 ≤ ((t:ℝ)+32)*R by dsimp [R]; positivity)
      have ht := Nat.cast_nonneg t (α := ℝ)
      change _ ≤ 32*A*((t:ℝ)+64)*R
      nlinarith [mul_nonneg hA hroot0, mul_nonneg ht (mul_nonneg hA hroot0)]
    · have hL := firstHalf_within J hJ
      have hR := secondHalf_within J hJ
      let left := physicalFinder F b W J.firstHalf S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.restrict hL) (t+1)
      let right := physicalFinder F b W J.secondHalf S (secondHalf_ordered J hJ)
        (hR.2.trans hhi) (hD.restrict hR) (t+1)
      let B := 32*A*((t:ℝ)+65)*(15/16)*R
      have hB : 0 ≤ B := by dsimp [B,R,A]; positivity
      have hcontract (H : Window) (hsize : 4*H.length ≤ 3*J.length) :
          finderRoot H.length W ≤ (15/16:ℝ)*R :=
        finderRoot_contract (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (Nat.cast_nonneg _) (by exact_mod_cast hsize) le_rfl
      have hl : left.cost x ≤ B := by
        have hh := physicalFinder_cost F b W J.firstHalf S (firstHalf_ordered J)
          (hL.2.trans hhi) (hD.restrict hL) ((carrierSize_restrict hL).trans hKW) (t+1) x
        have hs := hcontract J.firstHalf
          (cappedFinder_three_quarters (by have := hD.lower.1; omega)).1
        have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 32*A*((t:ℝ)+65) by positivity)
        simp only [Nat.cast_add, Nat.cast_one] at hh
        dsimp only [B]
        nlinarith
      have hr : right.cost x ≤ B := by
        have hh := physicalFinder_cost F b W J.secondHalf S (secondHalf_ordered J hJ)
          (hR.2.trans hhi) (hD.restrict hR) ((carrierSize_restrict hR).trans hKW) (t+1) x
        have hs := hcontract J.secondHalf
          (cappedFinder_three_quarters (by have := hD.lower.1; omega)).2
        have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 32*A*((t:ℝ)+65) by positivity)
        simp only [Nat.cast_add, Nat.cast_one] at hh
        dsimp only [B]
        nlinarith
      let after : Option (SourceHull n) → Preparation (Fin n) LazyLetter (Option (SourceHull n)) :=
        fun o => match o with
        | none => right
        | some e => Preparation.pure (some e)
      have ha : ∀ o, (after o).cost x ≤ B := by
        intro o
        cases o with
        | none => exact hr
        | some e => exact hB
      let X := crossing J S hJ hhi hD W t
      let D := detector F J.firstHalf S (hL.2.trans hhi) (hD.restrict hL) W t
      have hx : (X.bind after).cost x ≤ X.cost x + B := bind_cost_le X after x (le_refl _) ha
      let Q := fun yes : Bool => if yes then left else X.bind after
      have hq : ∀ yes, (Q yes).cost x ≤ X.cost x + B := by
        intro yes
        cases yes with
        | false => exact hx
        | true => change left.cost x ≤ X.cost x+B; linarith [X.cost_nonneg x]
      have hh := bind_cost_le D Q x (le_refl _) hq
      have hd := detector_cost_root F J S hJ hhi hD W t (by omega) hKW x
      have hc := crossing_cost J S hJ hhi hD W t hkpos hKW x
      have hlocal : D.cost x+X.cost x ≤ A*((t:ℝ)+32)*R := by
        have hbase0 := pivotCoefficient_nonneg
        have hu : 0 ≤ ((t:ℝ)+32)*R := by dsimp [R]; positivity
        dsimp only [A,physicalLocalConstant]
        nlinarith
      rw [physicalFinder, dite_eq_right hk, dite_eq_right hn]
      change (D.bind Q).cost x ≤ 32*A*((t:ℝ)+64)*R
      have hpay : A*((t:ℝ)+32)*R+B ≤ 32*A*((t:ℝ)+64)*R := by
        dsimp only [B]
        nlinarith [mul_nonneg hA hroot0,
          mul_nonneg (Nat.cast_nonneg t (α:=ℝ)) (mul_nonneg hA hroot0)]
      linarith
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.lower.1 hn).1
  · exact (finderHalf_bounds J hD.lower.1 hn).2.1

end MonoidProduct.FixedHeight.EligibleTwoFinder
