import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderPhysicalCorrect

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Public root-scale caps for E₂ local physical searches -/
namespace MonoidProduct.FixedHeight.EligibleTwoFinder
open MonoidProduct.M2 CarrierBase
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
open MonoidProduct.ColoredInversion

/-- Absolute coefficient for one capped two-source pivot. -/
noncomputable def pivotCoefficient : ℝ := 4718595 + 32 * cappedFinderLocalConstant 1

/-- The concrete pivot coefficient is nonnegative. -/
theorem pivotCoefficient_nonneg : 0 ≤ pivotCoefficient := by
  unfold pivotCoefficient
  have := cappedFinderLocalConstant_nonneg (C := 1) (by norm_num)
  positivity

/-- The capped pivot has a fourth-root allowance bound on every input. -/
theorem pivotCap_le_root {L W : ℕ} (hL : 0 < L) (hW : 0 < W) (t : ℕ) :
    pivotCap L W t ≤ pivotCoefficient * ((t : ℝ)+32) * finderRoot L W := by
  have hr : 1 ≤ finderRoot (L:ℝ) (W:ℝ) := one_le_finderRoot
    (by exact_mod_cast (show 1 ≤ L by omega)) (by exact_mod_cast (show 1 ≤ W by omega))
  have hs := sqrt_min_le_finderRoot L W
  have hC := cappedFinderLocalConstant_nonneg (C := 1) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤
    ((t : ℝ)+1)*4718593+32*cappedFinderLocalConstant 1*((t : ℝ)+32) by positivity)
  unfold pivotCap pivotCoefficient
  push_cast at hs hmul ⊢
  nlinarith [Nat.cast_nonneg t (α := ℝ)]

/-- Absolute coefficient for both physical crossing candidates and their checks. -/
noncomputable def crossingCoefficient : ℝ :=
  16 * cappedFinderLocalConstant 16 + 4718593 + 2 * pivotCoefficient

/-- The concrete crossing coefficient is nonnegative. -/
theorem crossingCoefficient_nonneg : 0 ≤ crossingCoefficient := by
  unfold crossingCoefficient
  have := cappedFinderLocalConstant_nonneg (C := 16) (by norm_num)
  have := pivotCoefficient_nonneg
  positivity

/-- The actual crossing stage costs a public fourth-root amount even on bad histories. -/
theorem crossing_cost {n b : ℕ} (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : CarrierDensity b J S)
    (W t : ℕ) (hk : 0 < carrierSize J S) (hKW : carrierSize J S ≤ W) (x : M2Word n) :
    (crossing J S hJ hhi hD W t).cost x ≤
      crossingCoefficient * ((t : ℝ)+32) * finderRoot J.length W := by
  have hL := firstHalf_within J hJ
  have hlen : J.firstHalf.length ≤ J.length := by
    dsimp [Window.firstHalf, Window.midpoint, Window.length]; omega
  have hroot := finderRoot_mono (Nat.cast_nonneg J.firstHalf.length) (Nat.cast_nonneg W)
    (show (J.firstHalf.length : ℝ) ≤ J.length by exact_mod_cast hlen) le_rfl
  have hC := cappedFinderLocalConstant_nonneg (C := 16) (by norm_num)
  have hr := rightmostFinder_cost b W J.firstHalf S (firstHalf_ordered J)
    (hL.2.trans hhi) (hD.lower.restrict hL) 16 (hD.finderUpper.restrict hL)
    ((carrierSize_restrict hL).trans hKW) t x
  have hr' := hr.trans (mul_le_mul_of_nonneg_left hroot
    (show 0 ≤ 16*cappedFinderLocalConstant 16*((t : ℝ)+32) by positivity))
  let e := finderList J.firstHalf S.starts (hL.2.trans hhi)
  have hm : (finderMaybeRightmost e t).cost x ≤
      4718593*((t : ℝ)+32)*finderRoot J.length W := by
    have hh := finderMaybeRightmost_cost e t x
    conv at hh => rhs; rw [windowMask_card J.firstHalf S.starts (firstHalf_ordered J)]
    have hks := (startsSize_le J.firstHalf S).trans (carrierSize_restrict hL)
    have hklen := hks.trans (carrierSize_le_length J S)
    have hkw := hks.trans hKW
    have hs : Real.sqrt (eligibleSize J.firstHalf S.starts : ℝ) ≤ finderRoot J.length W :=
      (Real.sqrt_le_sqrt (show (eligibleSize J.firstHalf S.starts : ℝ) ≤
        (min J.length W : ℕ) by exact_mod_cast le_min hklen hkw)).trans
          (sqrt_min_le_finderRoot J.length W)
    have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ ((t : ℝ)+1)*4718593 by positivity)
    simp only [Nat.cast_add, Nat.cast_one] at hh
    nlinarith [finderRoot_nonneg (J.length : ℝ) (W : ℝ)]
  have hp := pivotCap_le_root (hk.trans_le (carrierSize_le_length J S)) (hk.trans_le hKW) t
  have hc (a z : Option (Fin n)) := (checkCandidates_cost J S hhi W t a z x).trans
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2))
  have ha (o : EligibleLabel n) := bind_cost_le (finderMaybeRightmost e t)
    (fun a => checkCandidates J S hhi W t (labelStart o) a) x hm (hc (labelStart o))
  have hh := bind_cost_le
    (rightmostFinder b W J.firstHalf S (firstHalf_ordered J)
      (hL.2.trans hhi) (hD.lower.restrict hL) t)
    (fun o => (finderMaybeRightmost e t).bind fun a =>
      checkCandidates J S hhi W t (labelStart o) a) x hr' ha
  change _ ≤ _ at hh
  change _ ≤ _
  exact hh.trans (le_of_eq (by unfold crossingCoefficient; ring))

/-- At threshold one the asymmetric E₂ cap is a coefficient times the same fourth root. -/
theorem detectorDualCap_one (F : DetectorFamily) (b k W : ℕ) :
    liftDetectorDualCap (F.negative b) (F.positive b) F.exponent b k 1 W =
      Real.sqrt (F.positive b * F.negative b) * finderRoot ((b:ℝ)*k) ((k:ℝ)+W) := by
  unfold liftDetectorDualCap multiplicityEnvelope
  simp only [Nat.cast_one, Real.one_rpow, mul_one]
  rw [show F.positive b * Real.sqrt ((b:ℝ)*k) *
      (F.negative b * Real.sqrt ((k:ℝ)+W)) =
    (F.positive b * F.negative b) *
      (Real.sqrt ((b:ℝ)*k) * Real.sqrt ((k:ℝ)+W)) by ring]
  rw [Real.sqrt_mul (mul_nonneg (F.positive_pos b).le (F.negative_pos b).le)]
  rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ (b:ℝ)*k)]
  rfl

/-- The native detector at the left half is charged to the parent physical root. -/
theorem detector_cost_root (F : DetectorFamily) {n b : ℕ} (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : CarrierDensity b J S)
    (W t : ℕ) (hn : b < J.length) (hKW : carrierSize J S ≤ W) (x : M2Word n) :
    (detector F J.firstHalf S ((firstHalf_within J hJ).2.trans hhi)
      (hD.restrict (firstHalf_within J hJ)) W t).cost x ≤
      16384 * (1 + Real.sqrt (F.positive b * F.negative b) * finderRoot 32 2) *
        ((t:ℝ)+32) * finderRoot J.length W := by
  have hL := firstHalf_within J hJ
  have hb := hD.lower.1
  have hkW := (carrierSize_restrict hL).trans hKW
  have hbk := finder_left_carrier_bound hD.finderUpper hb hJ hn
  have hr := finderRoot_mono (show 0 ≤ (b:ℝ)*carrierSize J.firstHalf S by positivity)
    (show 0 ≤ (carrierSize J.firstHalf S:ℝ)+W by positivity) hbk
    (show (carrierSize J.firstHalf S:ℝ)+W ≤ 2*W by exact_mod_cast (by omega :
      carrierSize J.firstHalf S + W ≤ 2*W))
  norm_num only [show (2:ℝ)*16=32 by norm_num] at hr
  rw [finderRoot_mul (by norm_num) (by norm_num) (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hr
  have hc := detector_cost F J.firstHalf S (hL.2.trans hhi) (hD.restrict hL) W t x
  rw [detectorCap, detectorDualCap_one] at hc
  by_cases hk : carrierSize J S = 0
  · have hkl : carrierSize J.firstHalf S = 0 := by have := carrierSize_restrict (S := S) hL; omega
    simp only [detector, hkl, Nat.lt_irrefl, dite_eq_right, Preparation.pure]
    have := finderRoot_nonneg (32:ℝ) 2
    have := finderRoot_nonneg (J.length:ℝ) (W:ℝ)
    positivity
  · have hroot : 1 ≤ finderRoot (J.length:ℝ) (W:ℝ) := one_le_finderRoot
      (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk).trans (carrierSize_le_length J S))
      (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk).trans hKW)
    have hmul := mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg (F.positive b * F.negative b))
    have h0 := finderRoot_nonneg (J.length:ℝ) (W:ℝ)
    have hC : 0 ≤ Real.sqrt (F.positive b * F.negative b) * finderRoot 32 2 := by
      exact mul_nonneg (Real.sqrt_nonneg _) (finderRoot_nonneg _ _)
    nlinarith [Nat.cast_nonneg t (α := ℝ)]

/-- One public coefficient pays the small-node and nonbase physical work. -/
noncomputable def physicalLocalConstant (F : DetectorFamily) (b : ℕ) : ℝ :=
  32*pivotCoefficient + crossingCoefficient +
    16384*(1 + Real.sqrt (F.positive b * F.negative b)*finderRoot 32 2)

/-- The public coefficient is nonnegative for every native detector family. -/
theorem physicalLocalConstant_nonneg (F : DetectorFamily) (b : ℕ) :
    0 ≤ physicalLocalConstant F b := by
  unfold physicalLocalConstant
  have := pivotCoefficient_nonneg
  have := crossingCoefficient_nonneg
  have := finderRoot_nonneg (32:ℝ) 2
  positivity

end MonoidProduct.FixedHeight.EligibleTwoFinder
