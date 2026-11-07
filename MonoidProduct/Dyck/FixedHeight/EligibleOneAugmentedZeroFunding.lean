import MonoidProduct.Dyck.FixedHeight.EligibleOneAugmentedZero

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Zero-source funding with the same actual EMPTY mass and no extra density power -/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open CarrierBase MonoidProduct.M2 CarrierDetectorStage
open MonoidProduct.Infix.CappedQueryStopped

/-- Zero sources force the negative answer at the next event level. -/
theorem eventPredicate_two_false_source_zero {n : ℕ} (J : Window) (S : PublicMask)
    (x : M2Word n) (hs : CarrierBase.localResetCount x J S = 0) :
    eventPredicate 2 J S x = false := by
  apply lift_empty_negative (q := 1)
  simpa only [EligibleLiftOutput.Valid,eventCount_one] using hs

/-- The original EMPTY factor fits the negative level-two scale directly;
its probability is never estimated a second time. -/
theorem emptyOneValidityCost_le_levelTwoScale_zero {n : ℕ} (b : ℕ)
    (hb : 1 ≤ b) (J : Window) (S : PublicMask) {K : ℝ} (hK : 0 ≤ K)
    (x : M2Word n) (hs : CarrierBase.localResetCount x J S = 0) :
    emptyOneValidityCost K b J S x ≤ K * levelTwoScale b J S x := by
  have hs' : liftCount 1 J S x = 0 := by simpa only [liftCount,eventCount_one] using hs
  have hx := eventPredicate_two_false_source_zero J S x hs
  have hU : liftVolume 1 J S x ≤ liftVolume 2 J S x := by
    simp only [liftVolume,lowerEventVolume,Finset.sum_range_succ,
      Finset.sum_range_zero,zero_add]
    omega
  have hroot : Real.sqrt ((carrierSize J S : ℝ)+liftVolume 1 J S x) ≤
      Real.sqrt ((carrierSize J S : ℝ)+liftVolume 2 J S x) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_left hU (carrierSize J S))
  have hB : (1 : ℝ) ≤ (b : ℝ)^(1/4 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hb) (by norm_num)
  have hL : 1 ≤ levelTwoLog b := by
    unfold levelTwoLog
    have := Nat.cast_nonneg (α := ℝ) (Nat.log 2 b)
    nlinarith
  have hBL : 1 ≤ (b : ℝ)^(1/4 : ℝ) * levelTwoLog b :=
    hB.trans (le_mul_of_one_le_right (by positivity) hL)
  rw [emptyOneValidityCost,ite_eq_left hs']
  simp only [levelTwoScale,hx,Bool.false_eq_true,ite_false]
  apply mul_le_mul_of_nonneg_left _ hK
  apply hroot.trans
  have hh := mul_le_mul_of_nonneg_right hBL
    (Real.sqrt_nonneg ((carrierSize J S : ℝ)+liftVolume 2 J S x))
  simpa only [one_mul] using hh

/-- Explicit zero-source funding coefficient. The EMPTY load is paid once,
with no reciprocal good-mass factor and no additional power of b. -/
noncomputable def augmentedZeroFundingConstant (z a : ℕ) (K : ℝ) : ℝ :=
  augmentedChargeConstant z a 0 / (volumeZeroProgressConstant/2) + K

/-- The zero-source funding constant is nonnegative for nonnegative verifier loads. -/
theorem augmentedZeroFundingConstant_nonneg (z a : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ augmentedZeroFundingConstant z a K := by
  unfold augmentedZeroFundingConstant
  exact add_nonneg (div_nonneg (augmentedChargeConstant_nonneg z a (by norm_num))
    (by have := volumeZeroProgressConstant_pos; positivity)) hK

/-- Fully constructed zero-source funding for the actual augmented sampler.
The scale is exactly b^(1/4)(log₂b+1)^2√(k+U₂), with the same useful mass on
query work and the original EMPTY verifier. -/
theorem augmentedSampler_funded_zero {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (hden : CarrierDensity p.b p.J p.S)
    (hC : p.C = 64) (z : ℕ) (hz : 8 ≤ z) (ha : 0 < p.a)
    (he : p.e = Nat.log 2 p.b + z) (hk : 0 < p.k) {K : ℝ} (hK : 0 ≤ K)
    (M : ℕ) (x : M2Word n) (hs : CarrierBase.localResetCount x p.J p.S = 0) :
    preparationCharge (augmentedSampler p hJ 1024) x (finalValidityCost K p.b p.J p.S x) ≤
      prepEventMass (augmentedSampler p hJ 1024) x
        (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) *
      augmentedZeroFundingConstant z p.a K * levelTwoScale p.b p.J p.S x *
        countEnvelope (1/8) (liftCount 1 p.J p.S x) := by
  let P := augmentedSampler p hJ 1024
  let g := prepEventMass P x
    (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o)
  have hg0 : 0 ≤ g := (prepEventMass_bounds _ _ _).1
  have hx := eventPredicate_two_false_source_zero p.J p.S x hs
  have hs' : liftCount 1 p.J p.S x = 0 := by simpa only [liftCount,eventCount_one] using hs
  have hwork := augmentedSampler_zero_work p hJ hden hC z ha he hk x hs
  have hraw : preparationCharge P x (finalValidityCost 0 p.b p.J p.S x) ≤
      augmentedChargeConstant z p.a 0 * (p.b : ℝ)^(1/4 : ℝ) *
        Real.sqrt p.k * levelTwoLog p.b := by
    convert hwork using 1 <;> ring
  have hg : volumeZeroProgressConstant/2 * Real.sqrt p.k /
      Real.sqrt ((p.k : ℝ)+liftVolume 2 p.J p.S x) ≤ g := by
    simpa only [Nat.cast_add] using augmentedSampler_progress_probability_zero (M := M)
      p hJ 1024 ha (by omega) (by omega) hk x hs
  have hf := volume_good_funds (augmentedChargeConstant_nonneg z p.a (by norm_num))
    (Real.rpow_nonneg (Nat.cast_nonneg p.b) (1/4 : ℝ))
    (sq_nonneg ((Nat.log 2 p.b : ℝ)+1))
    (show 0 < volumeZeroProgressConstant/2 by have := volumeZeroProgressConstant_pos; positivity)
    (show (0 : ℝ) < p.k by exact_mod_cast hk) (Nat.cast_nonneg _) hraw hg
  have hfund : preparationCharge P x (finalValidityCost 0 p.b p.J p.S x) ≤
      g * (augmentedChargeConstant z p.a 0 / (volumeZeroProgressConstant/2)) *
        levelTwoScale p.b p.J p.S x := by
    apply hf.trans_eq
    simp only [levelTwoScale,hx,Bool.false_eq_true,ite_false,Parameters.k,levelTwoLog]
    ring
  have hempty := mul_le_mul_of_nonneg_left
    (emptyOneValidityCost_le_levelTwoScale_zero p.b p.density.1 p.J p.S hK x hs) hg0
  rw [augmentedSampler_charge_zero_decomposition (M := M) p hJ 1024 K x hs]
  have h := add_le_add hfund hempty
  apply h.trans_eq
  rw [hs']
  simp only [countEnvelope,Nat.cast_zero,zero_add,Real.one_rpow,mul_one]
  unfold augmentedZeroFundingConstant
  ring

end MonoidProduct.FixedHeight.EligibleOneIsolation
