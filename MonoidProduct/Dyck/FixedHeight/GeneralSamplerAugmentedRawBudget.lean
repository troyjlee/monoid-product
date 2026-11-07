import MonoidProduct.Dyck.FixedHeight.GeneralSamplerAugmentedLaws
import MonoidProduct.Dyck.FixedHeight.GeneralEligibleLiftFactory
import MonoidProduct.Dyck.FixedHeight.VolumeFunding

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Scheduled funding for the actual augmented physical preparation

This file performs scalar funding only. Actual charge estimates are supplied
by the subsequent per-volume integration, and actual success is already proved.
-/
namespace MonoidProduct.FixedHeight.GeneralAugmented
open MonoidProduct.M2 CarrierBase GeneralSamplerStage
open MonoidProduct.Infix.CappedQueryStopped

/-- The dense branch balances exactly the next negative volume exponent. -/
noncomputable def rawAlpha (q : ℕ) : ℝ := 1/2-heightTheta (q+1)

theorem rawAlpha_pos (q : ℕ) : 0 < rawAlpha q := by
  unfold rawAlpha
  linarith [heightTheta_lt_half (q+1)]

/-- One numerical coefficient funds both outcomes using the same useful mass. -/
noncomputable def rawFundingCoefficient (C : ℝ) : ℝ :=
  max (C/((1-GeneralMixture.ratio)/40000000)) (20000000*C)

theorem rawFundingCoefficient_nonneg {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ rawFundingCoefficient C := by
  apply le_trans _ (le_max_right _ _)
  positivity

/-- Exact scheduled inputwise scale, independent of the leading coefficient. -/
noncomputable def rawScale {n : ℕ} (q b : ℕ) (J : Window) (S : PublicMask) (x : M2Word n) : ℝ :=
  if eventPredicate (q+1) J S x then
    heightPositive 1 (q+1) b*Real.sqrt ((b:ℝ)*carrierSize J S)
  else heightNegative 1 (q+1) b*Real.sqrt ((carrierSize J S:ℝ)+liftVolume (q+1) J S x)

theorem rawScale_nonneg {n : ℕ} (q b : ℕ) (J : Window) (S : PublicMask) (x : M2Word n) :
    0 ≤ rawScale q b J S x := by
  unfold rawScale
  split_ifs <;> positivity [heightPositive_pos (by norm_num : (0:ℝ)<1) (q+1) b,
    heightNegative_pos (by norm_num : (0:ℝ)<1) (q+1) b]

/-- Both actual good-mass estimates fund a common normalized raw work profile.
Only the charge inequality is a premise; success is that of the real sampler. -/
theorem raw_funding {q G Δ n : ℕ}
    (A : DetectorFamily q (4*G) (Δ+2)) (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (J : Window) (S : PublicMask) (b : ℕ) (hG : 1 ≤ G) (hΔ : 1 ≤ Δ)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : GeneralCarrier G Δ b J S)
    (hk : 0 < carrierSize J S) (x : M2Word n) (V : EligibleLiftOutput n → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hcharge : preparationCharge
      (sampler A B F J S b hG hΔ hJ hhi hD (1/2) (rawAlpha q) (by norm_num) (by norm_num) (rawAlpha_pos q).le) x V ≤
      C*(b:ℝ)^heightTheta (q+1)*Real.sqrt (carrierSize J S)*
        (heightLog b^heightLogDegree (q+1)*countEnvelope (heightDelta (q+1)) (liftCount q J S x))) :
    preparationCharge
      (sampler A B F J S b hG hΔ hJ hhi hD (1/2) (rawAlpha q) (by norm_num) (by norm_num) (rawAlpha_pos q).le) x V ≤
      prepEventMass
        (sampler A B F J S b hG hΔ hJ hhi hD (1/2) (rawAlpha q) (by norm_num) (by norm_num) (rawAlpha_pos q).le) x
        (fun o => o.Valid q J S x ∧ EligibleLiftProgress q 4 J S x o)*
      rawFundingCoefficient C*rawScale q b J S x*countEnvelope (heightDelta (q+1)) (liftCount q J S x) := by
  let P := sampler A B F J S b hG hΔ hJ hhi hD (1/2) (rawAlpha q) (by norm_num) (by norm_num) (rawAlpha_pos q).le
  let g := prepEventMass P x (fun o => o.Valid q J S x ∧ EligibleLiftProgress q 4 J S x o)
  let Z := heightLog b^heightLogDegree (q+1)*countEnvelope (heightDelta (q+1)) (liftCount q J S x)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity [heightLog_one_le b, countEnvelope_pos (heightDelta (q+1)) (liftCount q J S x)]
  have hg := sampler_good_all A B F J S b hG hΔ hJ hhi hD (1/2) (rawAlpha q)
    (by norm_num) (by norm_num) (rawAlpha_pos q).le (M:=4) (by decide) hk x
  have hg0 : 0 ≤ g := (prepEventMass_bounds _ _ _).1
  have hb : (0:ℝ) < b := by exact_mod_cast hD.scale_pos
  have hk0 : (0:ℝ) < carrierSize J S := by exact_mod_cast hk
  have hc : 0 < (1-GeneralMixture.ratio)/40000000 := by linarith [GeneralMixture.ratio_mem.2]
  have hroot : Real.sqrt (carrierSize J S:ℝ) ≤ finderRoot (carrierSize J S) ((carrierSize J S:ℝ)+liftVolume (q+1) J S x) := by
    have hh := finderRoot_mono hk0.le hk0.le (le_refl (carrierSize J S:ℝ))
      (show (carrierSize J S:ℝ) ≤ carrierSize J S+liftVolume (q+1) J S x by exact le_add_of_nonneg_right (Nat.cast_nonneg _))
    simpa [finderRoot, ← pow_two, Real.sqrt_sq hk0.le] using hh
  have hd := hcharge.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hroot (mul_nonneg hC (Real.rpow_nonneg hb.le _))) hZ)
  have hn := GeneralMixture.quarter_good_funds
    (C:=C*(b:ℝ)^heightTheta (q+1)*Z) (by positivity) hc hk0
    (Nat.cast_nonneg (liftVolume (q+1) J S x))
    (by convert hd using 1 <;> dsimp [Z] <;> ring)
    (by simpa only [Nat.cast_add] using hg.1)
  have hp := dense_good_funds_root hC hZ (by norm_num : (0:ℝ)<1/20000000) hb hk0.le
    (show rawAlpha q+heightTheta (q+1)=1/2 by unfold rawAlpha; ring)
    hcharge (by convert hg.2 using 1 <;> norm_num)
  have hneg := le_max_left (C/((1-GeneralMixture.ratio)/40000000)) (20000000*C)
  have hpos := le_max_right (C/((1-GeneralMixture.ratio)/40000000)) (20000000*C)
  change preparationCharge P x V ≤ g*rawFundingCoefficient C*rawScale q b J S x*_
  unfold rawScale
  split_ifs
  · have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpos
      (show 0 ≤ Real.sqrt ((b:ℝ)*carrierSize J S)*Z by positivity)) hg0
    apply hp.trans
    convert hh using 1 <;> simp only [rawFundingCoefficient, heightPositive, one_mul, Z] <;> ring
  · have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hneg
      (show 0 ≤ (b:ℝ)^heightTheta (q+1)*Real.sqrt ((carrierSize J S:ℝ)+liftVolume (q+1) J S x)*Z by positivity)) hg0
    apply hn.trans
    convert hh using 1 <;> simp only [rawFundingCoefficient, heightNegative, one_mul, heightScale_eq hD.scale_pos, Z] <;> ring

end MonoidProduct.FixedHeight.GeneralAugmented
