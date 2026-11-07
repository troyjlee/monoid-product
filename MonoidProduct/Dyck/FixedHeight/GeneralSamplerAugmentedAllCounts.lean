import MonoidProduct.Dyck.FixedHeight.GeneralSamplerAugmented
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerFinishAllCounts

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual augmented good mass on every source count, including EMPTY -/
namespace MonoidProduct.FixedHeight.GeneralAugmented
open MonoidProduct.M2 CarrierBase GeneralSamplerStage
open MonoidProduct.Infix.CappedQueryStopped

/-- Every configured actual branch has constant useful mass on its volume promise,
including zero-source inputs through its original initial EMPTY branch. -/
theorem branch_good_all {q G Δ n M : ℕ}
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (J : Window) (S : PublicMask) (b precision W : ℕ) (hJ : J.lo ≤ J.hi)
    (hhi : J.hi ≤ n) (hD : GeneralCarrier G Δ b J S) (hM : 4 ≤ M)
    (hkW : 0 < carrierSize J S+W) (x : M2Word n) (hV : liftVolume (q+1) J S x ≤ W) :
    (1/10000000:ℝ) ≤ prepEventMass (branch A B F J S b precision W hJ hhi hD) x
      (fun o => o.Valid q J S x ∧ EligibleLiftProgress q M J S x o) :=
  GeneralFinish.sampler_progress_all_counts A B F (parameters J S b precision W hhi hD) hJ (by decide)
    (by norm_num [parameters]) (by norm_num [parameters])
    (by dsimp [parameters, samplerAccuracy]; omega) hkW M hM x hV

/-- Dense adequate-volume useful mass is unconditional on every nonempty host. -/
theorem dense_good_all {q G Δ n M : ℕ}
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (J : Window) (S : PublicMask) (precision : ℕ) (hG : 1 ≤ G) (hΔ : 1 ≤ Δ)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hM : 4 ≤ M)
    (hL : 0 < J.length) (x : M2Word n) :
    (1/10000000:ℝ) ≤ prepEventMass (dense A B F J S precision hG hΔ hJ hhi) x
      (fun o => o.Valid q J S x ∧ EligibleLiftProgress q M J S x o) := by
  have hk : 0 < carrierSize J (GeneralDense.mask J S)+GeneralMixture.volumeFactor q*J.length := by
    rw [GeneralDense.carrierSize_mask S ⟨le_rfl,le_rfl⟩]
    omega
  have hh := branch_good_all A B F J (GeneralDense.mask J S) 1 precision
    (GeneralMixture.volumeFactor q*J.length) hJ hhi ((GeneralDense.density J S).mono hG hΔ)
    hM hk x (GeneralMixture.volume_le_length q (extendWord x) J S.starts)
  simpa only [dense, GeneralDense.valid_original, GeneralDense.progress_original] using hh

/-- Both unconditional good-mass estimates belong to the same actual preparation.
A nonempty public carrier suffices; actual source count may be zero. -/
theorem sampler_good_all {q G Δ n M : ℕ}
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (J : Window) (S : PublicMask) (b : ℕ) (hG : 1 ≤ G) (hΔ : 1 ≤ Δ)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : GeneralCarrier G Δ b J S)
    (c α : ℝ) (hc : 0 < c) (hc1 : c ≤ 1/2) (hα : 0 ≤ α) (hM : 4 ≤ M)
    (hk : 0 < carrierSize J S) (x : M2Word n) :
    let g := prepEventMass (sampler A B F J S b hG hΔ hJ hhi hD c α hc hc1 hα) x
      (fun o => o.Valid q J S x ∧ EligibleLiftProgress q M J S x o)
    ((1-GeneralMixture.ratio)/40000000)*finderRoot (carrierSize J S) 1/
      finderRoot (carrierSize J S+liftVolume (q+1) J S x:ℕ) 1 ≤ g ∧
    (c/10000000)*(b:ℝ)^(-α) ≤ g := by
  let E := fun o => o.Valid q J S x ∧ EligibleLiftProgress q M J S x o
  have hs := GeneralMixture.sampler_good_physical J S hD hk
    (fun W => branch A B F J S b b W hJ hhi hD) x E (by norm_num : (0:ℝ) ≤ 1/10000000)
    (fun j hv => branch_good_all A B F J S b b _ hJ hhi hD hM (by omega) x hv)
  have hd := dense_good_all A B F J S b hG hΔ hJ hhi hM
    (hk.trans_le (carrierSize_le_length J S)) x
  have hh := GeneralDense.augmented_good hc hc1 hα (show (1:ℝ) ≤ b by exact_mod_cast hD.scale_pos)
    (sparse A B F J S b hJ hhi hD) (dense A B F J S b hG hΔ hJ hhi) x E hs hd
  dsimp only at hh ⊢
  constructor
  · convert hh.1 using 1 <;> first | rfl | ring | (simp only [sampler, sparse, E]; rfl)
  · convert hh.2 using 1 <;> first | rfl | ring | (simp only [sampler, sparse, E]; rfl)

/-- Actual useful mass is strictly positive on every input with nonempty public carrier. -/
theorem sampler_good_pos {q G Δ n M : ℕ}
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (J : Window) (S : PublicMask) (b : ℕ) (hG : 1 ≤ G) (hΔ : 1 ≤ Δ)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : GeneralCarrier G Δ b J S)
    (c α : ℝ) (hc : 0 < c) (hc1 : c ≤ 1/2) (hα : 0 ≤ α) (hM : 4 ≤ M)
    (hk : 0 < carrierSize J S) (x : M2Word n) :
    0 < prepEventMass (sampler A B F J S b hG hΔ hJ hhi hD c α hc hc1 hα) x
      (fun o => o.Valid q J S x ∧ EligibleLiftProgress q M J S x o) := by
  have hg := (sampler_good_all A B F J S b hG hΔ hJ hhi hD c α hc hc1 hα hM hk x).2
  have hb : (0:ℝ) < b := by exact_mod_cast hD.scale_pos
  exact lt_of_lt_of_le (by positivity) hg

end MonoidProduct.FixedHeight.GeneralAugmented
