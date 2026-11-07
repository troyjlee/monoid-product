import MonoidProduct.Dyck.FixedHeight.GeneralSamplerAugmentedFunding

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact laws and unconditional valid mass of the configured actual sampler -/
namespace MonoidProduct.FixedHeight.GeneralAugmented
open MonoidProduct.M2 CarrierBase GeneralSamplerStage
open MonoidProduct.Infix.CappedQueryStopped

variable {q G Δ n M : ℕ}
variable (A : DetectorFamily q (4*G) (Δ+2))
  (B : ∀ r, r ≤ q → NativeBlockFamily r)
  (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
  (J : Window) (S : PublicMask) (b : ℕ) (hG : 1 ≤ G) (hΔ : 1 ≤ Δ)
  (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : GeneralCarrier G Δ b J S)
  (c α : ℝ) (hc : 0 < c) (hc1 : c ≤ 1/2) (hα : 0 ≤ α)

/-- The actual sampler's raw charge averages every sparse and dense history,
using one original final verifier, including every false EMPTY output. -/
theorem sampler_charge_exact (x : M2Word n) (V : EligibleLiftOutput n → ℝ) :
    preparationCharge (sampler A B F J S b hG hΔ hJ hhi hD c α hc hc1 hα) x V =
      (1-GeneralDense.probability c α b)*
        (∑ j : Fin (GeneralMixture.budgetDepth q G b+1),
          budgetWeight GeneralMixture.ratio (GeneralMixture.budgetDepth q G b) j*
          preparationCharge (branch A B F J S b b (2^j.val*carrierSize J S) hJ hhi hD) x V)+
      GeneralDense.probability c α b*preparationCharge (dense A B F J S b hG hΔ hJ hhi) x V := by
  rw [sampler, GeneralDense.augmented_charge, sparse, GeneralMixture.sampler_charge]

/-- Every actual per-W EMPTY outcome has exactly the original initial-NO law;
no isolation, crossing, or successor error can invent an additional EMPTY. -/
theorem branch_empty_exact (precision W : ℕ) (x : M2Word n) :
    (branch A B F J S b precision W hJ hhi hD).prob x .empty =
      (boundedScalePreparation A (parameters J S b precision W hhi hD) 1024).prob x 0 :=
  GeneralFinish.sampler_empty_probability A B F _ _ _ _

/-- The actual augmented preparation has an unconditional explicit valid-mass
lower bound even when the source count is zero. -/
theorem sampler_valid_mass (hM : 4 ≤ M) (hk : 0 < carrierSize J S) (x : M2Word n) :
    (c/10000000)*(b:ℝ)^(-α) ≤
      prepEventMass (sampler A B F J S b hG hΔ hJ hhi hD c α hc hc1 hα) x
        (fun o => o.Valid q J S x) := by
  apply (sampler_good_all A B F J S b hG hΔ hJ hhi hD c α hc hc1 hα hM hk x).2.trans
  apply prepEventMass_mono
  exact fun _ h => h.1

/-- Positive raw valid mass is proved from the actual dense branch, not an
independent progress or verification oracle assumption. -/
theorem sampler_valid_pos (hk : 0 < carrierSize J S) (x : M2Word n) :
    0 < prepEventMass (sampler A B F J S b hG hΔ hJ hhi hD c α hc hc1 hα) x
      (fun o => o.Valid q J S x) := by
  have h := sampler_valid_mass (M:=4) A B F J S b hG hΔ hJ hhi hD c α hc hc1 hα
    (by decide) hk x
  have hb : (0:ℝ) < b := by exact_mod_cast hD.scale_pos
  exact lt_of_lt_of_le (by positivity) h

end MonoidProduct.FixedHeight.GeneralAugmented
