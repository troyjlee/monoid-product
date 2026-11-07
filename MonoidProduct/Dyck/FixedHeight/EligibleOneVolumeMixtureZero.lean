import MonoidProduct.Dyck.FixedHeight.EligibleOneVolumeMixtureCharge
import MonoidProduct.Dyck.FixedHeight.EligibleOneSamplerChargeZero

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Zero-source useful mass and exact EMPTY charge of the actual volume mixture -/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open CarrierBase MonoidProduct.M2 CarrierDetectorStage
open MonoidProduct.Infix.CappedQueryStopped

/-- Half-probability terminal success in the adequate branch gives this fixed
square-root volume coefficient on zero-source inputs. -/
noncomputable def volumeZeroProgressConstant : ℝ := (1-volumeBudgetRatio)/4

/-- The zero-source adequate-budget coefficient is strictly positive. -/
theorem volumeZeroProgressConstant_pos : 0 < volumeZeroProgressConstant := by
  have := volumeBudgetRatio_mem.2
  unfold volumeZeroProgressConstant
  positivity

/-- One actual adequate volume branch supplies at least half true EMPTY mass.
All off-promise branches remain part of the same finite preparation. -/
theorem volumeSampler_progress_probability_zero {n M : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (ha : 0 < p.a) (hC : 64 ≤ p.C)
    (he : 8 ≤ p.e) (hk : 0 < p.k) (x : M2Word n)
    (hs : CarrierBase.localResetCount x p.J p.S = 0) :
    volumeZeroProgressConstant * Real.sqrt p.k /
        Real.sqrt (p.k + lowerEventVolume (extendWord x) p.J p.S.starts 2 : ℕ) ≤
      prepEventMass (volumeSampler p hJ D) x
        (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) := by
  obtain ⟨j,hadequate,hmoderate⟩ := exists_adequate_volume_budget hk
    (volumeBudgetDepth_covers p hk x)
  have hgood := sampler_progress_probability_zero (M := M) (volumeParameters p j.val)
    hJ D ha hC he hk x hs hadequate
  have hweight := adequate_volume_budget_weight hk j hmoderate
  have hmass := mixture_event_ge
    (budgetWeight volumeBudgetRatio (volumeBudgetDepth p.b))
    (budgetWeight_nonneg volumeBudgetRatio_mem.1.le _)
    (budgetWeight_sum volumeBudgetRatio_mem.1.le _)
    (fun i => sampler (volumeParameters p i.val) hJ D) x
    (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) j
  have hw := budgetWeight_nonneg volumeBudgetRatio_mem.1.le (volumeBudgetDepth p.b) j
  have hh := mul_le_mul hweight hgood (by norm_num : (0 : ℝ) ≤ 1/2) hw
  apply le_trans _ hmass
  convert hh using 1
  · unfold volumeZeroProgressConstant
    ring
  · rfl

/-- On a zero-source input the volume mixture's useful mass is exactly its
EMPTY probability. This is the same mass used to weight its final verifier. -/
theorem volumeSampler_good_mass_zero {n M : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (x : M2Word n)
    (hs : CarrierBase.localResetCount x p.J p.S = 0) :
    prepEventMass (volumeSampler p hJ D) x
      (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) =
      (volumeSampler p hJ D).prob x .empty :=
  prepEventMass_good_source_zero p.J p.S _ x
    (by simpa only [liftCount,eventCount_one] using hs)

/-- Exact raw-charge decomposition retains the actual same useful mass in front
of the original EMPTY verifier, rather than an unrelated probability bound. -/
theorem volumeSampler_charge_zero_decomposition {n M : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (K : ℝ) (x : M2Word n)
    (hs : CarrierBase.localResetCount x p.J p.S = 0) :
    preparationCharge (volumeSampler p hJ D) x (finalValidityCost K p.b p.J p.S x) =
      preparationCharge (volumeSampler p hJ D) x (finalValidityCost 0 p.b p.J p.S x) +
      prepEventMass (volumeSampler p hJ D) x
        (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) *
          emptyOneValidityCost K p.b p.J p.S x := by
  rw [volumeSampler_good_mass_zero p hJ D x hs]
  exact preparationCharge_original_empty _ x p.J p.b p.b p.S p.S K

end MonoidProduct.FixedHeight.EligibleOneIsolation
