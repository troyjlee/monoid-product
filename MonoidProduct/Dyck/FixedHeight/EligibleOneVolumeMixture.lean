import MonoidProduct.Dyck.FixedHeight.DyadicVolumeBudget
import MonoidProduct.Dyck.FixedHeight.EligibleOneSamplerProbabilityProgress

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # One actual level-two source sampler with public volume guesses

Every branch uses the same original carrier, eligibility, physical query oracle,
and final labels. An adequate budget is selected only in the proof of progress.
-/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open CarrierBase MonoidProduct.M2 CarrierDetectorStage
open MonoidProduct.Infix.CappedQueryStopped

/-- Change only the public volume allowance. No input event count is supplied. -/
def volumeParameters {n : ℕ} (p : Parameters n) (j : ℕ) : Parameters n :=
  { p with W := 2 ^ j * p.k }

/-- The public finite mixture of all dyadic volume guesses. -/
noncomputable def volumeSampler {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (D : ℕ) : Preparation (Fin n) LazyLetter (EligibleLiftOutput n) :=
  volumeMixture volumeBudgetRatio volumeBudgetRatio_mem.1.le (volumeBudgetDepth p.b)
    (fun j => sampler (volumeParameters p j.val) hJ D)

/-- One fixed strictly positive progress constant for all public carriers. -/
noncomputable def volumeProgressConstant : ℝ := (1 - volumeBudgetRatio) / 20000000

/-- The adequate-budget progress coefficient is strictly positive. -/
theorem volumeProgressConstant_pos : 0 < volumeProgressConstant := by
  have h := volumeBudgetRatio_mem.2
  unfold volumeProgressConstant
  positivity

/-- The actual mixture has the inputwise adequate-volume progress mass,
without a global input promise and including every off-promise branch. -/
theorem volumeSampler_progress_probability {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (hD : CarrierDensity p.b p.J p.S)
    {D : ℕ} (hcap : 1024 ≤ D) (ha : 0 < p.a) (hC : 64 ≤ p.C)
    (he : 8 ≤ p.e) (M : ℕ) (hM : 4 ≤ M) (x : M2Word n)
    (hm : 0 < CarrierBase.localResetCount x p.J p.S) :
    volumeProgressConstant * Real.sqrt p.k /
        Real.sqrt (p.k + lowerEventVolume (extendWord x) p.J p.S.starts 2 : ℕ) ≤
      prepEventMass (volumeSampler p hJ D) x
        (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) := by
  have hk : 0 < p.k := lt_of_lt_of_le hm
    (CarrierBase.localResetCount_le_carrierSize x p.J p.S)
  obtain ⟨j, hadequate, hmoderate⟩ := exists_adequate_volume_budget hk
    (volumeBudgetDepth_covers p hk x)
  have hgood := sampler_progress_probability (volumeParameters p j.val) hJ hD
    hcap ha hC he M hM x hm hadequate
  have hweight := adequate_volume_budget_weight hk j hmoderate
  have hmass := mixture_event_ge
    (budgetWeight volumeBudgetRatio (volumeBudgetDepth p.b))
    (budgetWeight_nonneg volumeBudgetRatio_mem.1.le _)
    (budgetWeight_sum volumeBudgetRatio_mem.1.le _)
    (fun i => sampler (volumeParameters p i.val) hJ D) x
    (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) j
  have hw := budgetWeight_nonneg volumeBudgetRatio_mem.1.le (volumeBudgetDepth p.b) j
  have hh := mul_le_mul hweight hgood (by norm_num : (0 : ℝ) ≤ 1 / 10000000) hw
  apply le_trans _ hmass
  convert hh using 1
  · unfold volumeProgressConstant
    ring
  · rfl

/-- Positive source count gives strictly positive actual useful-output mass. -/
theorem volumeSampler_progress_pos {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (hD : CarrierDensity p.b p.J p.S)
    {D : ℕ} (hcap : 1024 ≤ D) (ha : 0 < p.a) (hC : 64 ≤ p.C)
    (he : 8 ≤ p.e) (M : ℕ) (hM : 4 ≤ M) (x : M2Word n)
    (hm : 0 < CarrierBase.localResetCount x p.J p.S) :
    0 < prepEventMass (volumeSampler p hJ D) x
      (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) := by
  have hk : 0 < p.k := lt_of_lt_of_le hm
    (CarrierBase.localResetCount_le_carrierSize x p.J p.S)
  apply lt_of_lt_of_le _ (volumeSampler_progress_probability p hJ hD hcap ha hC he M hM x hm)
  have hc := volumeProgressConstant_pos
  have hkr : (0 : ℝ) < p.k := by exact_mod_cast hk
  have hvr : (0 : ℝ) < (p.k + lowerEventVolume (extendWord x) p.J p.S.starts 2 : ℕ) := by
    exact_mod_cast (show 0 < p.k + lowerEventVolume (extendWord x) p.J p.S.starts 2 by omega)
  positivity

end MonoidProduct.FixedHeight.EligibleOneIsolation
