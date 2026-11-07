import MonoidProduct.Dyck.M2.StratifiedIsolationGeometry
import MonoidProduct.Dyck.M2.StratifiedPreparation

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual fresh-mask isolation and central-reset success probability -/
namespace MonoidProduct.M2
open MonoidProduct.Infix.CappedQueryStopped

/-- The actual isolation step samples its own fresh mask and invokes the concrete shrinking finder. -/
noncomputable def stratifiedIsolationFinder {k b : ℕ} (hb : 0 < b) (W t : ℕ) :
    Preparation (Fin (k * b)) LazyLetter (EligibleLabel (k * b)) :=
  stratifiedPreparation hb (fun σ => stratifiedEligibleFinder hb σ W t)

/-- Under central isolation and the public volume promise, every successful
finder output is globally central, independent of its internal witness-selection rule. -/
theorem stratifiedFinder_central_on_isolation {k b : ℕ} (hb : 0 < b)
    (σ : StratifiedMask k b) (W t : ℕ) (x : M2Word (k * b))
    (hiso : σ.IsolatesIn (physicalResetSites x) (centralPhysicalResetSites x))
    (hV : localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) ≤ W) :
    1 - finderError t ≤ prepEventMass (stratifiedEligibleFinder hb σ W t) x (CentralResetEvent x) := by
  have hr : 0 < localResetCount x (hostWindow (k * b)) (stratifiedPhysicalMask σ) := by
    obtain ⟨e, he, hi⟩ := hiso
    exact isolated_physical_reset_positive x σ e (centralPhysicalResetSites_subset x he) hi
  apply (stratifiedEligibleFinder_success hb σ W t x hr hV).trans
  unfold prepEventMass
  apply Finset.sum_le_sum
  intro p _
  by_cases hp : p.isPair = true ∧ p.LocalValid (hostWindow (k * b)) (stratifiedPhysicalMask σ) 0 x
  · have he := isolated_pair_central x σ hiso p hp.1 hp.2
    simp only [ite_eq_left hp, ite_eq_left he, le_refl]
  · rw [ite_eq_right hp]
    split_ifs
    · exact (stratifiedEligibleFinder hb σ W t).prob_nonneg x p
    · exact le_rfl

/-- Unconditional central success subtracts only the genuine volume mean and
finder error. In particular, runtime is never conditioned on successful isolation. -/
theorem stratifiedIsolationFinder_central_probability {k b : ℕ} (hb : 0 < b)
    {W : ℕ} (hW : 0 < W) (t : ℕ) (x : M2Word (k * b)) (c : ℝ)
    (hc : c ≤ (resetCount x : ℝ) / b) (hmu : (resetCount x : ℝ) / b ≤ 1 / 2) :
    c / 6 - (k : ℝ) / W - finderError t ≤
      prepEventMass (stratifiedIsolationFinder hb W t) x (CentralResetEvent x) := by
  classical
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have he0 : 0 ≤ finderError t := by unfold finderError; positivity
  have hiso := stratified_central_isolation hb (physicalResetSites x) (centralPhysicalResetSites x)
    (centralPhysicalResetSites_subset x)
    (by have := centralPhysicalResetSites_half x; omega) c
    (by simpa only [physicalResetSites_card] using hc)
    (by simpa only [physicalResetSites_card] using hmu)
  have hp := stratifiedAverage_mono (fun σ : StratifiedMask k b => show
      (if σ.IsolatesIn (physicalResetSites x) (centralPhysicalResetSites x) then (1 : ℝ) else 0) -
        (1 / (W : ℝ)) * (localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ) -
        finderError t ≤ prepEventMass (stratifiedEligibleFinder hb σ W t) x (CentralResetEvent x) from by
    have hv0 : 0 ≤ (1 / (W : ℝ)) *
        (localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ) := by positivity
    have hp0 := (prepEventMass_bounds (stratifiedEligibleFinder hb σ W t) x (CentralResetEvent x)).1
    by_cases hi : σ.IsolatesIn (physicalResetSites x) (centralPhysicalResetSites x)
    · rw [ite_eq_left hi]
      by_cases hv : localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) ≤ W
      · have h := stratifiedFinder_central_on_isolation hb σ W t x hi hv
        linarith
      · have hWr : (W : ℝ) ≤
            localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) := by
          exact_mod_cast (le_of_lt (Nat.lt_of_not_ge hv))
        have hdiv : (1 : ℝ) ≤ (1 / (W : ℝ)) *
            (localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ) := by
          simpa only [one_div_mul_eq_div] using (one_le_div hW0).mpr hWr
        linarith
    · rw [ite_eq_right hi]
      linarith)
  rw [stratifiedAverage_sub, stratifiedAverage_sub, stratifiedAverage_mul,
    stratifiedAverage_const hb] at hp
  have hvol := mul_le_mul_of_nonneg_left (stratifiedPhysicalVolume_average hb x)
    (show 0 ≤ 1 / (W : ℝ) by positivity)
  change (1 / (W : ℝ)) * stratifiedAverage (fun σ : StratifiedMask k b =>
    (localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ)) ≤ _ at hvol
  rw [stratifiedIsolationFinder, stratifiedPreparation_event]
  have hdiv : (1 / (W : ℝ)) * k = (k : ℝ) / W := by ring
  rw [hdiv] at hvol
  linarith

/-- Explicit constants leave a fixed positive central-reset probability whenever
isolation density lies in the range supplied by the scale estimator. -/
theorem stratifiedIsolationFinder_central_constant {k b : ℕ} (hk : 0 < k) (hb : 0 < b)
    (x : M2Word (k * b))
    (hlo : (1 / 262144 : ℝ) ≤ (resetCount x : ℝ) / b)
    (hhi : (resetCount x : ℝ) / b ≤ 1 / 2) :
    (1 / 4000000 : ℝ) ≤ prepEventMass
      (stratifiedIsolationFinder hb (1073741824 * k) 12) x (CentralResetEvent x) := by
  have h := stratifiedIsolationFinder_central_probability hb
    (show 0 < 1073741824 * k by omega) 12 x (1 / 262144) hlo hhi
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hdiv : (k : ℝ) / (1073741824 * k : ℕ) = 1 / 1073741824 := by
    push_cast
    field_simp
  rw [hdiv] at h
  norm_num [finderError] at h
  linarith

end MonoidProduct.M2
