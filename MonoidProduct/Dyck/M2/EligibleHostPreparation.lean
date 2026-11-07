import MonoidProduct.Dyck.M2.EligibleSeparatorBudget
import MonoidProduct.Dyck.M2.EligibleLowSuccess
import MonoidProduct.Dyck.M2.EligibleHighProgress

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Concrete purified eligible-separator data on a full physical host

Every local operational obligation is discharged for the actual finite
preparation. Purification removes erroneous labels exactly and retains the
original valid-output distribution conditioned on validity.
-/
namespace MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix Purification
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open scoped Matrix Classical

/-- Constant valid probability of the actual host separator, on all inputs. -/
theorem eligibleSeparator_success {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (he : StrictMono e) (x : M2Word n) :
    (1 / 4 : ℝ) ≤ prepEventMass (eligibleSeparator hk e) x
      (fun p => p.Valid (listMask e) 128 x) := by
  by_cases hs : activeListCount e x < 128
  · have h := eligibleSeparator_success_small hk e he.injective x hs
    linarith
  · apply (eligibleSeparator_host_progress hk e he x (by omega)).trans
    apply Finset.sum_le_sum
    intro p _
    by_cases hv : p.Valid (listMask e) 128 x <;>
      by_cases hg : EligibleProgress (hostWindow n) (listMask e) x p <;>
      simp only [hv, hg, true_and, false_and, ite_true, ite_false]
    all_goals first | exact le_rfl | exact (eligibleSeparator hk e).prob_nonneg x p

/-- The complete concrete host Gram data needed by the asymmetric eligible
recursion, with no local preparation or validity assumptions left. -/
theorem exists_eligibleHostGramData {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (he : StrictMono e) :
    Nonempty (EligibleSeparatorGramData n (hostWindow n) (listMask e) 128
      8000000000000 (1 / 4)) := by
  let P := eligibleSeparator hk e
  let v : EligibleLabel n → M2Word n → Bool := fun p x => decide (p.Valid (listMask e) 128 x)
  choose V hV hVR hVS using fun p => exists_eligibleValidityGram hk e he.injective p
  have hdata := P.gram_data
  have hnorm := hdata.2.2.1
  have hvdiag (x : M2Word n) : labelGram P.labelKernel v true x x =
      prepEventMass P x (fun p => p.Valid (listMask e) 128 x) := by
    simp only [labelGram, Matrix.sum_apply, restrictKernel, Matrix.of_apply,
      and_self, v, decide_eq_true_eq, Preparation.labelKernel_diag, prepEventMass]
  have hsuccess (x : M2Word n) : (1 / 4 : ℝ) ≤ labelGram P.labelKernel v true x x := by
    rw [hvdiag]
    exact eligibleSeparator_success hk e he x
  have hbad (x : M2Word n) : labelGram P.labelKernel v false x x < 1 := by
    have hh := labelGram_diag_add P.labelKernel v x
    rw [hnorm x] at hh
    linarith [hsuccess x]
  obtain ⟨_, hunit, H, hH, hHR, hHS⟩ := purify_labels id v
    hdata.1 hdata.2.1 hV (by norm_num : (0 : ℝ) < 1 / 4) hnorm hsuccess
    hdata.2.2.2.1 hdata.2.2.2.2 hVR (fun p b x => hVS p b x)
  refine ⟨{
    mass := purifiedLabel P.labelKernel v
    prep := H
    mass_psd := purifiedLabel_posSemidef hdata.2.1 v hbad
    prep_psd := hH
    normalized := ?_
    supported := ?_
    prep_factor := ?_
    prep_load := ?_
    no_small_split := ?_
    progress := ?_
  }⟩
  · intro x
    have hh := congrFun₂ (sum_purifiedLabel P.labelKernel v) x x
    simpa only [Matrix.sum_apply, hunit x] using hh
  · intro p x y hne
    constructor
    · apply (EligibleLabel.valid_iff_local_host _ _ _ _).mp
      by_contra hx
      apply hne
      exact purifiedLabel_invalid P.labelKernel v p x y (by simp [v, hx])
    · apply (EligibleLabel.valid_iff_local_host _ _ _ _).mp
      by_contra hy
      apply hne
      simp [purifiedLabel, restrictKernel, Matrix.hadamard_apply, v, hy]
  · intro x y
    rw [hHR]
    have hh := congrFun₂ (sum_purifiedLabel P.labelKernel v) x y
    simpa only [Matrix.sum_apply] using congrArg (fun z : ℝ => 1 - z) hh.symm
  · intro side x
    apply (hHS side x).trans
    simp only [P.labelKernel_diag]
    have hb := eligibleSeparator_budget hk e x
    rw [activeListCount_eq_geometry e he.injective, activeListVolume_eq_geometry e he.injective] at hb
    rw [listMask_size e he.injective]
    change (2 * P.cost x + ∑ p, P.prob x p * eligibleValidityCost e x p) / (1 / 4) ≤ _
    change 2 * P.cost x + ∑ p, P.prob x p * eligibleValidityCost e x p ≤ _ at hb
    dsimp only [localVolume, localActiveCount]
    linarith
  · intro x hx i j
    have hs : activeListCount e x < 128 := by
      rw [activeListCount_eq_geometry e he.injective]
      exact hx
    rw [purifiedLabel_diag P.labelKernel v hnorm]
    simp only [P.labelKernel_diag, P, eligibleSeparator_no_small_split hk e x hs i j,
      zero_div, ite_self]
  · intro x hx
    have hs : 128 ≤ activeListCount e x := by
      rw [activeListCount_eq_geometry e he.injective]
      exact hx
    apply (eligibleSeparator_host_progress hk e he x hs).trans
    apply Finset.sum_le_sum
    intro p _
    rw [purifiedLabel_diag P.labelKernel v hnorm, hvdiag]
    simp only [P.labelKernel_diag]
    by_cases hv : p.Valid (listMask e) 128 x <;>
      by_cases hp : EligibleProgress (hostWindow n) (listMask e) x p
    · simp only [hv, hp, true_and, ite_true, v, decide_true]
      have hden : 0 < prepEventMass P x (fun p => p.Valid (listMask e) 128 x) := by
        have h := eligibleSeparator_success hk e he x
        change (1 / 4 : ℝ) ≤ prepEventMass P x _ at h
        linarith
      have hle := (prepEventMass_bounds P x (fun p => p.Valid (listMask e) 128 x)).2
      apply (le_div_iff₀ hden).mpr
      exact (mul_le_mul_of_nonneg_left hle (P.prob_nonneg x p)).trans_eq (mul_one _)
    · simp [hp]
    · simp [hv, hp, v]
    · simp [hp]

end MonoidProduct.M2
