import MonoidProduct.Dyck.M2.EligibleFinderCorrect
import MonoidProduct.Dyck.M2.StratifiedDensity
import MonoidProduct.Dyck.M2.EligibleProbabilityTools

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Concrete stratified eligible-reset finder and promised success -/
namespace MonoidProduct.M2
open MonoidProduct.Infix.CappedQueryStopped

/-- Every stratified mask has the deterministic constant-size small-window property. -/
theorem stratifiedPhysicalMask_sparsity {k b : ℕ} (hb : 0 < b) (σ : StratifiedMask k b) :
    FinderSparsity b (hostWindow (k * b)) (stratifiedPhysicalMask σ) :=
  fun H _ hlen => stratified_local_count_small hb σ H hlen

/-- The actual shrinking finder for a fresh public stratified mask; `t` is its
public initial amplification depth and `W` its fixed negative-volume promise. -/
noncomputable def stratifiedEligibleFinder {k b : ℕ} (hb : 0 < b)
    (σ : StratifiedMask k b) (W t : ℕ) :
    Preparation (Fin (k * b)) LazyLetter (EligibleLabel (k * b)) :=
  eligibleFinder b W (k * b) (stratifiedPhysicalMask σ) (stratifiedPhysicalMask_density hb σ) t

/-- On a positive mask whose host volume is within the public cap, the concrete
finite finder returns an exactly valid eligible signed reset with probability `1-4⁻ᵗ`. -/
theorem stratifiedEligibleFinder_success {k b : ℕ} (hb : 0 < b)
    (σ : StratifiedMask k b) (W t : ℕ) (x : M2Word (k * b))
    (hr : 0 < localResetCount x (hostWindow (k * b)) (stratifiedPhysicalMask σ))
    (hV : localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) ≤ W) :
    1 - finderError t ≤ prepEventMass (stratifiedEligibleFinder hb σ W t) x
      (fun p => p.isPair = true ∧ p.LocalValid (hostWindow (k * b)) (stratifiedPhysicalMask σ) 0 x) := by
  let hD := stratifiedPhysicalMask_density hb σ
  have hc := eligibleFinder_correct b W (k * b) (stratifiedPhysicalMask σ) hD
    (stratifiedPhysicalMask_sparsity hb σ) t x hV
  have hv := eligibleFinderSpec_valid b 0 (k * b) (stratifiedPhysicalMask σ) hD x hr
  exact hc.trans (prepEventMass_ge_label _ _ _ _ hv)

/-- A fixed initial depth gives a concrete fifteen-sixteenths witness guarantee. -/
theorem stratifiedEligibleFinder_success_fifteen_sixteenths {k b : ℕ} (hb : 0 < b)
    (σ : StratifiedMask k b) (W : ℕ) (x : M2Word (k * b))
    (hr : 0 < localResetCount x (hostWindow (k * b)) (stratifiedPhysicalMask σ))
    (hV : localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) ≤ W) :
    (15 / 16 : ℝ) ≤ prepEventMass (stratifiedEligibleFinder hb σ W 2) x
      (fun p => p.isPair = true ∧ p.LocalValid (hostWindow (k * b)) (stratifiedPhysicalMask σ) 0 x) := by
  have h := stratifiedEligibleFinder_success hb σ W 2 x hr hV
  norm_num [finderError] at h
  exact h

end MonoidProduct.M2
