import MonoidProduct.Dyck.FixedHeight.M3FinalSamplerCharge
import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderPhysicalCorrect
import MonoidProduct.Dyck.FixedHeight.EligibleTwoNative
import MonoidProduct.Dyck.M2.StratifiedPreparation

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual fresh physical hull stages in the final M₃ sampler

The continuation draws a fresh public physical mask and runs the constructed
arbitrary-carrier E₂ finder. Its seed and signed-hull history are retained.
This module claims exact mixture laws and conditional native finder accuracy,
not an unproved isolation probability or final progress bound.
-/
namespace MonoidProduct.FixedHeight
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.M2 CarrierThinning EligibleTwoPhysicalStage
attribute [local instance] Classical.decEq

/-- Public final-hull allowance includes both the selected carrier cap and the
positive selected-volume ceiling. It is independent of the input and seed. -/
def m3FinalHullAllowance {n : ℕ} (p : Parameters n) : ℕ := p.sizeCap+p.volumeBudget

/-- One actual capped selected-carrier physical level-two finder. -/
noncomputable def m3FinalHullBranch {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (t : ℕ) (σ : p.Seed) : Preparation (Fin n) LazyLetter (Option (SourceHull n)) :=
  EligibleTwoFinder.physicalFinder eligibleTwoNativeFamily p.B (m3FinalHullAllowance p)
    p.J (p.selected σ) hJ p.hi_le (p.selected_density σ) t

/-- The true selected-volume event supplies the actual physical finder's promise. -/
theorem m3FinalHullBranch_correct {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (t : ℕ) (σ : p.Seed) (x : Word n)
    (hV : liftVolume 2 p.J (p.selected σ) x ≤ p.volumeBudget) :
    1-EligibleTwoFinder.physicalError t ≤ (m3FinalHullBranch p hJ t σ).prob x
      (EligibleTwoFinder.physicalFinderSpec p.B (m3FinalHullAllowance p)
        p.J (p.selected σ) hJ p.hi_le (p.selected_density σ) x) := by
  exact EligibleTwoFinder.physicalFinder_correct eligibleTwoNativeFamily p.B
    (m3FinalHullAllowance p) p.J (p.selected σ) hJ p.hi_le (p.selected_density σ) t x
      (hV.trans (Nat.le_add_left _ _))

/-- Fresh-mask hull finding, with the actual sampled seed retained beside the output. -/
noncomputable def m3FinalSampledHullHistory {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (t : ℕ) :
    Preparation (Fin n) LazyLetter (p.Seed × Option (SourceHull n)) :=
  stratifiedPreparation p.thinning_pos fun σ =>
    (m3FinalHullBranch p hJ t σ).relabel (fun e => (σ,e))

/-- The signed-hull readout forgets the seed only after retaining the real history. -/
noncomputable def m3FinalSampledHulls {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (t : ℕ) :
    Preparation (Fin n) LazyLetter (Option (SourceHull n)) :=
  (m3FinalSampledHullHistory p hJ t).relabel Prod.snd

/-- Exact fresh-mask event probability, before any isolation estimate is applied. -/
theorem m3FinalSampledHullHistory_event {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (t : ℕ) (x : Word n)
    (E : p.Seed × Option (SourceHull n) → Prop) :
    prepEventMass (m3FinalSampledHullHistory p hJ t) x E =
      stratifiedAverage (fun σ => prepEventMass (m3FinalHullBranch p hJ t σ) x (fun e => E (σ,e))) := by
  rw [m3FinalSampledHullHistory,stratifiedPreparation_event]
  simp_rw [prepEventMass_relabel]

/-- The signed-hull output has precisely the genuine averaged physical-finder law. -/
theorem m3FinalSampledHulls_event {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (t : ℕ) (x : Word n)
    (E : Option (SourceHull n) → Prop) :
    prepEventMass (m3FinalSampledHulls p hJ t) x E =
      stratifiedAverage (fun σ => prepEventMass (m3FinalHullBranch p hJ t σ) x E) := by
  rw [m3FinalSampledHulls,prepEventMass_relabel,m3FinalSampledHullHistory_event]

/-- Public factor-1024 oversampling at a measured dyadic scale, on the original host. -/
def m3FinalHullParameters {n : ℕ} (p : Parameters n) (i : ℕ) : Parameters n :=
  { p with B := 1024*2^i, C := 2^30, thinning_pos := Nat.mul_pos (by decide) (Nat.two_pow_pos i) }

/-- Fully instantiated final sampler: actual E₂ scale detectors, fresh physical
masks, the actual arbitrary-carrier hull finder, and the native capped terminal. -/
noncomputable def m3FinalConcreteSampler {n : ℕ} (M : ℕ) (p : Parameters n)
    (D : ℕ) (hJ : p.J.lo ≤ p.J.hi) (t : ℕ) :
    Preparation (Fin n) LazyLetter (M3.HullOutput n) :=
  m3FinalSampler M concreteEligibleTwoDetectorFamily p D fun i =>
    m3FinalSampledHulls (m3FinalHullParameters p i.val) hJ t

end MonoidProduct.FixedHeight
