/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.DenseSamplerLoad
import MonoidProduct.Jones.DenseSamplerMass

/-!
# The ledger of the dense transfer sampler

`square-root-products-and-optimization.tex`, proofs of `js:one-guess` (at scale `b = 1` on the
dense base, allowance `W = C_t L`) and `jt:sampler-transfer`.  For the sampler
`DenseSampler.sampler` on a host of `N ≥ 1` letters with `m` minimal `I_{p_t}` intervals:

* `densePrep_load`: raw preparation-plus-validity load at most `C √N h_t(m)`, on every input, with
  `h_t(m) = (1 + log (m + 2))^d / (m + 1)^{ζ_t}` and `ζ_t = min (1/4 - θ_t/2, δ_t/2)`
  (`jt:transfer-profile`).  Count estimation costs `√L h_t(m)` (`js:one-guess-load`), finder work
  and pivot validity after an early stop are paid by `js:early-stop`, after a late stop by the
  decreasing caps, and EMPTY with its terminal validity by its probability
  `≤ 2 η / (m + 1)` when `m > 0`.
* `densePrep_valid_mass`: valid mass at least a fixed `p₀ > 0` on every input.  At `m = 0` the
  first detector is promised (`U_t ≤ C_t L`), so EMPTY is output with probability `≥ 1 - 2η`, and
  the nonzero complete quotient product lifts to the correct terminal.
* `densePrep_central_mass`: for `m ≥ 4`, raw mass at least `g₀ > 0` of valid pivots whose event
  rank `j` satisfies `m/8 ≤ j ≤ 7m/8` (the stronger central-source statement of `js:one-guess`).
* `densePrep_pivot_mass`: for `m ≥ 1`, raw mass at least `g₀` of valid pivots.

Both mass bounds come from one estimate: the scale estimator stops at a good scale with probability
at least `3/4` (early stops by Chernoff, late stops by fresh volume masks), and then a designated
source family of at least `m/2` sources is uniquely isolated with selected volume at most `W'` with
probability at least `1/(4 C₂) - 1/C_F` (`js:isolation`); the finder and the product recovery then
return the isolated source and its actual product.
-/

set_option linter.unusedSectionVars false

namespace MonoidProduct.Jones.DenseSampler

open Finset QuantumQueryComplexity MonoidProduct.M2 MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.Infix.CappedQueryStopped
open Continuation SourceDetector ThresholdDetector SamplerBudget QuotientSearch Transfer
open ScaleEstimation SourceIsolation RecordRecovery DenseHost RankFinder SamplerPurification
open scoped BigOperators

variable {k t : ℕ} [Fact ((k + 2) % 2 ≤ k - 2 * t)] [Fact (k - 2 * t < k + 2)]

/-- **Property 2, load** (`js:one-guess-load` on the dense base): raw preparation-plus-validity
load at most `C √N (1 + log (m + 2))^d / (m + 1)^{ζ_t}` on every input. -/
theorem densePrep_load (ht1 : 1 ≤ t) (ht : 2 * (t + 1) + k % 2 ≤ k) (I : LevelDual k t)
    (L : Ladder k t) (F : EligibleFinder k t I.θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ (N : ℕ) (_ : 0 < N) (x : Fin N → Option (Fin (k + 1))),
      rawCharge (densePrep I L F N).P (densePrep I L F N).vload x ≤
        C * Real.sqrt N * decay d (zeta I) (eventCount (ψ k t ∘ letter k) x) :=
  load_bound ht1 ht I L F

/-- **Property 2, valid mass**. -/
theorem densePrep_valid_mass (ht1 : 1 ≤ t) (ht : 2 * (t + 1) + k % 2 ≤ k) (I : LevelDual k t)
    (L : Ladder k t) (F : EligibleFinder k t I.θ) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (N : ℕ) (_ : 0 < N) (x : Fin N → Option (Fin (k + 1))),
      p₀ ≤ eventMass (densePrep I L F N).P (densePrep I L F N).valid x :=
  valid_mass_bound ht1 ht I L F

/-- **Property 3, central pivots**: at `m ≥ 4` events, raw mass at least `g₀` of valid pivots of
event rank in `[m/8, 7m/8]`. -/
theorem densePrep_central_mass (ht1 : 1 ≤ t) (ht : 2 * (t + 1) + k % 2 ≤ k) (I : LevelDual k t)
    (L : Ladder k t) (F : EligibleFinder k t I.θ) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ (N : ℕ) (_ : 0 < N) (x : Fin N → Option (Fin (k + 1))),
      4 ≤ eventCount (ψ k t ∘ letter k) x →
        g₀ ≤ eventMass (densePrep I L F N).P ((densePrep I L F N).central (1 / 8)) x :=
  central_mass_bound ht1 ht I L F

/-- **Property 3, pivots at positive counts**. -/
theorem densePrep_pivot_mass (ht1 : 1 ≤ t) (ht : 2 * (t + 1) + k % 2 ≤ k) (I : LevelDual k t)
    (L : Ladder k t) (F : EligibleFinder k t I.θ) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ (N : ℕ) (_ : 0 < N) (x : Fin N → Option (Fin (k + 1))),
      0 < eventCount (ψ k t ∘ letter k) x →
        g₀ ≤ eventMass (densePrep I L F N).P ((densePrep I L F N).pivotValid) x :=
  pivot_mass_bound ht1 ht I L F

end MonoidProduct.Jones.DenseSampler
