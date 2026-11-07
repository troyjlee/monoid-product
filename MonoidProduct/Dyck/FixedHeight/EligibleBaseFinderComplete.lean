import MonoidProduct.Dyck.FixedHeight.EligibleBaseFinderSound
import MonoidProduct.Dyck.FixedHeight.EligibleBaseFinderCorrect
import MonoidProduct.Dyck.FixedHeight.EligibleBaseFinderSupport

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual capped finder correctness for physical eligible resets -/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2 MonoidProduct.Infix.CappedQueryStopped

/-- On a positive input satisfying the single host-volume allowance, actual
measured output has a true physical eligible signed reset with the stated error. -/
theorem cappedFinder_valid_pair_mass {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S)
    (C : ℝ) (hC : FinderUpperDensity C b J S) (t : ℕ) (x : M2Word n)
    (hV : localClosedVolume x J S ≤ W) (hr : 0 < localResetCount x J S) :
    1 - cappedFinderError C t ≤
      prepEventMass (cappedFinder b W J S hJ hhi hD t) x
        (fun p => p.isPair = true ∧ p.LocalValid J S.starts 0 x) := by
  exact (cappedFinder_correct b W J S hJ hhi hD C hC t x hV).trans
    (prepEventMass_ge_label _ _ _ _ (cappedFinderSpec_valid b W J S hJ hhi hD x hV hr))

/-- A true negative returns NONE with the same measured error on the volume event;
NONE never purports to certify a sentinel beyond a truncated window. -/
theorem cappedFinder_negative_none {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S)
    (C : ℝ) (hC : FinderUpperDensity C b J S) (t : ℕ) (x : M2Word n)
    (hV : localClosedVolume x J S ≤ W) (hr : localResetCount x J S = 0) :
    1 - cappedFinderError C t ≤
      (cappedFinder b W J S hJ hhi hD t).prob x .zero := by
  have h := cappedFinder_correct b W J S hJ hhi hD C hC t x hV
  rwa [(cappedFinderSpec_zero_iff b W J S hJ hhi hD x hV).mpr hr] at h

end MonoidProduct.FixedHeight.CarrierBase
