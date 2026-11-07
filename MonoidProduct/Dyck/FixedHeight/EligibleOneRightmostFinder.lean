import MonoidProduct.Dyck.FixedHeight.EligibleBaseFinderComplete

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 1500

/-! # Physical rightmost-complete eligible first-event finder -/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2 MonoidProduct.Infix.CappedQueryStopped

/-- Actual physical-halving finder prioritizing the right child, then a
crossing eligible pivot, then the left child. Eligibility is never reversed. -/
noncomputable def rightmostFinder {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S) (t : ℕ) :
    Preparation (Fin n) LazyLetter (EligibleLabel n) :=
  if hk : carrierSize J S = 0 then Preparation.pure .zero
  else if hn : J.length ≤ b then
    cappedBase J S hhi W t (cappedBaseList J S hhi).reverse
  else
    let L := J.firstHalf
    let R := J.secondHalf
    let hL := firstHalf_within J hJ
    let hR := secondHalf_within J hJ
    let left := rightmostFinder b W L S (firstHalf_ordered J) (hL.2.trans hhi)
      (hD.restrict hL) (t + 1)
    let right := rightmostFinder b W R S (secondHalf_ordered J hJ) (hR.2.trans hhi)
      (hD.restrict hR) (t + 1)
    (finderDetector R S (hR.2.trans hhi) (hD.restrict hR) W t).bind fun yes =>
      if yes then right else
        (finderMaybeRightmost (finderList L S.starts (hL.2.trans hhi)) t).bind fun pivot =>
          match pivot with
          | none => left
          | some i => (cappedAfterPivot J S hhi W t i).bind fun p =>
              if p.isPair then Preparation.pure p else left
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.1 hn).1
  · exact (finderHalf_bounds J hD.1 hn).2.1

/-- Canonical right-first comparison procedure, with the same public caps. -/
noncomputable def rightmostFinderSpec {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S)
    (x : M2Word n) : EligibleLabel n :=
  if hk : carrierSize J S = 0 then .zero
  else if hn : J.length ≤ b then
    cappedBaseSpec J S hhi W x (cappedBaseList J S hhi).reverse
  else
    let L := J.firstHalf
    let R := J.secondHalf
    let hL := firstHalf_within J hJ
    let hR := secondHalf_within J hJ
    if eligiblePredicate R S x then
      rightmostFinderSpec b W R S (secondHalf_ordered J hJ)
        (hR.2.trans hhi) (hD.restrict hR) x
    else
      let left := rightmostFinderSpec b W L S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.restrict hL) x
      match canonicalRightmost (finderList L S.starts (hL.2.trans hhi)) x with
      | none => left
      | some i => if (cappedAfterPivotSpec J S hhi W i x).isPair then
          cappedAfterPivotSpec J S hhi W i x else left
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.1 hn).2.1
  · exact (finderHalf_bounds J hD.1 hn).1

end MonoidProduct.FixedHeight.CarrierBase
