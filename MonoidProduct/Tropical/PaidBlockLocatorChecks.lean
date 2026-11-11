import MonoidProduct.Tropical.PaidBlockLocatorCorrect
import MonoidProduct.Tropical.PaidBlockLocatorProfiles

set_option linter.style.header false

/-!
Kernel-checked regressions for the actual paid two-sided locator round.
The tests exercise exact pivot ownership, all sentinel combinations, retained
last-hull exclusion, and multiplicity-aware trace identity. Axiom audits cover
the boundary semantics, physical-source linkage, and actual paid profiles.
-/

namespace MonoidProduct.DyadicNode.PaidBlockLocatorChecks

open PaidBlockLocator MidpointHullSearch

private def mark (u : DyadicNode 4) : Bool := decide (2 ≤ u.height)

private def coordinates (a c b cut : ℕ) : Option ℕ × Option ℕ :=
  let r := (NodeProgram.run mark (round 4 a c b cut)).1
  (r.1.map Boundary.coordinate, r.2.map Boundary.coordinate)

-- Pivot 6 is exactly a hull midpoint: left is midpoint 2, right is midpoint 6.
example : coordinates 0 5 12 12 = (some 4, some 12) := by decide
-- Pivot 7 is strictly after midpoint 6: left changes to 6 and right to 10.
example : coordinates 0 6 12 12 = (some 12, some 20) := by decide
-- At the first original position the left sentinel is available.
example : coordinates 0 0 4 12 = (some 0, some 4) := by decide
-- A missing side is not silently replaced by an out-of-range sentinel.
example : coordinates 3 3 8 12 = (none, some 12) := by decide
example : coordinates 8 10 12 12 = (some 20, none) := by decide
-- The last [12,16) hull is excluded: the right boundary is the root sentinel.
example : coordinates 8 10 16 12 = (some 20, some 32) := by decide
-- A singleton root hull leaves no unknown delimiter and returns both sentinels.
example : (NodeProgram.run (fun u : DyadicNode 3 => decide (u.height = 3))
    (round 3 0 3 8 0)).1 = (some .left, some .right) := by decide
-- Retain original calls and repetitions from both component searches.
example : (NodeProgram.run mark (round 4 0 5 12 12)).2 =
    trace true mark 0 5 48 ++ trace false mark 5 12 48 := by decide

#print axioms run_round
#print axioms integer_pivot_ownership
#print axioms left_hull_iff
#print axioms right_hull_iff
#print axioms left_sentinel_iff
#print axioms right_sentinel_iff
#print axioms round_sqrt_bound
#print axioms round_profile
#print axioms round_hulls_no_omitted
#print axioms round_hulls_physical_neighbors
#print axioms knownLast_eq_physical_last
#print axioms round_hulls_containing_block
#print axioms saturation_round_profile
#print axioms widthFour_round_profile

end MonoidProduct.DyadicNode.PaidBlockLocatorChecks
