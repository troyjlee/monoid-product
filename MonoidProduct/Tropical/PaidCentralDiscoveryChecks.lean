import MonoidProduct.Tropical.PaidCentralDiscovery

set_option linter.style.header false

/-! Exact guards and regressions for actual central five-call discovery. -/
namespace MonoidProduct.DyadicNode.PaidCentralDiscoveryChecks
open PaidBlockLocator PaidAuxiliaryCalls PaidCentralDiscovery Tropical

-- The executable pivot is literally a public offset plus public cell, without an index.
example {N lo m : ℕ} (hm : 16 < m) (hN : m ≤ N) (r : PublicCellSeeds.Seed N) :
    PaidCentralDiscovery.pivot (lo := lo) hm hN r =
      lo + (PublicCellSeeds.central r m hm hN).val := rfl

-- The public pivot always falls within the retained physical interval.
example {N lo m : ℕ} (hm : 16 < m) (hN : m ≤ N) (r : PublicCellSeeds.Seed N) :
    lo ≤ PaidCentralDiscovery.pivot (lo := lo) hm hN r ∧
      PaidCentralDiscovery.pivot (lo := lo) hm hN r < lo + m := by
  have := (PublicCellSeeds.central r m hm hN).isLt
  unfold PaidCentralDiscovery.pivot
  omega

-- Transport does not alter the executable cell coordinate.
example {L N lo m : ℕ} {X : Type} {S : X → DyadicNode L → Prop}
    {h : ∀ x, 0 < hullCount (S x)} (G : RetainedHost S h lo m)
    (hm : 16 < m) (hN : m ≤ N) (r : PublicCellSeeds.Seed N) (x : X) :
    (PaidCentralDiscovery.cell G hm hN r x).val = (PublicCellSeeds.central r m hm hN).val := rfl

end MonoidProduct.DyadicNode.PaidCentralDiscoveryChecks

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.index_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.index_mem

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.index_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.index_lt

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.contains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.contains

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.central_cast' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.central_cast

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.cell_central' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.cell_central

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.pivot_eq_cell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.pivot_eq_cell

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.primaryCost_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.primaryCost_eq

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.expected_primary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.expected_primary

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.expected_auxiliary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.expected_auxiliary

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.expected_discovery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.expected_discovery

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.neighbor_promises' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.neighbor_promises

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.widthFour_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.widthFour_supported

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.pivot_central' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.pivot_central
