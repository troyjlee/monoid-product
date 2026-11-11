import MonoidProduct.Tropical.PaidRetainedHosts

set_option linter.style.header false

/-! Regressions for literal child endpoints and full original retained hosts. -/
namespace MonoidProduct.DyadicNode.PaidRetainedHostsChecks
open PaidRetainedHosts PaidBlockLocator Tropical.NeighborLocalAlgorithm

-- Removing a block touching the left sentinel leaves an empty left child.
example : children (0, 8) (0, 3) = ((0, 0), (3, 8)) := rfl

-- The same physical descriptor yields the same two child lengths.
example : rank (children (2, 12) (4, 9)).1 = 2 ∧
    rank (children (2, 12) (4, 9)).2 = 3 := by decide

-- The root host's upper endpoint is derived, not additional input data.
example {L : ℕ} {X : Type} (S : X → DyadicNode L → Prop)
    (h : ∀ x, 0 < hullCount (S x))
    (hleaf : ∀ x u, u.height = 0 → ¬ S x u) (x : X) :
    ((rootHost S h hleaf).cuts x).cut ((rootHost S h hleaf).host x).right = 2 ^ L := by
  simpa only [Nat.zero_add] using RetainedHost.right_eq (rootHost S h hleaf) x

end MonoidProduct.DyadicNode.PaidRetainedHostsChecks

/-- info: 'MonoidProduct.DyadicNode.PaidRetainedHosts.cut_eq_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRetainedHosts.cut_eq_boundary

/-- info: 'MonoidProduct.DyadicNode.PaidRetainedHosts.rootHost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRetainedHosts.rootHost

/-- info: 'MonoidProduct.DyadicNode.PaidRetainedHosts.RetainedHost.right_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRetainedHosts.RetainedHost.right_eq

/-- info: 'MonoidProduct.DyadicNode.PaidRetainedHosts.RetainedHost.label_geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRetainedHosts.RetainedHost.label_geometry

/-- info: 'MonoidProduct.DyadicNode.PaidRetainedHosts.RetainedHost.label_children_smaller' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRetainedHosts.RetainedHost.label_children_smaller

/-- info: 'MonoidProduct.DyadicNode.PaidRetainedHosts.RetainedHost.left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRetainedHosts.RetainedHost.left

/-- info: 'MonoidProduct.DyadicNode.PaidRetainedHosts.RetainedHost.right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRetainedHosts.RetainedHost.right

/-- info: 'MonoidProduct.DyadicNode.PaidRetainedHosts.fiber_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRetainedHosts.fiber_labels

/-- info: 'MonoidProduct.DyadicNode.PaidRetainedHosts.leftOnFiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRetainedHosts.leftOnFiber

/-- info: 'MonoidProduct.DyadicNode.PaidRetainedHosts.rightOnFiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRetainedHosts.rightOnFiber
