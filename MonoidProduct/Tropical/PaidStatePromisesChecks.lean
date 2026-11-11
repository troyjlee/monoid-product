import MonoidProduct.Tropical.PaidStatePromises

set_option linter.style.header false

/-! Regressions for original-cut promises, including empty recursive children. -/
namespace MonoidProduct.DyadicNode.PaidStatePromisesChecks
open PaidStatePromises Tropical.NeighborLocalAlgorithm

-- Removing the whole original host leaves two distinct valid empty endpoints.
example : children (0, 8) (0, 8) = ((0, 0), (8, 8)) := rfl

-- Empty children have rank zero and therefore strictly descend from this parent.
example : rank (children (0, 8) (0, 8)).1 = 0 ∧
    rank (children (0, 8) (0, 8)).2 = 0 := by decide

-- Physical order is a consequence of the promise; reversed hosts are invalid.
example {L : ℕ} {X : Type} (S : X → DyadicNode L → Prop)
    (h : ∀ x, 0 < hullCount (S x))
    (hleaf : ∀ x v, v.height = 0 → ¬ S x v) (x : X) :
    ¬ Valid S h hleaf (8, 2) x := by
  intro hx
  have := ordered S h hleaf hx
  norm_num at this

-- The root promise is independent of a paid globally last-hull label.
example {L : ℕ} {X : Type} (S : X → DyadicNode L → Prop)
    (h : ∀ x, 0 < hullCount (S x))
    (hleaf : ∀ x v, v.height = 0 → ¬ S x v) (x : X) :
    Valid S h hleaf (0, 2 ^ L) x := root_valid S h hleaf x

-- Empty states are admitted at every actual original cut, not arbitrary coordinates.
example {L : ℕ} {X : Type} (S : X → DyadicNode L → Prop)
    (h : ∀ x, 0 < hullCount (S x))
    (hleaf : ∀ x v, v.height = 0 → ¬ S x v) (x : X)
    (a : ℕ) (ha : a ≤ hullCount (S x)) :
    Valid S h hleaf ((physicalIntegralCuts (h x) (hleaf x)).cut a,
      (physicalIntegralCuts (h x) (hleaf x)).cut a) x := empty_valid S h hleaf x a ha

end MonoidProduct.DyadicNode.PaidStatePromisesChecks

/-- info: 'MonoidProduct.DyadicNode.PaidStatePromises.Valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidStatePromises.Valid

/-- info: 'MonoidProduct.DyadicNode.PaidStatePromises.root_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidStatePromises.root_valid

/-- info: 'MonoidProduct.DyadicNode.PaidStatePromises.empty_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidStatePromises.empty_valid

/-- info: 'MonoidProduct.DyadicNode.PaidStatePromises.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidStatePromises.ordered

/-- info: 'MonoidProduct.DyadicNode.PaidStatePromises.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidStatePromises.interval

/-- info: 'MonoidProduct.DyadicNode.PaidStatePromises.interval_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidStatePromises.interval_spec

/-- info: 'MonoidProduct.DyadicNode.PaidStatePromises.host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidStatePromises.host

/-- info: 'MonoidProduct.DyadicNode.PaidStatePromises.children_valid_of_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidStatePromises.children_valid_of_labels

/-- info: 'MonoidProduct.DyadicNode.PaidStatePromises.central_children_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidStatePromises.central_children_valid

/-- info: 'MonoidProduct.DyadicNode.PaidStatePromises.paid_children_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidStatePromises.paid_children_valid

/-- info: 'MonoidProduct.DyadicNode.PaidStatePromises.last_on_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidStatePromises.last_on_valid
