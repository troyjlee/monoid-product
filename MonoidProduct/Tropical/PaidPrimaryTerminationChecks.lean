import MonoidProduct.Tropical.PaidPrimaryTermination

set_option linter.style.header false

/-! # Actual paid-primary termination checks -/

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryTermination.retained_record' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryTermination.retained_record

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryTermination.terminal_actual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryTermination.terminal_actual

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryTermination.branch_none_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryTermination.branch_none_iff

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryTermination.branch_negative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryTermination.branch_negative

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryTermination.supported_branch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryTermination.supported_branch

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryTermination.shared_branch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryTermination.shared_branch

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryTermination.children_smaller' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryTermination.children_smaller

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryTermination.actual_positive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryTermination.actual_positive

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryTermination.actual_erase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryTermination.actual_erase

open MonoidProduct MonoidProduct.Tropical MonoidProduct.DyadicNode
open PaidPrimaryTermination PaidTermination PaidAllDescriptorPayload PaidBlockLocator

private def rejected : Record 0 :=
  ((((Boundary.left, Boundary.right), (none, none)), (none, none)),
    ((.inl none, none), none))

example (τ : ℝ) (host : NeighborLocalAlgorithm.State) :
    branch τ host rejected =
      some (childHosts host ((Boundary.left, Boundary.right) : Boundary 0 × Boundary 0)) := by
  apply branch_negative
  simp [retained, rejected, NeighborPrimaryHistory.terminal, vertex, matrix]

example (host : NeighborLocalAlgorithm.State) :
    childHosts host ((Boundary.left, Boundary.right) : Boundary 0 × Boundary 0) =
      NeighborLocalAlgorithm.children host (0, 1) := rfl

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryTermination.actual_children_smaller' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryTermination.actual_children_smaller
