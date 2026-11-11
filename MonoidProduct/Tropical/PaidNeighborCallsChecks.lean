import MonoidProduct.Tropical.PaidNeighborCalls

set_option linter.style.header false

/-! # Executable neighbor-call regressions and axiom guards -/
namespace MonoidProduct.DyadicNode.PaidNeighborCalls
open PaidBlockLocator

-- Both outer sentinels halt without consulting even a deliberately marked oracle.
example (q : DyadicNode 2) :
    NodeProgram.run (fun _ => true) (left 0 .left q) = ((none, none), []) :=
  left_absent _ _ _ _ (by decide)

example (q : DyadicNode 2) :
    NodeProgram.run (fun _ => true) (right 4 .right q) = ((none, none), []) :=
  right_absent _ _ _ _ (by decide)

-- A delimiter inside the root but at a child-host endpoint must also halt.
example (q : DyadicNode 2) :
    NodeProgram.run (fun _ => true) (left 2 (.hull (root 2)) q) =
      ((none, none), []) := left_absent _ _ _ _ (by decide)

example (q : DyadicNode 2) :
    NodeProgram.run (fun _ => true) (right 2 (.hull (root 2)) q) =
      ((none, none), []) := right_absent _ _ _ _ (by decide)

-- Across the same midpoint, the left and right calls select different cells.
example (q : DyadicNode 2) :
    left 0 (.hull (root 2)) q = doubling 2 1 q.lo := rfl

example (q : DyadicNode 2) :
    right 4 (.hull (root 2)) q = doubling 2 2 q.lo := rfl

end MonoidProduct.DyadicNode.PaidNeighborCalls

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.left_point' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.left_point

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.right_point' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.right_point

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.left_absent' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.left_absent

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.right_absent' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.right_absent

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.left_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.left_exact

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.right_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.right_exact

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.widthFour_left_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.widthFour_left_supported

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.widthFour_right_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.widthFour_right_supported

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.left_enabled_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.left_enabled_iff

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.right_enabled_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.right_enabled_iff

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.left_absent_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.left_absent_supported

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.right_absent_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.right_absent_supported

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.widthFour_left_on_pivot_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.widthFour_left_on_pivot_fiber

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.widthFour_right_on_pivot_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.widthFour_right_on_pivot_fiber

