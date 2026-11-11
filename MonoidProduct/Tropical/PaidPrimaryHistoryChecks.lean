import MonoidProduct.Tropical.PaidPrimaryHistory

set_option linter.style.header false

/-! # Actual paid primary history axiom checks -/

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryHistory.left_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryHistory.left_supported

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryHistory.right_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryHistory.right_supported

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryHistory.descriptor_eq_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryHistory.descriptor_eq_run

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryHistory.widthFour_history_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryHistory.widthFour_history_supported
