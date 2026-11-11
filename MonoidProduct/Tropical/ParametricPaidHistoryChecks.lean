import MonoidProduct.Tropical.ParametricPaidHistory

set_option linter.style.header false

/-! # Axiom guards for arbitrary-width actual paid histories -/

namespace MonoidProduct.DyadicNode.ParametricPaidHistory

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.supported_saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_saturation

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.discovery_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms discovery_supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.existing_left_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms existing_left_supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.existing_right_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms existing_right_supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.left_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms left_supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.right_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms right_supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.history_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms history_supported

end MonoidProduct.DyadicNode.ParametricPaidHistory
