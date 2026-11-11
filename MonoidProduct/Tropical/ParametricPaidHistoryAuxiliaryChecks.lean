import MonoidProduct.Tropical.ParametricPaidHistoryAuxiliary

set_option linter.style.header false

/-! # Axiom guards for actual width-parametric auxiliary discovery -/

namespace MonoidProduct.DyadicNode.ParametricPaidHistory

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.auxiliary_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms auxiliary_supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.auxiliary_optional_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms auxiliary_optional_supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.auxiliary_pair_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms auxiliary_pair_supported

end MonoidProduct.DyadicNode.ParametricPaidHistory
