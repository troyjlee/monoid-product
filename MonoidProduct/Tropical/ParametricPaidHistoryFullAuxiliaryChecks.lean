import MonoidProduct.Tropical.ParametricPaidHistoryFullAuxiliary

set_option linter.style.header false

/-! # Axiom guards for the actual width-parametric rich paid preparation -/

namespace MonoidProduct.DyadicNode.ParametricPaidHistory

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.gated_auxiliary_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gated_auxiliary_supported

end MonoidProduct.DyadicNode.ParametricPaidHistory
