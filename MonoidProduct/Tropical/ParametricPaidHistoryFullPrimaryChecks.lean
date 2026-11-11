import MonoidProduct.Tropical.ParametricPaidHistoryFullPrimary

set_option linter.style.header false

/-! # Axiom guards for the actual width-parametric rich paid preparation -/

namespace MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.optional_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms optional_supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.payloads_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms payloads_supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.payloads_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms payloads_eq

end MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary
