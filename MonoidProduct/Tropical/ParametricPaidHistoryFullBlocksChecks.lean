import MonoidProduct.Tropical.ParametricPaidHistoryFullBlocks

set_option linter.style.header false

/-! # Axiom guards for the actual width-parametric rich paid preparation -/

namespace MonoidProduct.DyadicNode.ParametricPaidHistoryFullBlocks

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullBlocks.output_nonfinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms output_nonfinal

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullBlocks.output_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms output_final

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullBlocks.supported_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_fiber

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullBlocks.supported_locator_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_locator_payload

end MonoidProduct.DyadicNode.ParametricPaidHistoryFullBlocks
