import MonoidProduct.Tropical.ParametricTerminationBlocks

set_option linter.style.header false

/-! # Axiom guards for arbitrary-width original termination -/

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationBlocks.terminalBit_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationBlocks.terminalBit_correct

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationBlocks.final_valid_of_last' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationBlocks.final_valid_of_last

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationBlocks.nonfinal_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationBlocks.nonfinal_correct

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationBlocks.final_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationBlocks.final_correct

