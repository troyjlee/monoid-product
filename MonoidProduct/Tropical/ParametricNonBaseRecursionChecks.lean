import MonoidProduct.Tropical.ParametricNonBaseRecursion

set_option linter.style.header false

/-! Exact axiom guards for width-parametric original-state recursion. -/

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseRecursion.localData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseRecursion.localData

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseRecursion.exists_localData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseRecursion.exists_localData
