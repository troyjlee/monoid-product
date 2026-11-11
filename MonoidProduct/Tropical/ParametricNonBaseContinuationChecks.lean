import MonoidProduct.Tropical.ParametricNonBaseContinuation

set_option linter.style.header false

/-! Exact axiom guards for width-parametric original-state recursion. -/

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseContinuation.empty_family_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseContinuation.empty_family_load

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseContinuation.profile_of_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseContinuation.profile_of_cuts

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseContinuation.child_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseContinuation.child_profiles

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseContinuation.continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseContinuation.continuation
