import MonoidProduct.Tropical.ParametricRecursiveProfile

set_option linter.style.header false

/-! Exact axiom guards for width-parametric original-state recursion. -/

/-- info: 'MonoidProduct.DyadicNode.ParametricRecursiveProfile.potential_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricRecursiveProfile.potential_nonneg

/-- info: 'MonoidProduct.DyadicNode.ParametricRecursiveProfile.profile_le_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricRecursiveProfile.profile_le_root

/-- info: 'MonoidProduct.DyadicNode.ParametricRecursiveProfile.state_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricRecursiveProfile.state_family

/-- info: 'MonoidProduct.DyadicNode.ParametricRecursiveProfile.root_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricRecursiveProfile.root_profile
