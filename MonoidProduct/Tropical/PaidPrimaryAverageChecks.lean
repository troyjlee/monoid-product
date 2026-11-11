import MonoidProduct.Tropical.PaidPrimaryAverage

set_option linter.style.header false

/-! # Original-host primary average axiom checks -/

/-- info: 'MonoidProduct.Tropical.PaidPrimaryAverage.hostMass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PaidPrimaryAverage.hostMass_eq

/-- info: 'MonoidProduct.Tropical.PaidPrimaryAverage.withinHostLoad_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PaidPrimaryAverage.withinHostLoad_eq

/-- info: 'MonoidProduct.Tropical.PaidPrimaryAverage.physical_gates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PaidPrimaryAverage.physical_gates

/-- info: 'MonoidProduct.Tropical.PaidPrimaryAverage.central_withinHostLoad' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PaidPrimaryAverage.central_withinHostLoad

/-- info: 'MonoidProduct.Tropical.PaidPrimaryAverage.public_withinHostLoad' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PaidPrimaryAverage.public_withinHostLoad

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryAverage.paid_profile_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryAverage.paid_profile_eq

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryAverage.central_paid_profile' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryAverage.central_paid_profile
