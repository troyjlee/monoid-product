import MonoidProduct.Tropical.PaidBlockDoublingSupport

set_option linter.style.header false

/-! Kernel axiom audits of the actual mass-cost adaptive locator. -/

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.doubling_mass_radius' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.doubling_mass_radius

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.doubling_sqrt_mass_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.doubling_sqrt_mass_bound

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.doubling_eq_physical_boundaries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.doubling_eq_physical_boundaries

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.doubling_profile_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.doubling_profile_mass

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.widthFour_doubling_profile_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.widthFour_doubling_profile_mass

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.doubling_supported_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.doubling_supported_mass

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.widthFour_doubling_supported_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.widthFour_doubling_supported_mass

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.saturation_doubling_supported_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.saturation_doubling_supported_mass
