import MonoidProduct.Tropical.PaidBlockLocatorSupport

set_option linter.style.header false

/-! Exact standard-three-axiom audits of support-preserving paid locator rounds. -/

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.round_supported' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.round_supported

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.saturation_round_supported' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.saturation_round_supported

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.widthFour_round_supported' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.widthFour_round_supported
