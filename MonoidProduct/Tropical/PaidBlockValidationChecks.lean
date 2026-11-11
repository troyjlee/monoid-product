import MonoidProduct.Tropical.PaidBlockValidation
set_option linter.style.header false

/-! Total block validation regressions and exact proof-axiom checks. -/
namespace MonoidProduct.DyadicNode.PaidBlockValidationChecks
open PaidBlockValidation
private def leaf : DyadicNode 3 := ⟨0, 2, by decide, by decide⟩
private def first : DyadicNode 3 := ⟨1, 0, by decide, by decide⟩
private def later : DyadicNode 3 := ⟨1, 2, by decide, by decide⟩

example : ¬ Geometry none leaf := by simp [Geometry, leaf]
example : ¬ Geometry (some later) first := by norm_num [Geometry, cut, later, first, hi, lo]
example : Geometry (some first) later := by norm_num [Geometry, cut, later, first, hi, lo]
example : cut (some later) = 6 := rfl
example : cut (none : Option (DyadicNode 3)) = 0 := rfl

/-- info: 'MonoidProduct.DyadicNode.PaidBlockValidation.minimalTest_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minimalTest_exact
/-- info: 'MonoidProduct.DyadicNode.PaidBlockValidation.supported_minimalTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_minimalTest
/-- info: 'MonoidProduct.DyadicNode.PaidBlockValidation.validate_bad_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms validate_bad_geometry
/-- info: 'MonoidProduct.DyadicNode.PaidBlockValidation.validate_ne_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms validate_ne_none_iff
/-- info: 'MonoidProduct.DyadicNode.PaidBlockValidation.validate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms validate_exact
/-- info: 'MonoidProduct.DyadicNode.PaidBlockValidation.supported_validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_validate
/-- info: 'MonoidProduct.DyadicNode.PaidBlockValidation.budgeted_ne_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms budgeted_ne_none_iff
/-- info: 'MonoidProduct.DyadicNode.PaidBlockValidation.supported_budgeted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_budgeted
end MonoidProduct.DyadicNode.PaidBlockValidationChecks
