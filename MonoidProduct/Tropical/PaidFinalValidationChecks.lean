import MonoidProduct.Tropical.PaidFinalValidation

set_option linter.style.header false

/-! Regressions and exact axiom guards for total original final-block validation. -/

namespace MonoidProduct.DyadicNode.PaidFinalValidationChecks
open PaidFinalValidation PaidBlockValidation
private def leaf : DyadicNode 3 := ⟨0, 2, by decide, by decide⟩
private def hull : DyadicNode 3 := ⟨1, 1, by decide, by decide⟩

-- Leaf claims and overlapping predecessor claims reject without any input promise.
example {S : Type} [Fintype S] [DecidableEq S] (letter : S → TMat 4)
    (τ : ℝ) (x : Fin 8 → S) : PaidFinalValidation.validate letter τ none leaf x = none := by
  exact validate_bad_geometry letter τ none leaf (by simp [Geometry, leaf]) x

example {S : Type} [Fintype S] [DecidableEq S] (letter : S → TMat 4)
    (τ : ℝ) (x : Fin 8 → S) :
    PaidFinalValidation.validate letter τ (some hull) hull x = none := by
  exact validate_bad_geometry letter τ (some hull) hull (by simp [Geometry, cut, hull, lo, hi]) x

end MonoidProduct.DyadicNode.PaidFinalValidationChecks

open MonoidProduct.DyadicNode.PaidFinalValidation

/-- info: 'MonoidProduct.DyadicNode.PaidFinalValidation.validate_ne_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms validate_ne_none_iff

/-- info: 'MonoidProduct.DyadicNode.PaidFinalValidation.validate_bad_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms validate_bad_geometry

/-- info: 'MonoidProduct.DyadicNode.PaidFinalValidation.validate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms validate_eq

/-- info: 'MonoidProduct.DyadicNode.PaidFinalValidation.table_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms table_valid

/-- info: 'MonoidProduct.DyadicNode.PaidFinalValidation.supported_validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_validate

/-- info: 'MonoidProduct.DyadicNode.PaidFinalValidation.intrinsic_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intrinsic_valid

/-- info: 'MonoidProduct.DyadicNode.PaidFinalValidation.cost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cost_le

/-- info: 'MonoidProduct.DyadicNode.PaidFinalValidation.supported_intrinsic_validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_intrinsic_validate

/-- info: 'MonoidProduct.DyadicNode.PaidFinalValidation.support_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms support_subset

/-- info: 'MonoidProduct.DyadicNode.PaidFinalValidation.support_span_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms support_span_le
