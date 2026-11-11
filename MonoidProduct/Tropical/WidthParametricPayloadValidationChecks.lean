import MonoidProduct.Tropical.WidthParametricPayloadValidation

set_option linter.style.header false

/-! Acceptance, rejection, cost regressions and exact axiom guards. -/

namespace MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation
open DyadicNode
variable {S : Type} [Fintype S] [DecidableEq S] {k L : ℕ}
  (H : SmallerOutput S k)

-- Bad geometry is rejected without accepting any purported predecessor.
example (letter : S → TMat (k + 4)) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (x : Fin (2 ^ L) → S)
    (hg : ¬ Geometry p u) : validate H letter τ p u x = none :=
  validate_bad_geometry H letter τ p u hg x

-- The public sentinel contributes no predecessor cost.
example : predecessorCost H (L := L) none = 0 := rfl

-- Budget rejection is genuine rejection, not an accepted default matrix.
example (letter : S → TMat (k + 4)) (τ : ℝ) (B : ℕ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (x : Fin (2 ^ L) → S)
    (hb : B < supportSize p u) : budgeted H letter τ B p u x = none := by
  simp [budgeted, Nat.not_le.mpr hb]

-- Five-state validation uses actual full canonical four-state outputs.
example {letter : S → TMat 5} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) :
    validate canonicalFour letter τ p u x ≠ none ↔ Valid letter τ p u x :=
  validate_ne_none_iff canonicalFour hL τ p u x

end MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation

namespace MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.saturationConstant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms saturationConstant_nonneg

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.supported_nodeSaturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_nodeSaturation

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.supported_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_payload

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.payload_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms payload_exact

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.minimalTest_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minimalTest_exact

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.supported_minimalTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_minimalTest

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.validate_bad_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms validate_bad_geometry

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.validate_ne_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms validate_ne_none_iff

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.validate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms validate_exact

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.supported_validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_validate

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.budgeted_ne_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms budgeted_ne_none_iff

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.supported_budgeted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_budgeted

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.predecessor_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms predecessor_cut

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.predecessorCost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms predecessorCost_le

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.cost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cost_le

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.intrinsic_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intrinsic_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.supported_validate_ownMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_validate_ownMass

end MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation
