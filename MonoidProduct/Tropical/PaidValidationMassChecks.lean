import MonoidProduct.Tropical.PaidValidationMass

set_option linter.style.header false

/-! Regressions for predecessor support and query-free support-budget rejection. -/
namespace MonoidProduct.DyadicNode.PaidValidationMassChecks
open PaidValidationMass PaidBlockValidation
private def first : DyadicNode 3 := ⟨1, 0, by decide, by decide⟩
private def later : DyadicNode 3 := ⟨1, 2, by decide, by decide⟩

-- Both hulls and the intervening gap are counted, not just the current payload.
example : supportSize (some first) later = 6 := by decide
example : span (some first) later = 6 := rfl
example : span none later = 6 := rfl

-- An undersized public support budget rejects before inspecting the word.
example {σ : Type} [Fintype σ] [DecidableEq σ] (letter : σ → TMat 4)
    (τ : ℝ) (x : Fin 8 → σ) : budgeted letter τ 5 (some first) later x = none := by
  have hb : ¬ supportSize (some first) later ≤ 5 := by decide
  simp only [budgeted, ite_eq_right hb]

end MonoidProduct.DyadicNode.PaidValidationMassChecks

/-- info: 'MonoidProduct.DyadicNode.PaidValidationMass.predecessor_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidValidationMass.predecessor_cut

/-- info: 'MonoidProduct.DyadicNode.PaidValidationMass.predecessorCost_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidValidationMass.predecessorCost_le

/-- info: 'MonoidProduct.DyadicNode.PaidValidationMass.cost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidValidationMass.cost_le

/-- info: 'MonoidProduct.DyadicNode.PaidValidationMass.span_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidValidationMass.span_le

/-- info: 'MonoidProduct.DyadicNode.PaidValidationMass.supportSize_le_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidValidationMass.supportSize_le_span

/-- info: 'MonoidProduct.DyadicNode.PaidValidationMass.intrinsic_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidValidationMass.intrinsic_valid

/-- info: 'MonoidProduct.DyadicNode.PaidValidationMass.intrinsic_budget_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidValidationMass.intrinsic_budget_accepts

/-- info: 'MonoidProduct.DyadicNode.PaidValidationMass.supported_intrinsic_validate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidValidationMass.supported_intrinsic_validate

/-- info: 'MonoidProduct.DyadicNode.PaidValidationMass.supported_intrinsic_budgeted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidValidationMass.supported_intrinsic_budgeted
