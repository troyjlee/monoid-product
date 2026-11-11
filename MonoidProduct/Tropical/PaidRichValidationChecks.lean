import MonoidProduct.Tropical.PaidRichValidation
set_option linter.style.header false

/-! Kernel regressions for actual rich records and false claimed outputs. -/
namespace MonoidProduct.DyadicNode.PaidRichValidationChecks
open PaidRichValidation PaidBlockValidation
private def leaf : DyadicNode 3 := ⟨0, 2, by decide, by decide⟩
private def first : DyadicNode 3 := ⟨1, 0, by decide, by decide⟩
private def later : DyadicNode 3 := ⟨1, 2, by decide, by decide⟩
variable {σ : Type} [Fintype σ] [DecidableEq σ]

-- An impossible current leaf produces no retained canonical records.
example (letter : σ → TMat 4) (τ : ℝ) (x : Fin 8 → σ) :
    output letter τ none leaf x = (((false, false), none), none) :=
  bad_geometry letter τ none leaf (by simp [Geometry, leaf]) x

-- An oversized full support produces no paid record payload.
example (letter : σ → TMat 4) (τ : ℝ) (x : Fin 8 → σ) :
    budgetedOutput letter τ 5 (some first) later x = (((false, false), none), none) := by
  have h : ¬ supportSize (some first) later ≤ 5 := by decide
  simp only [budgetedOutput, ite_eq_right h]

-- Claiming a rejected matrix cannot masquerade as successful validation.
example (letter : σ → TMat 4) (τ : ℝ) (x : Fin 8 → σ) :
    checkClaim letter τ none later (((true, true), none), none) x = false :=
  checkClaim_rejected_matrix letter τ none later _ rfl x

end MonoidProduct.DyadicNode.PaidRichValidationChecks

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.matrix_eq_validate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.matrix_eq_validate

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.bad_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.bad_geometry

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.records_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.records_exact

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.accepted_iff

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.supported_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.supported_output

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.checkClaim_eq_true_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.checkClaim_eq_true_iff

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.supported_checkClaim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.supported_checkClaim

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.supported_intrinsic_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.supported_intrinsic_output

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.budgetedOutput_accepted_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.budgetedOutput_accepted_iff

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.supported_budgetedOutput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.supported_budgetedOutput

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.checkClaim_rejected_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.checkClaim_rejected_matrix
