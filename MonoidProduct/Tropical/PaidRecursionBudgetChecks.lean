import MonoidProduct.Tropical.PaidRecursionBudget

set_option linter.style.header false

/-! Boundary checks for the concrete pure-four budget coefficient. -/
namespace MonoidProduct.DyadicNode.PaidRecursionBudgetChecks
open Tropical PaidRecursionBudget

example : coefficient / 10 = 409472 * WidthThree.fullDualConstant := by
  unfold coefficient
  ring

example : ReciprocalWeightBudget.budget coefficient 0 0 = 0 := by
  simp [ReciprocalWeightBudget.budget]

example {M : ℝ} (hM : 0 < M) :
    469504 * WidthThree.fullDualConstant * Real.sqrt M ≤
      ReciprocalWeightBudget.budget coefficient M (M * Real.sqrt M) :=
  short_cost_le_budget hM le_rfl

end MonoidProduct.DyadicNode.PaidRecursionBudgetChecks

/-- info: 'MonoidProduct.DyadicNode.PaidRecursionBudget.coefficient_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRecursionBudget.coefficient_nonneg

/-- info: 'MonoidProduct.DyadicNode.PaidRecursionBudget.preparation_paid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRecursionBudget.preparation_paid

/-- info: 'MonoidProduct.DyadicNode.PaidRecursionBudget.short_cost_le_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRecursionBudget.short_cost_le_budget

/-- info: 'MonoidProduct.DyadicNode.PaidRecursionBudget.budget_le_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRecursionBudget.budget_le_root
