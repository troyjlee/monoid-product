import MonoidProduct.Tropical.ReciprocalWeightBudget

set_option linter.style.header false

/-! Regressions for correlated samples, fixed selected children, and empty
single-child continuation, plus standard-three-axiom audits. -/
namespace MonoidProduct.Tropical.ReciprocalWeightChecks
open scoped BigOperators
open MonoidProduct.ColoredInversion.StochasticWeights
open ReciprocalWeightBudget

-- Both children use exactly the same fair bit. They are not independent.
example (k : Fin 2) :
    expect (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun ω =>
      (1 - beta * (1 / 2)) *
      Real.sqrt (mix (fun _ => (1 / 2 : ℝ))
        (fun _ => (1 - beta * (ω.val : ℝ)) ^ 2)) /
      (1 - beta * (ω.val : ℝ))) ≤
      1 - theta * beta * mix (fun _ => (1 / 2 : ℝ)) (fun _ => 1 / 2) := by
  apply (exact_reciprocal_bounds
    (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => 1 / 2) (fun _ => 1 / 2)
    (fun ω _ => (ω.val : ℝ)) _ _ _ _ _ _ _ _ k).1
  · intro; norm_num
  · norm_num [Fin.sum_univ_two]
  · intro; norm_num
  · norm_num [Fin.sum_univ_two]
  · intro; norm_num
  · intro ω i
    constructor
    · positivity
    · have hh : ω.val ≤ 1 := by omega
      exact_mod_cast hh
  · intro; norm_num [expect, Fin.sum_univ_two]
  · intro; norm_num [expect, Fin.sum_univ_two]

-- No sample or positive child mass is required when all mass is erased.
example : budget 1 0 0 ≤ budget 1 1 1 - 1 * 1 / 1 / 10 := by
  exact large_single_child (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#print axioms exact_reciprocal_bounds
#print axioms loss_of_exact
#print axioms geometric_saving
#print axioms proportion_lower
#print axioms small_continuations
#print axioms large_positive_continuation
#print axioms large_negative_continuation
#print axioms large_single_child
#print axioms terminal_continuation
#print axioms pay_preparation
end MonoidProduct.Tropical.ReciprocalWeightChecks
