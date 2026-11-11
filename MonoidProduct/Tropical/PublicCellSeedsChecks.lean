import MonoidProduct.Tropical.PublicCellSeeds

set_option linter.style.header false

/-! Regression tests for one common seed with different retained host lengths. -/
namespace MonoidProduct.Tropical.PublicCellSeedsChecks
open PublicCellSeeds
open scoped BigOperators

example : ∑ r : Seed 0, weight (Seed 0) r = 1 := weight_sum _

example :
    (∑ r : Seed 3, weight (Seed 3) r *
      (if cell r 2 (by omega) (by omega) = 0 then (1 : ℝ) else 0)) = 1 / 2 := by
  rw [cell_mean (N := 3) (m := 2) (by omega) (by omega)
    (fun p => if p = 0 then (1 : ℝ) else 0)]
  norm_num [Fin.sum_univ_two]

example :
    (∑ r : Seed 3, weight (Seed 3) r *
      (if cell r 3 (by omega) (by omega) = 0 then (1 : ℝ) else 0)) = 1 / 3 := by
  rw [cell_mean (N := 3) (m := 3) (by omega) (by omega)
    (fun p => if p = 0 then (1 : ℝ) else 0)]
  norm_num [Fin.sum_univ_succ]

-- Two coordinates may coincide; no independence is asserted or needed.
example (r : Seed 3) :
    cell r 2 (by omega) (by omega) = cell r 2 (by omega) (by omega) := rfl

example :
    (∑ r : Seed 3, weight (Seed 3) r *
      (if draw r Bool (by norm_num) then (1 : ℝ) else 0)) = 1 / 2 := by
  have h := draw_mean (N := 3) Bool (by norm_num)
    (fun p => if p then (1 : ℝ) else 0)
  simpa using h

#print axioms weight_nonneg
#print axioms weight_sum
#print axioms weighted_sum_eq
#print axioms coordinate_mean
#print axioms cell_mean
#print axioms inputwise_cell_mean
#print axioms draw_mean

end MonoidProduct.Tropical.PublicCellSeedsChecks
