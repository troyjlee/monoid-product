import MonoidProduct.Tropical.NeighborSampling

set_option linter.style.header false

/-!
# Cell-sampling regressions

These cover unequal genuine fiber masses, empty fibers, an empty host, uniform
normalization, and central whole-block erasure with exact lattice endpoints.
-/

namespace MonoidProduct.Tropical.NeighborSampling.Checks

open NeighborSampling
open scoped BigOperators

private def unequal : Fin 8 → Fin 3 := fun p =>
  if p.val < 2 then 0 else if p.val < 5 then 1 else 2

example : cellMass unequal 0 = 2 := by
  unfold cellMass
  exact_mod_cast (show (Finset.univ.filter fun p => unequal p = 0).card = 2 by decide)

example : cellMass unequal 1 = 3 := by
  unfold cellMass
  exact_mod_cast (show (Finset.univ.filter fun p => unequal p = 1).card = 3 by decide)

example : cellMass unequal 2 = 3 := by
  unfold cellMass
  exact_mod_cast (show (Finset.univ.filter fun p => unequal p = 2).card = 3 by decide)

example : cellMass (fun _ : Fin 8 => (0 : Fin 3)) 2 = 0 := by simp [cellMass]

example (block : Fin 0 → Fin 0) : (∑ i, cellMass block i) = 0 := by simp

example : (∑ p : Fin 8, uniformWeight 8 p) = 1 := uniformWeight_total (by decide)

example : (∑ p : Fin 8, Real.sqrt (cellMass unequal (unequal p) / 8)) / 8 =
    (∑ i, NeighborPotential.massPotential (cellMass unequal i)) / (8 * Real.sqrt 8) :=
  auxiliary_mean unequal (by decide)

example : 4 * 14 ≤ 3 * 32 ∧ 4 * (32 - 18) ≤ 3 * 32 :=
  central_block_contraction (p := (⟨15, by decide⟩ : Fin 32)) (l := 14) (r := 18)
    (by norm_num [ColoredInversion.CentralPivot]) (by decide) (by decide) (by decide)

example : 32 ≤ 4 * 14 ∧ 32 ≤ 4 * (32 - 18) :=
  central_small_block_lower (p := (⟨15, by decide⟩ : Fin 32)) (l := 14) (r := 18)
    (by norm_num [ColoredInversion.CentralPivot]) (by decide) (by decide) (by decide) (by decide)

#print axioms sum_by_block
#print axioms cell_potential_bounds
#print axioms auxiliary_mean
#print axioms auxiliary_second_moment
#print axioms central_neighbor_load_le
#print axioms central_small_block_lower

end MonoidProduct.Tropical.NeighborSampling.Checks
