import MonoidProduct.Tropical.NeighborBlockGeometrySampling
set_option linter.style.header false

/-!
# Fixed original partition geometry regressions

These cover empty children, first and last erased blocks, intrinsic potentials,
and the finite original-cell moment bridge. No executable classical oracle or
additional axiom is used.
-/
namespace MonoidProduct.Tropical.NeighborBlockGeometry.Checks
open PhysicalBlocks NeighborPotential
open scoped BigOperators
variable {n : ℕ} (F : HullFamily n)

example (a : ℕ) : length F a a = 0 ∧ potential F a a = 0 := by simp

example {a b : ℕ} (_hab : a < b) :
    length F (a + 1) b = length F a b - F.mass a := by
  simpa using length_split F a b a

example {a b : ℕ} (hab : a < b) :
    potential F (a + 1) b = potential F a b - massPotential (F.mass a) := by
  simpa using potential_split F (le_refl a) hab

example {a b : ℕ} (hab : a ≤ b) :
    potential F a b = potential F a (b + 1) - massPotential (F.mass b) := by
  simpa using potential_split F hab (Nat.lt_succ_self b)

example (a : ℕ) (ha : a ≤ n + 1) :
    0 ≤ potential F a a ∧ potential F a a ≤ length F a a * Real.sqrt (length F a a) :=
  potential_bounds F le_rfl ha

example (C : IntegralCuts F) {b : ℕ} (hb : b ≤ n + 1) (hpos : 0 < b) :
    NeighborSampling.cellMass (C.block (Nat.zero_le b) hb) ⟨0, by omega⟩ = F.mass 0 :=
  C.cellMass_eq (Nat.zero_le b) hb _ le_rfl hpos

example (C : IntegralCuts F) {a : ℕ} (ha : a ≤ n) :
    NeighborSampling.cellMass (C.block (show a ≤ n + 1 by omega) le_rfl)
      ⟨n, by omega⟩ = F.mass n :=
  C.cellMass_eq (by omega) le_rfl _ ha (by omega)

#print axioms sum_mass
#print axioms length_split
#print axioms potential_split
#print axioms potential_bounds
#print axioms central_contraction
#print axioms central_small_lower
#print axioms erasure
#print axioms containing_unique
#print axioms IntegralCuts.cellMass_eq
#print axioms IntegralCuts.cellMass_outside
#print axioms IntegralCuts.sum_cell_potential
#print axioms IntegralCuts.auxiliary_mean
#print axioms IntegralCuts.auxiliary_second_moment
#print axioms IntegralCuts.central_coordinates
#print axioms IntegralCuts.sampledErasure
end MonoidProduct.Tropical.NeighborBlockGeometry.Checks
