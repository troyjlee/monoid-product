import MonoidProduct.Tropical.NeighborGatedContinuation
set_option linter.style.header false

/-! Kernel regressions for zero-query large-erasure observations. -/
namespace MonoidProduct.Tropical.NeighborGatedContinuationChecks
open PhysicalBlocks NeighborBlockGeometry NeighborAuxiliaryLedger NeighborGatedContinuation
variable {n N : ℕ} {F : HullFamily n} {C : IntegralCuts F}
    (H K : Host C) (hH : C.cut H.right - C.cut H.left ≤ N)
    (hK : C.cut K.right - C.cut K.left ≤ N)

-- Changing the auxiliary seed cannot change a skipped observation.
example (r s : PublicCellSeeds.Seed N) :
    observations false H K hH hK r = observations false H K hH hK s := by
  rw [observations_false, observations_false]

-- Both skipped coordinates are the public constant zero.
example (r : PublicCellSeeds.Seed N) :
    observations false H K hH hK r 0 = 0 ∧
      observations false H K hH hK r 1 = 0 := by
  rw [observations_false]
  exact ⟨rfl, rfl⟩

end MonoidProduct.Tropical.NeighborGatedContinuationChecks

/-- info: 'MonoidProduct.Tropical.NeighborGatedContinuation.observations_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborGatedContinuation.observations_false

/-- info: 'MonoidProduct.Tropical.NeighborGatedContinuation.observations_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborGatedContinuation.observations_range

/-- info: 'MonoidProduct.Tropical.NeighborGatedContinuation.two_child_saved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborGatedContinuation.two_child_saved
