import MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds
set_option linter.style.header false

/-! # Common public-seed regressions and axiom checks -/
namespace MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.Checks
open PhysicalBlocks NeighborBlockGeometry NeighborAuxiliaryLedger
variable {n N : ℕ} {F : HullFamily n} {C : IntegralCuts F}
  (H : Host C) (hH : C.cut H.right - C.cut H.left ≤ N)

-- Equal-length equal hosts reuse exactly the same coordinate; independence is unnecessary.
example (r : PublicCellSeeds.Seed N) :
    observations H H hH hH r 0 = observations H H hH hH r 1 := rfl

/--
info: 'MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.host_marginal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms host_marginal
/--
info: 'MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.observe_mean'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms observe_mean
/--
info: 'MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.observe_second'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms observe_second
/--
info: 'MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.locator_load'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms locator_load
/--
info: 'MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.observations_mean'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms observations_mean
/--
info: 'MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.observations_second'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms observations_second
/--
info: 'MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.continuation_saved'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuation_saved
/--
info: 'MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.sampled_continuation_saved'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sampled_continuation_saved
/--
info: 'MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.pair_locator_load'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pair_locator_load

end MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.Checks
