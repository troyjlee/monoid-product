import MonoidProduct.Tropical.NeighborAuxiliaryLedger
set_option linter.style.header false

/-! # Regressions and axiom checks for actual child-cell sampling -/
namespace MonoidProduct.Tropical.NeighborAuxiliaryLedger.Checks
open PhysicalBlocks NeighborBlockGeometry
open scoped BigOperators
variable {n : ℕ} {F : HullFamily n} {C : IntegralCuts F} (H K : Host C)

example : ∑ s, weight H K s = 1 := weight_total H K
example : (∑ s, weight H K s * H.sample s.1) =
    H.pot / (H.mass * Real.sqrt H.mass) :=
  (marginal_left H K H.sample).trans H.mean
example (p : H.Cell) : sample H H (p, p) 0 = sample H H (p, p) 1 := rfl

/--
info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.Host.mean'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Host.mean
/--
info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.Host.second'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Host.second
/--
info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.Host.locator_load'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Host.locator_load
/--
info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.weight_total'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weight_total
/--
info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.sample_mean'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sample_mean
/--
info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.sample_second'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sample_second
/--
info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.continuation_saved'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuation_saved
/--
info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.sampled_balance'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sampled_balance
/--
info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.sampled_continuation_saved'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sampled_continuation_saved
end MonoidProduct.Tropical.NeighborAuxiliaryLedger.Checks
