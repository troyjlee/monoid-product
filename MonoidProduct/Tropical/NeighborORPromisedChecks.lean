import MonoidProduct.Tropical.NeighborORPromised

set_option linter.style.header false

/-! Regressions for promises that cannot be silently totalized. -/
namespace MonoidProduct.Tropical.NeighborORPromisedChecks
open NeighborORPromised NeighborORContinuation NeighborORPreparation

-- Empty promises need no vectors regardless of the unpromised Boolean target.
example (read : Bool → Unit → Unit) :
    (zeroFamily : Family Bool Unit).FeasibleOn read (fun _ => False) id := by
  intro x y hx
  exact hx.elim

-- The original off-promise input has zero load; no membership query is charged.
example : (extend (fun b : Bool => b = true)
    (zeroFamily : Family {b : Bool // b = true} Unit)).load false = 0 := by
  exact extend_load_invalid _ _ false Bool.false_ne_true

-- A zero promised factor is not promoted to a total solver for different outputs.
example : ¬ (zeroFamily : Family Bool Unit).FeasibleOn (fun _ _ => ())
    (fun _ => True) id := by
  intro h
  have he := h true false trivial trivial rfl rfl
  simp [Family.cross] at he

end MonoidProduct.Tropical.NeighborORPromisedChecks

/-- info: 'MonoidProduct.Tropical.NeighborORPromised.extend_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPromised.extend_cross

/-- info: 'MonoidProduct.Tropical.NeighborORPromised.extend_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPromised.extend_load

/-- info: 'MonoidProduct.Tropical.NeighborORPromised.extend_load_invalid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPromised.extend_load_invalid

/-- info: 'MonoidProduct.Tropical.NeighborORPromised.extend_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPromised.extend_feasible

/-- info: 'MonoidProduct.Tropical.NeighborORPromised.branchFamily_constraint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPromised.branchFamily_constraint

/-- info: 'MonoidProduct.Tropical.NeighborORPromised.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPromised.step

/-- info: 'MonoidProduct.Tropical.NeighborORPromised.family_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPromised.family_exists

/-- info: 'MonoidProduct.Tropical.NeighborORPromised.root_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPromised.root_profile
