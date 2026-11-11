import MonoidProduct.Tropical.PaidAuxiliaryCalls

set_option linter.style.header false

/-! Kernel regressions and exact axiom guards for paid auxiliary sampling. -/
namespace MonoidProduct.DyadicNode.PaidAuxiliaryCallsChecks
open PaidAuxiliaryCalls PaidBlockLocator Tropical

-- A one-cell host has no auxiliary randomness, even inside a larger seed table.
example (r : PublicCellSeeds.Seed 8) : pivot 7 1 (by omega) (by omega) r = 7 := by
  have h := (PublicCellSeeds.cell r 1 (by omega) (by omega)).isLt
  simp only [pivot]
  omega

-- A root-only marking returns both sentinels using the actual public-seed call.
example : (NodeProgram.run (fun u : DyadicNode 3 => decide (u.height = 3))
    (call 0 1 (by omega) (by omega) (root 3)
      (fun j : Fin 1 => (⟨0, by omega⟩ : Fin (j.val + 1))))).1 =
      (some .left, some .right) := by decide

-- Both boundary coordinates, including sentinels, determine the full mass.
example : mass (L := 3) (some .left, some .right) = 8 := by
  norm_num [mass, Boundary.coordinate]

-- Default incomplete labels do not manufacture a nonzero observation.
example : observation (L := 3) 8 (none, none) = 0 := by
  simp [observation, mass]

end MonoidProduct.DyadicNode.PaidAuxiliaryCallsChecks

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.observation_determined' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.observation_determined
/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.mass_physical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.mass_physical
/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.cell_labels' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.cell_labels
/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.cell_observation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.cell_observation
/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.call_observation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.call_observation
/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.expected_trace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.expected_trace
/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.RetainedHost.index_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.RetainedHost.index_lt
/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.RetainedHost.contains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.RetainedHost.contains
/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.RetainedHost.expected_profile' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.RetainedHost.expected_profile
/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.widthFour_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.widthFour_supported
/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.saturation_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.saturation_supported
