import MonoidProduct.Tropical.PaidBlockDoublingProfiles

set_option linter.style.header false

namespace MonoidProduct.DyadicNode.PaidBlockLocator

-- With a constantly false oracle, radius one misses the right sentinel.
example : complete (NodeProgram.run (fun _ => false) (doublingRound 2 1 4 0)).1 = false := by
  decide

-- Radius two reaches both sentinels, so the third round is never queried.
example : complete (NodeProgram.run (fun _ => false) (doublingRound 2 1 4 1)).1 = true := by
  decide

example : NodeProgram.run (fun _ => false) (doubling 2 1 4) =
    NodeProgram.run (fun _ => false) (doublingFrom 2 1 4 0 2) := by
  exact run_doublingFrom_truncate _ 1 4 0 1 3 (by omega) (by decide)

example : complete (NodeProgram.run (fun _ => true) (doubling 3 4 8)).1 = true :=
  doubling_complete _ _ _ (by norm_num)

#print axioms run_doublingFrom_succ
#print axioms final_round_complete
#print axioms doublingRound_sqrt_bound
#print axioms doubling_complete
#print axioms doublingFrom_sqrt_sum
#print axioms run_doublingFrom_truncate
#print axioms doublingFrom_first_success
#print axioms doubling_sqrt_bound_of_success
#print axioms doubling_sqrt_bound
#print axioms doubling_profile_of_success
#print axioms doubling_profile_of_mass_radius
#print axioms exists_success_radius_le_mass
#print axioms saturation_doubling_profile_of_success
#print axioms widthFour_doubling_profile_of_success

end MonoidProduct.DyadicNode.PaidBlockLocator
