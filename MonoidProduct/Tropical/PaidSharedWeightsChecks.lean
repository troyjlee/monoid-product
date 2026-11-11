import MonoidProduct.Tropical.PaidSharedWeights

set_option linter.style.header false

/-! Exact axiom guards and arbitrary-label regressions for public shared weights. -/

/-- info: 'MonoidProduct.DyadicNode.PaidSharedWeights.clip_range' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSharedWeights.clip_range
/-- info: 'MonoidProduct.DyadicNode.PaidSharedWeights.clip_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSharedWeights.clip_eq
/-- info: 'MonoidProduct.DyadicNode.PaidSharedWeights.observations_range' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSharedWeights.observations_range
/-- info: 'MonoidProduct.DyadicNode.PaidSharedWeights.observations_disabled' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSharedWeights.observations_disabled
/-- info: 'MonoidProduct.DyadicNode.PaidSharedWeights.weights_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSharedWeights.weights_pos
/-- info: 'MonoidProduct.DyadicNode.PaidSharedWeights.weights_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSharedWeights.weights_eq
/-- info: 'MonoidProduct.DyadicNode.PaidSharedWeights.observations_outputs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSharedWeights.observations_outputs
/-- info: 'MonoidProduct.DyadicNode.PaidSharedWeights.lengths_reached' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSharedWeights.lengths_reached
/-- info: 'MonoidProduct.DyadicNode.PaidSharedWeights.observations_reached' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSharedWeights.observations_reached
/-- info: 'MonoidProduct.DyadicNode.PaidSharedWeights.weights_reached' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSharedWeights.weights_reached

namespace MonoidProduct.DyadicNode.PaidSharedWeightsChecks
open PaidBlockLocator PaidSharedWeights

-- Both disabled locator outputs yield zero, for any retained descriptor.
example {L : ℕ} (lo m : ℕ) (d : Boundary L × Boundary L) :
    observations lo m d ((none, none), (none, none)) = fun _ => 0 :=
  observations_disabled lo m d

-- Arbitrary incompatible auxiliary outcomes still give positive weights.
example {L : ℕ} (lo m : ℕ) (d : Boundary L × Boundary L)
    (a : Labels L) (j : Fin 2) : 0 < weights lo m d a j :=
  weights_pos lo m d a j

-- Whole-host erasure uses the positive fallback, even with spurious raw labels.
example (a : Labels 3) (j : Fin 2) :
    weights 0 8 (Boundary.left, Boundary.right) a j = 1 := by
  simp [weights, lengths, Boundary.coordinate]

-- Overlarge and negative decoded statistics cannot break positivity.
example : clip 9 = 1 ∧ clip (-3) = 0 := by norm_num [clip]

-- Reversing the auxiliary boundary pair gives zero rather than an unsafe weight.
example : observations (L := 3) 0 8 (Boundary.right, Boundary.left)
    ((some Boundary.right, some Boundary.left), (none, none)) = fun _ => 0 := by
  funext j
  fin_cases j <;> norm_num [observations, PaidAuxiliaryCalls.observation,
    PaidAuxiliaryCalls.mass, Boundary.coordinate, clip]

end MonoidProduct.DyadicNode.PaidSharedWeightsChecks
