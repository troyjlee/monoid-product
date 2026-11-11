import MonoidProduct.Tropical.NeighborContinuationCases

set_option linter.style.header false

/-! Regression and axiom checks for original-host continuation cases. -/

/-- info: 'MonoidProduct.Tropical.NeighborContinuationCases.large_continuation_load' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.NeighborContinuationCases.large_continuation_load

/-- info: 'MonoidProduct.Tropical.NeighborContinuationCases.edge_erasure_large' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.NeighborContinuationCases.edge_erasure_large

/-- info: 'MonoidProduct.Tropical.NeighborContinuationCases.right_single_load' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.NeighborContinuationCases.right_single_load

/-- info: 'MonoidProduct.Tropical.NeighborContinuationCases.left_single_load' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.NeighborContinuationCases.left_single_load

/-- info: 'MonoidProduct.Tropical.NeighborContinuationCases.terminal_load' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.NeighborContinuationCases.terminal_load

/-- info: 'MonoidProduct.Tropical.NeighborContinuationCases.empty_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.NeighborContinuationCases.empty_load

/-- info: 'MonoidProduct.Tropical.NeighborContinuationCases.sampled_two_child_saved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.NeighborContinuationCases.sampled_two_child_saved

open MonoidProduct.Tropical
open PhysicalBlocks NeighborBlockGeometry NeighborContinuationCases

-- Empty inputs and overlapping physical supports require no artificial child.
example {n : ℕ} (F : HullFamily n) (a : ℕ) (B : ℝ) :
    (NeighborORPreparation.zeroFamily : NeighborORContinuation.Family Unit (Fin 1)).load () =
      ReciprocalWeightBudget.budget B (length F a a) (potential F a a) :=
  empty_load a B ()

-- Actual retained endpoints, including empty children, determine both states.
example (a b p q : ℕ) :
    NeighborLocalAlgorithm.children (a, b) (p, q) = ((a, p), (q, b)) := rfl
