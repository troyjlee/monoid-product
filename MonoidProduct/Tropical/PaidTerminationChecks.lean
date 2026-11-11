import MonoidProduct.Tropical.PaidTermination

set_option linter.style.header false

/-! # Concrete paid terminal readout checks -/

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.reject_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.reject_vertex

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.reject_final_edge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.reject_final_edge

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.matrix_nonfinal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.matrix_nonfinal

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.matrix_final' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.matrix_final

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.nonfinal_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.nonfinal_correct

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.final_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.final_correct

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.matrix_of_valid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.matrix_of_valid

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.vertex_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.vertex_correct

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.edge_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.edge_correct

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.terminalBit_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.terminalBit_correct

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.supported_terminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.supported_terminal

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.shared_terminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.shared_terminal

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.original_path_erase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.original_path_erase

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.shared_children_and_terminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.shared_children_and_terminal

open MonoidProduct MonoidProduct.Tropical MonoidProduct.DyadicNode
open PaidTermination PaidAllDescriptorPayload

example {L : ℕ} : matrix (.inl none : Output L) = none := rfl

example {L n : ℕ} : matrix (.inr ⟨n, none⟩ : Output L) = none := rfl

example {L : ℕ} (τ : ℝ) : ¬ vertex τ (.inl none : Output L) := reject_vertex τ

example {L : ℕ} (τ : ℝ) :
    terminalBit τ (((((), .inl none), none), none) :
      NeighborPrimaryHistory.DescriptorHistory Unit (Output L)) = false := by
  simp [terminalBit, NeighborPrimaryHistory.terminal, vertex, matrix]
