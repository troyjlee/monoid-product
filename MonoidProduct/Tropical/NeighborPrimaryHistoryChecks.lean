import MonoidProduct.Tropical.NeighborPrimaryHistory

set_option linter.style.header false

namespace MonoidProduct.Tropical.NeighborPrimaryHistoryChecks
open MonoidProduct.Tropical.NeighborPrimaryHistory
open MonoidProduct.Tropical.NeighborPotential

-- A single-block host has no neighbor payloads.
example : history 0 1 (fun _ : Unit => (0 : Fin 1))
    (fun _ _ => true) () = (((0, true), none), none) := by decide

-- The vertex of an unresolved neighbor is not silently erased.
example : ¬ terminal (fun b : Bool => b = true) (fun _ _ => False)
    (history 0 3 (fun _ : Unit => (1 : Fin 3))
      (fun _ i => decide (i = 0)) ()) := by
  simp [terminal, history, pivotAnswer, leftAnswer, rightAnswer]

example : pathFlag 0 1 (fun i => i = 0) (fun _ => False) :=
  Or.inl ⟨0, by omega, by omega, rfl⟩

-- End erasures decrease the rank even when a child is empty.
example : 0 - 0 < 3 - 0 ∧ 3 - (0 + 1) < 3 - 0 := child_rank (by omega) (by omega)

-- A huge left neighbor is charged by its own square-root mass.
example : rootLoad (fun i => if i = 0 then 10000 else 1) 1 1 = 101 := by
  norm_num [rootLoad, Real.sqrt_eq_iff_mul_self_eq]

end MonoidProduct.Tropical.NeighborPrimaryHistoryChecks

/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.terminal_history' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.terminal_history
/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.path_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.path_split
/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.path_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.path_erase
/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.child_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.child_rank
/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.paid_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.paid_history
/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.weighted_rootLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.weighted_rootLoad
/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.central_rootLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.central_rootLoad

/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.paid_descriptorHistory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.paid_descriptorHistory

/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.physical_child_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.physical_child_rank
/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.shared_child_sources' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.shared_child_sources
