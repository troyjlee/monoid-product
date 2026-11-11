import MonoidProduct.Tropical.NeighborORPreparation

set_option linter.style.header false

/-! Exact-history preparation and terminal-fiber regression checks. -/
namespace MonoidProduct.Tropical.NeighborORPreparationChecks
open QuantumQueryComplexity NeighborORContinuation NeighborORPreparation

/-- Exact one-query history that records the sole physical Boolean bit. -/
def bitHistory : DualPairOn (fun (x : Bool) (_ : Unit) => x) Unit id where
  u _ _ _ := 1
  v _ _ _ := 1
  constraint x y := by simp

/-- Every exact bit history is terminal, so both label fibers have zero
continuation and opposite outputs cannot share a terminal label. -/
theorem terminal_fibers (h : Bool) :
    (zeroFamily : Family Bool Unit).FeasibleOn (fun x _ => x) (fun x => id x = h) id :=
  zeroFamily_terminal id h h (fun _ hx => hx)

/-- The actual preparation dual, without any Gram hypothesis, suffices when
all histories are terminal. -/
theorem all_terminal_constraint :
    (historyPrepared id bitHistory (fun _ => zeroFamily)).FeasibleOn
      (fun x _ => x) (fun _ => True) id :=
  historyPrepared_constraint id bitHistory (fun _ => zeroFamily) terminal_fibers

/-- Terminal continuation adds no query cost to the exact one-query history. -/
theorem all_terminal_load (x : Bool) :
    (historyPrepared id bitHistory (fun _ => zeroFamily)).load x = 1 := by
  rw [historyPrepared_load, zeroFamily_load]
  cases x <;> simp [Family.load, oriented, bitHistory]

/-- Two public seed summands use the same physical bit, but normalized mixing
preserves feasibility rather than counting that constraint twice. -/
theorem shared_source_seed_constraint :
    (seedMixture (fun (_ : Bool) => historyPrepared id bitHistory (fun _ => zeroFamily))
      (fun _ => 1 / 2)).FeasibleOn (fun x _ => x) (fun _ => True) id := by
  apply seedMixture_constraint _ _ (fun _ => by norm_num) _ id
    (fun _ => all_terminal_constraint)
  norm_num [Fintype.sum_bool]

/-- The actual mixed load is one, not the number of public seed summands. -/
theorem shared_source_seed_load (x : Bool) :
    (seedMixture (fun (_ : Bool) => historyPrepared id bitHistory (fun _ => zeroFamily))
      (fun _ => 1 / 2)).load x = 1 := by
  rw [seedMixture_load _ _ (fun _ => by norm_num)]
  simp [all_terminal_load]

#print axioms oriented_preparation_gram
#print axioms historyPrepared_constraint
#print axioms historyPrepared_load_le
#print axioms exists_historyPrepared
#print axioms zeroFamily_terminal
#print axioms seedHistoryPrepared_constraint
#print axioms seedHistoryPrepared_load_le
#print axioms all_terminal_constraint
#print axioms all_terminal_load
#print axioms shared_source_seed_constraint
#print axioms shared_source_seed_load

end MonoidProduct.Tropical.NeighborORPreparationChecks
