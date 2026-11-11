import MonoidProduct.Tropical.DyadicScans

set_option linter.style.header false

/-! Executable regressions for the original-tree exact crossing procedure.
All concrete tests use kernel reduction (`decide`), not native axioms. -/

namespace MonoidProduct.DyadicScansChecks

open DyadicNode

-- An unaligned cut enumerates its original ancestor chain in increasing height.
example : (crossingNodes 3 3 8).map (fun u => (u.height, u.prefix)) =
    [(1, 1), (2, 0), (3, 0)] := by decide

-- A cap truncates by original length, not the number of tested nodes.
example : (crossingNodes 3 3 2).map (fun u => (u.height, u.prefix)) = [(1, 1)] := by
  decide

-- An aligned cut can skip several heights in the original tree.
example : (crossingNodes 3 4 8).map (fun u => (u.height, u.prefix)) = [(3, 0)] := by
  decide

-- Outside cuts, zero caps, and singleton trees have empty crossing lists.
example : crossingNodes 3 0 8 = [] := by decide
example : crossingNodes 3 8 8 = [] := by decide
example : crossingNodes 3 9 8 = [] := by decide
example : crossingNodes 3 3 0 = [] := by decide
example : crossingNodes 0 0 1 = [] := by decide
example : crossingNodes 0 1 1 = [] := by decide

-- Marking all nodes of height at least two is hereditary with unmarked leaves.
private def mark (u : DyadicNode 3) : Bool := decide (2 ≤ u.height)

private theorem mark_hereditary : Hereditary (fun u : DyadicNode 3 => 2 ≤ u.height) :=
  fun _ _ h hs => hs.trans h.1

private theorem mark_leaves : ∀ u : DyadicNode 3, u.height = 0 → ¬ 2 ≤ u.height := by
  intro u hu
  omega

-- The first true node has two false children and is returned.
example : (scanCrossing mark 3 8).map (fun u => (u.height, u.prefix)) = some (2, 0) := by
  decide

-- A true child disqualifies the first true crossing parent, not merely this cap.
example : scanCrossing mark 4 8 = none := by decide

-- The height cap may exclude all marked nodes.
example : scanCrossing mark 3 2 = none := by decide

-- No marked nodes means a complete negative scan.
example : scanCrossing (L := 3) (fun _ => false) 3 8 = none := by decide

-- Trace multiplicities are intentional: (1,1) is retested as a child.
example : (crossingTestTrace mark 3 8).map (fun u => (u.height, u.prefix)) =
    [(1, 1), (2, 0), (1, 0), (1, 1)] := by decide

example : (crossingTestTrace (L := 3) (fun _ => false) 3 8).map
    (fun u => (u.height, u.prefix)) = [(1, 1), (2, 0), (3, 0)] := by decide

-- The generic exact API discharges first-true internally.
example (u : DyadicNode 3) : scanCrossing mark 3 8 = some u ↔
    u.Crosses 3 ∧ 2 ^ u.height ≤ 8 ∧ DyadicNode.Minimal (fun v => 2 ≤ v.height) u :=
  scanCrossing_eq_some_iff mark (fun _ => by simp [mark]) mark_hereditary mark_leaves u

example : scanCrossing mark 4 8 = none ↔
    ¬ ∃ u : DyadicNode 3, u.Crosses 4 ∧ 2 ^ u.height ≤ 8 ∧
      DyadicNode.Minimal (fun v => 2 ≤ v.height) u :=
  scanCrossing_eq_none_iff mark (fun _ => by simp [mark]) mark_hereditary mark_leaves

example : ((crossingTestTrace mark 3 8).map
    fun u => Real.sqrt ((2 : ℝ) ^ u.height)).sum ≤ 10 * Real.sqrt 8 :=
  crossingTestTrace_sqrt_bound mark 3 8

#print axioms scanCrossing_eq_some_iff
#print axioms scanCrossing_eq_none_iff
#print axioms crossingTestTrace_sqrt_bound
#print axioms crossingTestTrace_support_local
#print axioms scanCrossing_saturated_eq_some_iff

end MonoidProduct.DyadicScansChecks
