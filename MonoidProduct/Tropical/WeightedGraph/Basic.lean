import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Hasse

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
Adapted from QuantumQueryProblems.GraphCollision.Basic at 5be4aff2.

# The Boolean graph collision problem
-/

namespace MonoidProduct.Tropical.WeightedGraph

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A collision** [CGKLPZ26, Section 2]: an edge of `G` with both endpoints marked. -/
def HasCollision (G : SimpleGraph V) (x : V → Bool) : Prop :=
  ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true

instance (G : SimpleGraph V) [DecidableRel G.Adj] : DecidablePred (HasCollision G) :=
  fun x => by unfold HasCollision; infer_instance

/-- **The graph collision function** of the known graph `G`: `true` on positive inputs. -/
def graphCollision (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) : Bool :=
  decide (HasCollision G x)

/-- **The common neighbours** of `u` and `v`. For `u = v` these are the neighbours of `u`. -/
def commonNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Finset V :=
  G.neighborFinset u ∩ G.neighborFinset v

variable {G H H₁ H₂ : SimpleGraph V} [DecidableRel G.Adj]

/-- `graphCollision` decides `HasCollision`. -/
theorem graphCollision_eq_true_iff (x : V → Bool) :
    graphCollision G x = true ↔ HasCollision G x := by
  unfold graphCollision
  exact decide_eq_true_iff

end MonoidProduct.Tropical.WeightedGraph
