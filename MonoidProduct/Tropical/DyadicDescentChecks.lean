import MonoidProduct.Tropical.DyadicSearchPrograms
set_option linter.style.header false

/-! Executable regression checks for original-tree hierarchical descents and
their eager two-child test traces. -/

namespace MonoidProduct.DyadicDescentChecks
open DyadicNode

private def positiveHeight (u : DyadicNode 3) : Bool := decide (0 < u.height)
private def firstPair : DyadicNode 3 := ⟨1, 0, by decide, by decide⟩
private def lastPair : DyadicNode 3 := ⟨1, 3, by decide, by decide⟩

-- The first and last pair are genuinely selected by recursive Boolean tests.
example : descendLeft positiveHeight 3 (root 3) = firstPair := by decide
example : descendRight positiveHeight 3 (root 3) = lastPair := by decide

-- Every visited internal node tests both children, including at the final hull.
example : (descentTrace positiveHeight 3 (root 3)).length = 6 := by decide
example : (descentRightTrace positiveHeight 3 (root 3)).length = 6 := by decide

-- Zero fuel does not pretend to find a minimal hull.
example : descendLeft positiveHeight 0 (root 3) = root 3 := rfl

-- A marked parent with no marked child terminates without descending further.
example : descendLeft (fun u : DyadicNode 3 => decide (u.height = 3)) 3 (root 3) =
    root 3 := by decide

-- Original addresses remain confined to the starting subtree.
example {v : DyadicNode 3} (hv : v ∈ descentTrace positiveHeight 3 (root 3)) :
    v.Below (root 3) := descentTrace_below positiveHeight 3 (root 3) hv

-- Soundness specializes to the actual pure-word saturation predicate.
example {σ : Type} [Fintype σ] [DecidableEq σ] {k L : ℕ}
    {letter : σ → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (x : Fin (2 ^ L) → σ) (τ : ℝ) (test : DyadicNode L → Bool)
    (htest : ∀ u, test u = true ↔ Saturated letter x τ u)
    (u : DyadicNode L) (hu : Saturated letter x τ u) :
    MinimalSaturated letter x τ (descendLeft test u.height u) :=
  descendLeft_minimal test htest (saturated_hereditary hL x τ)
    (not_saturated_leaf hL x τ) u.height u le_rfl hu


-- Instrumented programs return the same canonical nodes, with exact eager calls.
example : (NodeProgram.run positiveHeight (descendLeftProgram 3 (root 3))).1 =
    firstPair := by decide
example : (NodeProgram.run positiveHeight (descendRightProgram 3 (root 3))).2.length =
    6 := by decide

-- The cut program records the first true parent and both children once here.
example : (NodeProgram.run positiveHeight (crossingProgram 3 1 2)).1 = some firstPair :=
  by decide
example : (NodeProgram.run positiveHeight (crossingProgram 3 1 2)).2.length = 3 :=
  by decide

-- Public-cover selection is instrumented, so its charge does not omit those tests.
example : (NodeProgram.run positiveHeight
    (WindowHullSearch.firstCoverProgram 3 1 7)).1 =
      some (⟨1, 1, by decide, by decide⟩ : DyadicNode 3) := by decide
example : (NodeProgram.run positiveHeight
    (WindowHullSearch.lastCoverProgram 3 1 7)).1 =
      some (⟨1, 2, by decide, by decide⟩ : DyadicNode 3) := by decide

end MonoidProduct.DyadicDescentChecks
