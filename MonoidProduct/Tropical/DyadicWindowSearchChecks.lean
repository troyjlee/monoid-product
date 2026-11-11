import MonoidProduct.Tropical.DyadicWindowSearchCover

set_option linter.style.header false

/-! Executable and theorem-level regressions for exact first/last hull search
in public windows of the fixed original dyadic tree. -/

namespace MonoidProduct.DyadicWindowSearchChecks
open DyadicNode DyadicNode.WindowHullSearch

private def pairTest (u : DyadicNode 3) : Bool := decide (0 < u.height)
private def leftPair : DyadicNode 3 := ⟨1, 0, by decide, by decide⟩
private def secondPair : DyadicNode 3 := ⟨1, 1, by decide, by decide⟩
private def thirdPair : DyadicNode 3 := ⟨1, 2, by decide, by decide⟩
private def rightPair : DyadicNode 3 := ⟨1, 3, by decide, by decide⟩

-- The public enumeration and cover computation execute without classical choice.
example : (enumerate 3).length = 15 := by decide
example : (publicCover 3 0 8) = [root 3] := by decide
example : (publicCover 3 1 7).length = 4 := by decide

-- Whole-word first and last hulls are chosen by actual Boolean recursion.
example : first pairTest 0 8 = some leftPair := by decide
example : last pairTest 0 8 = some rightPair := by decide
example : firstViaCover pairTest 0 8 = some leftPair := by decide
example : lastViaCover pairTest 0 8 = some rightPair := by decide

-- Restricting to an unaligned window does not reconstruct or renumber nodes.
example : firstViaCover pairTest 1 7 = some secondPair := by decide
example : lastViaCover pairTest 1 7 = some thirdPair := by decide
example : first pairTest 1 7 = some secondPair := by decide
example : last pairTest 1 7 = some thirdPair := by decide

-- The one wholly contained hull is both the first and last, even when the
-- public window intersects two excluded neighboring hulls.
example : firstViaCover pairTest 1 5 = some secondPair := by decide
example : lastViaCover pairTest 1 5 = some secondPair := by decide

-- Empty, reversed, singleton, and no-mark windows return none.
example : firstViaCover pairTest 4 4 = none := by decide
example : lastViaCover pairTest 5 2 = none := by decide
example : firstViaCover pairTest 1 2 = none := by decide
example : lastViaCover (fun _ : DyadicNode 3 => false) 0 8 = none := by decide
example : firstViaCover (fun _ : DyadicNode 0 => false) 0 1 = none := by decide

-- Only the public cover is tested if it is entirely false. When a true tile
-- is selected, both child tests on each visited level are included.
example : (firstCoverTrace pairTest 0 8).length = 7 := by decide
example : (lastCoverTrace pairTest 0 8).length = 7 := by decide
example : (firstCoverTrace pairTest 1 7).length = 6 := by decide
example : (lastCoverTrace pairTest 1 7).length = 6 := by decide
example : (firstCoverTrace (fun _ : DyadicNode 3 => false) 0 8).length = 1 := by decide

-- The same public-window detector checks absence before and after a candidate.
example : firstViaCover pairTest 1 secondPair.lo = none := by decide
example : lastViaCover pairTest thirdPair.hi 7 = none := by decide

-- Actual pure-product saturation supplies the structural premises, leaving
-- only the explicit Boolean exactness interface as an access assumption.
example {σ : Type} [Fintype σ] [DecidableEq σ] {k L : ℕ}
    {letter : σ → TMat (k + 4)} (hL : ∀ z, IsPure (letter z))
    (x : Fin (2 ^ L) → σ) (τ : ℝ) (test : DyadicNode L → Bool)
    (htest : ∀ u, test u = true ↔ Saturated letter x τ u)
    (a b : ℕ) (u : DyadicNode L) :
    (firstViaCover test a b = some u ↔ First (Saturated letter x τ) a b u) ∧
      (lastViaCover test a b = some u ↔ Last (Saturated letter x τ) a b u) :=
  saturated_cover_search_spec hL x τ test htest a b u

-- The list trace, rather than a finset collapsing repeated tests, is charged.
example (test : DyadicNode 3 → Bool) :
    ((firstCoverTrace test 1 7).map (fun u => Real.sqrt (u.positions.card : ℝ))).sum ≤
      16 * Real.sqrt 6 := by
  simpa only [card_window 1 7 (by decide : 7 ≤ 2 ^ 3), Nat.reduceSub, Nat.cast_ofNat]
    using firstCoverTrace_sqrt_bound test 1 7

#print axioms mem_enumerate
#print axioms first_eq_some_iff
#print axioms last_eq_some_iff
#print axioms publicMaximalTest_eq_true_iff
#print axioms firstViaCover_eq_some_iff
#print axioms lastViaCover_eq_some_iff
#print axioms firstViaCover_none_iff
#print axioms lastViaCover_none_iff
#print axioms firstCoverTrace_sqrt_bound
#print axioms lastCoverTrace_sqrt_bound
#print axioms saturated_cover_search_spec
#print axioms first_valid_iff_detector
#print axioms last_valid_iff_detector

end MonoidProduct.DyadicWindowSearchChecks
