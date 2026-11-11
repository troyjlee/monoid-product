import MonoidProduct.Tropical.DyadicMidpointClipping

set_option linter.style.header false

/-!
Kernel-reduced regressions for capped original-tree midpoint searches.
The examples test strict-left/inclusive-right ownership, endpoint candidates,
original-coordinate ordering, cap rejection, empty windows, clipping, and the
actual explicit program interpreter. No `native_decide` axiom is used.
-/

namespace MonoidProduct.DyadicMidpointChecks

open DyadicNode DyadicNode.MidpointHullSearch

private def mark (u : DyadicNode 4) : Bool := decide (2 ≤ u.height)

private theorem hereditary : Hereditary (fun u : DyadicNode 4 => 2 ≤ u.height) :=
  fun _ _ h hs => hs.trans h.1

private theorem no_leaves : ∀ u : DyadicNode 4, u.height = 0 → ¬ 2 ≤ u.height := by
  intro u hu
  omega

-- Whole-window first and last in original coordinates.
example : (firstCapped mark 0 16 64).map (fun u => (u.height, u.prefix)) = some (2, 0) := by
  decide
example : (lastCapped mark 0 16 64).map (fun u => (u.height, u.prefix)) = some (2, 3) := by
  decide

-- Neither hull is whole in [2,6), so exact endpoint crossing is essential.
-- Midpoint 2 is excluded, midpoint 6 included: both directions return [4,8).
example : (firstCapped mark 2 6 16).map (fun u => (u.height, u.prefix)) = some (2, 1) := by
  decide
example : (lastCapped mark 2 6 16).map (fun u => (u.height, u.prefix)) = some (2, 1) := by
  decide
example : WindowHullSearch.firstViaCover mark 2 6 = none := by decide

-- Two crossing candidates and a distinct whole-window candidate are compared.
example : (candidates false mark 1 11 40).map (fun u => (u.height, u.prefix)) =
    [(2, 1), (2, 0), (2, 2)] := by decide
example : (firstCapped mark 1 11 40).map (fun u => (u.height, u.prefix)) = some (2, 0) := by
  decide
example : (lastCapped mark 1 11 40).map (fun u => (u.height, u.prefix)) = some (2, 2) := by
  decide

-- The same hull may be returned by both endpoint scans; it is not a new hull.
example : (candidates false mark 1 3 8).map (fun u => (u.height, u.prefix)) =
    [(2, 0), (2, 0)] := by decide
example : (firstCapped mark 1 3 8).map (fun u => (u.height, u.prefix)) = some (2, 0) := by
  decide

-- Cap rejection, empty/reversed windows, and an entirely unmarked word.
example : firstCapped mark 1 3 2 = none := by decide
example : firstCapped mark 6 6 0 = none := by decide
example : lastCapped mark 7 3 0 = none := by decide
example : firstCapped (L := 4) (fun _ => false) 0 16 64 = none := by decide
example : firstCapped (L := 0) (fun _ => false) 0 1 4 = none := by decide

-- The explicit finite program has the same boundary-sensitive result.
example : ((NodeProgram.run mark (program false 4 2 6 16)).1).map
    (fun u => (u.height, u.prefix)) = some (2, 1) := by decide
example : (NodeProgram.run mark (program true 4 1 11 40)).2 =
    trace true mark 1 11 40 := by decide

-- Clipping before [12,16) removes it but retains the preceding [8,12) hull.
example : (lastCapped mark 0 (min 16 12) 64).map
    (fun u => (u.height, u.prefix)) = some (2, 2) := by decide
-- If the known last hull is the root, its start is zero and none remain.
example : firstCapped (L := 3) (fun u => decide (u.height = 3)) 0 (min 8 0) 32 = none := by
  decide

-- The cap-width hypothesis is deliberate. A too-small cap can hide a later
-- small hull behind an oversized whole-window first hull.
private def mixedMark (u : DyadicNode 4) : Bool :=
  decide ((u.lo = 0 ∧ 8 ≤ u.hi) ∨ (u.lo ≤ 8 ∧ 10 ≤ u.hi))
private def smallHull : DyadicNode 4 := ⟨1, 4, by decide, by decide⟩
example : firstCapped mixedMark 0 16 2 = none := by decide
example : WindowHullSearch.minimalTest mixedMark smallHull = true := by decide
example : fitsTest 0 16 2 smallHull = true := by decide

-- Generic correctness is intrinsic, not a supplied-candidate-family promise.
example (u : DyadicNode 4) : search false mark 2 6 16 = some u ↔
    Extreme false (fun v => 2 ≤ v.height) 2 6 16 u :=
  search_eq_some_iff mark (fun _ => by simp [mark]) hereditary no_leaves false 2 6 16
    (by decide) u

example : (((NodeProgram.run mark (program true 4 2 6 16)).2).map
    (fun u => Real.sqrt (u.positions.card : ℝ))).sum ≤ 56 * Real.sqrt 4 := by
  simpa using program_four_width_sqrt_bound true mark 2 6

#print axioms fits_contained_or_crosses
#print axioms candidates_cover
#print axioms search_eq_some_iff
#print axioms search_eq_none_iff
#print axioms search_saturated_eq_some_iff
#print axioms run_program
#print axioms program_eq_some_iff
#print axioms program_four_width_sqrt_bound
#print axioms eligible_clip_iff
#print axioms search_clip_of_lastCover
#print axioms clipped_program_four_width_sqrt_bound

end MonoidProduct.DyadicMidpointChecks
