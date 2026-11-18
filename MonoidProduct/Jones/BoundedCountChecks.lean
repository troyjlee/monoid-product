/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.BoundedCount

/-!
# Regression checks for the bounded count

The monoid `Q = ZMod 2 × ZMod 2` has the orthogonal idempotents `a = (1, 0)` and `b = (0, 1)`,
with `a b = b a = 0`.  The word `a b a` has the two overlapping minimal zero intervals `[0, 2)`
and `[1, 3)` (`overlap_minimalSet`).

* Restarting the search just after the start of the first interval finds the second one
  (`overlap_minimalSet_one`); restarting after its end, as `b + 1` would, finds none
  (`overlap_minimalSet_two`).  This is the manuscript's "search again on the suffix starting at
  `a+1`, not at `b+1`".
* The exact search with budget `3` returns both intervals; with budget `2` it reports "at least
  two" (`overlap_collectSpec_three`, `overlap_collectSpec_two`), and so does the bounded-count
  target (`overlap_target_three`, `overlap_target_two`).
-/

namespace MonoidProduct.Jones.BoundedCountChecks

open QuotientSearch

/-- The two orthogonal idempotents and the identity. -/
def overlapLetter : Fin 3 → ZMod 2 × ZMod 2 := ![(1, 0), (0, 1), (1, 1)]

/-- The word `a b a`. -/
def overlapWord : Fin 3 → Fin 3 := ![0, 1, 0]

theorem overlap_minimalSet :
    minimalSet overlapLetter overlapWord 0 = {(0, 2), (1, 3)} := by
  ext e
  rw [mem_minimalSet, QuotientSearch.minimal_iff]
  revert e
  decide

theorem overlap_minimalSet_one :
    minimalSet overlapLetter overlapWord 1 = {(1, 3)} := by
  ext e
  rw [mem_minimalSet, QuotientSearch.minimal_iff]
  revert e
  decide

theorem overlap_minimalSet_two : minimalSet overlapLetter overlapWord 2 = ∅ := by
  ext e
  rw [mem_minimalSet, QuotientSearch.minimal_iff]
  revert e
  decide

theorem overlap_collectSpec_three :
    collectSpec overlapLetter overlapWord 3 0 = some {(0, 2), (1, 3)} := by
  rw [collectSpec_eq, overlap_minimalSet]
  rfl

theorem overlap_collectSpec_two : collectSpec overlapLetter overlapWord 2 0 = none := by
  rw [collectSpec_eq, overlap_minimalSet]
  rfl

theorem overlap_target_three :
    boundedCountTarget (MonoidHom.id _) overlapLetter 3 overlapWord =
      some (MonoidProduct.wordProd overlapLetter overlapWord) := by
  unfold boundedCountTarget
  rw [MonoidHom.coe_id, Function.id_comp, overlap_minimalSet]
  rfl

theorem overlap_target_two :
    boundedCountTarget (MonoidHom.id _) overlapLetter 2 overlapWord = none := by
  unfold boundedCountTarget
  rw [MonoidHom.coe_id, Function.id_comp, overlap_minimalSet]
  rfl

end MonoidProduct.Jones.BoundedCountChecks
