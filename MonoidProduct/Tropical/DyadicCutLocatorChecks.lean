import MonoidProduct.Tropical.DyadicCutLocator
import MonoidProduct.Tropical.DyadicGaps
set_option linter.style.header false

/-! Regression checks for crossing-cut geometry and the canonical maximal
cover, including the outside cuts and a nonaligned public window. -/

namespace MonoidProduct.DyadicCutLocatorChecks
open DyadicNode

-- The full root crosses an interior cut, using original physical positions.
example : (root 2).Crosses 2 := by
  refine ⟨0, 2, ?_, ?_, by decide, by decide⟩ <;> simp

-- Outside cuts have no crossing node, including at singleton size.
example (u : DyadicNode 0) : ¬ u.Crosses 0 ∧ ¬ u.Crosses 1 :=
  not_crosses_outer u

-- A crossing scan cannot contain two different nodes at one height.
example {u v : DyadicNode 4} (hu : u.Crosses 7) (hv : v.Crosses 7)
    (he : u.height = v.height) : u = v :=
  eq_of_crosses_of_height_eq hu hv he

-- Length caps keep every queried original position within the local window.
example {u : DyadicNode 4} (hu : u.Crosses 7) (hsize : 2 ^ u.height ≤ 4)
    {i : Fin 16} (hi : i ∈ u.positions) : i.val < 11 ∧ 7 < i.val + 4 :=
  crossing_support_local hu hsize hi

-- Empty and reversed windows have no nonempty dyadic tile.
example : maximalCover (window 3 4 4) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  have hs := (mem_maximalCover.mp hu).1
  obtain ⟨i, hi⟩ := u.positions_nonempty
  have hw := mem_window.mp (hs hi)
  omega

example : maximalCover (window 3 5 2) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  have hs := (mem_maximalCover.mp hu).1
  obtain ⟨i, hi⟩ := u.positions_nonempty
  have hw := mem_window.mp (hs hi)
  omega

-- An unaligned window is covered in original coordinates, not a rebuilt tree.
example : (maximalCover (window 3 1 7)).biUnion positions = window 3 1 7 :=
  biUnion_maximalCover _

example : (∑ u ∈ maximalCover (window 3 1 7), Real.sqrt (u.positions.card : ℝ)) ≤
    8 * Real.sqrt 6 := by
  simpa using (maximalCover_sum_sqrt_length_le (L := 3) 1 7 (by decide))

end MonoidProduct.DyadicCutLocatorChecks
