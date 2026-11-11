import MonoidProduct.Tropical.PhysicalBlocksLocator
set_option linter.style.header false

/-! Regressions for actual sources, midpoint ownership, the excluded known
last hull, and the one-block sentinel case. These are interval tests, not
query-algorithm simulations. -/

namespace MonoidProduct.Tropical.PhysicalBlocks.Checks

open HullFamily

private def threeHulls : HullFamily 2 where
  N := 12
  left i := if i = 0 then 1 else if i = 1 then 4 else 8
  right i := if i = 0 then 3 else if i = 1 then 6 else 9
  left_nonneg i _ := by split_ifs <;> norm_num
  nonempty i _ := by split_ifs <;> norm_num
  right_le i _ := by split_ifs <;> norm_num
  separated i j hij hj := by
    have hi : i ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> norm_num at *

-- The known final hull's midpoint 8.5 is absent. Its context is represented
-- by a last physical source ending at N=12 rather than at its hull endpoint.
example : threeHulls.logicalCut 0 = 0 ∧ threeHulls.logicalCut 1 = 2 ∧
    threeHulls.logicalCut 2 = 5 ∧ threeHulls.logicalCut 3 = 12 := by
  norm_num [logicalCut, HullFamily.midpoint, threeHulls]

example : threeHulls.physicalBlock 0 = Set.Ioc 0 3 ∧
    threeHulls.physicalBlock 1 = Set.Ioc 3 6 ∧
    threeHulls.physicalBlock 2 = Set.Ioc 6 12 := by
  norm_num [physicalBlock, physicalCut, threeHulls]

-- A pivot exactly at midpoint 5 belongs to the block on its left.
example : (5 : ℝ) ∈ threeHulls.logicalBlock 1 ∧
    (5 : ℝ) ∉ threeHulls.logicalBlock 2 := by
  norm_num [logicalBlock, logicalCut, HullFamily.midpoint, threeHulls]

example : threeHulls.mass 0 + threeHulls.mass 1 + threeHulls.mass 2 = 12 := by
  norm_num [mass, logicalCut, HullFamily.midpoint, threeHulls]

-- Sentinels cannot be returned before they are within the search window.
example : ¬ threeHulls.Eligible 5 1 0 ∧ ¬ threeHulls.Eligible 5 1 3 := by
  norm_num [Eligible, logicalCut, threeHulls]

example : threeHulls.NearestBrackets 5 3 1 2 := by
  apply threeHulls.containing_block_nearest (by omega)
  · norm_num [logicalBlock, logicalCut, HullFamily.midpoint, threeHulls]
  · norm_num [mass, logicalCut, HullFamily.midpoint, threeHulls]

private def singleHull : HullFamily 0 where
  N := 8
  left _ := 2
  right _ := 5
  left_nonneg _ _ := by norm_num
  nonempty _ _ := by norm_num
  right_le _ _ := by norm_num
  separated _ _ h h' := by omega

-- A prefix gap, known final hull, and following tail form one whole-word
-- source, with no unknown hull delimiter and mass exactly N.
example : singleHull.physicalBlock 0 = Set.Ioc 0 8 ∧ singleHull.mass 0 = 8 := by
  norm_num [physicalBlock, physicalCut, mass, logicalCut, singleHull]

example : ∃ t : ℕ, singleHull.mass 0 ≤ (2 : ℝ) ^ t ∧
    (2 : ℝ) ^ t ≤ 4 * singleHull.mass 0 ∧
    singleHull.NearestBrackets 4 ((2 : ℝ) ^ t) 0 1 := by
  apply singleHull.doubling_radius_suffices_unit_hull (by omega)
  · norm_num [logicalBlock, logicalCut, singleHull]
  · norm_num [hullLength, singleHull]

end MonoidProduct.Tropical.PhysicalBlocks.Checks

#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalBlocks_disjoint
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalBlocks_cover
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalBlock_unique
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.original_position_unique
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.hull_subset_physicalBlock
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.known_context_subset_last
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.interior_mass_decomposition
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.sum_mass
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.support_length_le_two_mass
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.payload_length_le_two_mass
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.left_incident_length_le_two_mass
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.right_incident_length_le_two_mass
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.omitted_hull_length_le_separation
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.capped_nearest_consecutive
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.capped_nearest_identifies_block
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.containing_block_boundaries_eligible
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.containing_block_nearest
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.doubling_radius_suffices
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.doubling_radius_suffices_real
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.doubling_radius_suffices_unit_hull
