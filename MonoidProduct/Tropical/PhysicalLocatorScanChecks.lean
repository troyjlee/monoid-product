import MonoidProduct.Tropical.PhysicalLocatorScan
set_option linter.style.header false

/-! Executable regressions for the supplied-family finite scan. Rational
Boolean tests below are proved exact for concrete real hull coordinates.
These computations do not simulate hidden-hull discovery or query costs. -/

namespace MonoidProduct.Tropical.PhysicalBlocks.LocatorScanChecks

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

private def rationalCut (j : ℕ) : ℚ :=
  if j = 0 then 0 else if j = 1 then 2 else if j = 2 then 5 else 12

private def rationalLength (j : ℕ) : ℚ := if j < 2 then 2 else 1

private def rationalEligible (p W : ℚ) (j : ℕ) : Prop :=
  j ≤ 3 ∧ p - W ≤ rationalCut j ∧ rationalCut j ≤ p + W ∧
    (j = 0 ∨ j = 3 ∨ rationalLength (j - 1) ≤ 4 * W)

private instance (p W : ℚ) : DecidablePred (rationalEligible p W) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private def rationalTests (p W : ℚ) : BoundaryTests where
  left j := decide (rationalEligible p W j ∧ rationalCut j < p)
  right j := decide (rationalEligible p W j ∧ p ≤ rationalCut j)

private theorem rationalTests_exact (p W : ℚ) :
    (rationalTests p W).Exact threeHulls p W := by
  constructor <;> intro j hj <;> interval_cases j <;>
    norm_num [rationalTests, rationalEligible, rationalCut, rationalLength,
      Eligible, logicalCut, hullLength, HullFamily.midpoint, threeHulls] <;>
    norm_cast <;> simp

-- Exactly at midpoint 5, strict-left/inclusive-right ownership returns
-- block 1, not block 2.
example : (rationalTests 5 3).scan 2 = some (1, 2) := by decide +kernel

example : threeHulls.NearestBrackets 5 3 1 2 := by
  apply threeHulls.scan_nearest_sound (rationalTests_exact 5 3)
  decide +kernel

-- The two smaller doubling radii lack a left bracket; the larger radius
-- succeeds. Sentinels are not automatically eligible.
example : (rationalTests 5 1).scan 2 = none := by decide +kernel
example : (rationalTests 5 2).scan 2 = none := by decide +kernel
example : (rationalTests 5 4).scan 2 = some (1, 2) := by decide +kernel

-- Both sides have more than one eligible candidate, so this checks
-- greatest-left/least-right selection rather than mere existence.
example : (rationalTests 4 12).scan 2 = some (1, 2) := by decide +kernel

-- Early success is valid: radius 2 is smaller than this block's mass 3.
example : (rationalTests 4 2).scan 2 = some (1, 2) := by decide +kernel
example : threeHulls.mass 1 = 3 := by
  norm_num [mass, logicalCut, HullFamily.midpoint, threeHulls]

-- A pivot outside the left-open/right-closed total interval has no pair.
example : (rationalTests 0 20).scan 2 = none := by decide +kernel
example : (rationalTests 13 20).scan 2 = none := by decide +kernel

-- The cap excludes the midpoint even when it equals the pivot.
example : (rationalTests 5 (1 / 4)).scanRight 2 = none := by decide +kernel

-- Known final hull midpoint 8.5 is not a delimiter: the last block ends
-- at the right sentinel 12, even when the pivot is exactly 8.5.
example : (rationalTests (17 / 2) 4).scan 2 = some (2, 3) := by decide +kernel

-- With no rounds the driver fails. With only radii 1 and 2 it also fails;
-- adding radius 4 returns round 2, the first successful round.
example : BoundaryTests.firstSuccessful (fun t => rationalTests 5 (2 ^ t)) 2 0 =
    none := by decide +kernel
example : BoundaryTests.firstSuccessful (fun t => rationalTests 5 (2 ^ t)) 2 2 =
    none := by decide +kernel
example : BoundaryTests.firstSuccessful (fun t => rationalTests 5 (2 ^ t)) 2 3 =
    some 2 := by decide +kernel
example : BoundaryTests.firstSuccessful (fun t => rationalTests 5 (2 ^ t)) 2 8 =
    some 2 := by decide +kernel

-- The exact rational tests support the general termination theorem,
-- not just the computed first three test rounds.
example : ∃ T t, t ≤ T ∧ (2 : ℝ) ^ T ≤ 4 * threeHulls.mass 1 ∧
    (2 : ℝ) ^ t ≤ 4 * threeHulls.mass 1 ∧
    BoundaryTests.firstSuccessful (fun t => rationalTests 5 (2 ^ t)) 2 (T + 1) = some t ∧
    (rationalTests 5 (2 ^ t)).scan 2 = some (1, 2) ∧
    ∀ s, s < t → (rationalTests 5 (2 ^ s)).scan 2 = none := by
  apply threeHulls.bounded_doubling_unit_hull
  · intro t
    exact_mod_cast rationalTests_exact 5 (2 ^ t)
  · omega
  · norm_num [logicalBlock, logicalCut, HullFamily.midpoint, threeHulls]
  · norm_num [hullLength, threeHulls]

private def singleHull : HullFamily 0 where
  N := 8
  left _ := 2
  right _ := 5
  left_nonneg _ _ := by norm_num
  nonempty _ _ := by norm_num
  right_le _ _ := by norm_num
  separated _ _ h h' := by omega

private def sentinelTests : BoundaryTests where
  left j := j == 0
  right j := j == 1

private theorem sentinelTests_exact : sentinelTests.Exact singleHull 4 4 := by
  constructor <;> intro j hj <;> interval_cases j <;>
    norm_num [sentinelTests, Eligible, logicalCut, singleHull]

-- No unknown hull delimiters are needed in the single-block case.
example : sentinelTests.scan 0 = some (0, 1) := by decide +kernel
example : (4 : ℝ) ∈ singleHull.logicalBlock 0 :=
  (singleHull.scan_identifies_block (a := 0) (b := 1) sentinelTests_exact
    (by norm_num) (by decide +kernel)).2.2

end MonoidProduct.Tropical.PhysicalBlocks.LocatorScanChecks

open MonoidProduct.Tropical.PhysicalBlocks.HullFamily

#print axioms BoundaryTests.scanLeft_spec
#print axioms BoundaryTests.scanRight_spec
#print axioms BoundaryTests.scanLeft_eq_none_iff
#print axioms BoundaryTests.scanRight_eq_none_iff
#print axioms BoundaryTests.scan_eq_some_iff
#print axioms BoundaryTests.firstSuccessful_spec
#print axioms BoundaryTests.firstSuccessful_complete
#print axioms scan_nearest_sound
#print axioms nearest_brackets_unique
#print axioms scan_nearest_complete
#print axioms scan_nearest_iff
#print axioms scan_identifies_block
#print axioms scan_containing_block
#print axioms scan_success_is_containing_block
#print axioms bounded_doubling_terminates
#print axioms bounded_doubling_unit_hull
