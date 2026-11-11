import MonoidProduct.Tropical.PaidPrimaryHistory
import MonoidProduct.Tropical.PaidRetainedHosts
import MonoidProduct.Tropical.NeighborPrimaryHistory
import MonoidProduct.Tropical.PublicCentralSeeds

set_option linter.style.header false

/-! # Central average of actual within-host primary charges

The three discovery calls in `constant.tex`, `lem:ut-hidden-or`, charge
original block masses. Outside-host blocks are masked to zero, without
renumbering the partition or querying hidden block ordinals.
-/
namespace MonoidProduct.Tropical.PaidPrimaryAverage
open PhysicalBlocks NeighborPotential NeighborBlockGeometry NeighborPrimaryHistory
open MonoidProduct.ColoredInversion
open scoped BigOperators

variable {n : ℕ} {F : HullFamily n}

/-- Original masses extended by zero outside the retained host. -/
noncomputable def hostMass (F : HullFamily n) (a b i : ℕ) : ℝ :=
  if a ≤ i ∧ i < b then F.mass i else 0

/-- Masking exactly matches the actual cell fibers, including empty fibers. -/
theorem hostMass_eq (C : IntegralCuts F) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ n + 1) (i : Fin (n + 1)) :
    hostMass F a b i = NeighborSampling.cellMass (C.block hab hb) i := by
  classical
  unfold hostMass
  split_ifs with hi
  · exact (C.cellMass_eq hab hb i hi.1 hi.2).symm
  · exact (C.cellMass_outside hab hb i hi).symm

/-- Each neighbor is charged its own original mass only inside the host. -/
noncomputable def withinHostLoad (F : HullFamily n) (a b i : ℕ) : ℝ :=
  Real.sqrt (F.mass i) + (if a < i then Real.sqrt (F.mass (i - 1)) else 0) +
    (if i + 1 < b then Real.sqrt (F.mass (i + 1)) else 0)

/-- The within-host profile is exactly the masked three-neighbor root load. -/
theorem withinHostLoad_eq {a b i : ℕ} (hai : a ≤ i) (hib : i < b)
    (hb : b ≤ n + 1) :
    withinHostLoad F a b i = rootLoad (hostMass F a b) n i := by
  have hp : hostMass F a b i = F.mass i := by simp [hostMass, hai, hib]
  have hl : (if 0 < i then Real.sqrt (hostMass F a b (i - 1)) else 0) =
      (if a < i then Real.sqrt (F.mass (i - 1)) else 0) := by
    by_cases ha : a < i
    · have hz : 0 < i := by omega
      have hleft : a ≤ i - 1 := by omega
      have hright : i - 1 < b := by omega
      simp [ha, hz, hostMass, hleft, hright]
    · by_cases hz : 0 < i
      · have hleft : ¬ a ≤ i - 1 := by omega
        simp [ha, hz, hostMass, hleft]
      · simp [ha, hz]
  have hr : (if i < n then Real.sqrt (hostMass F a b (i + 1)) else 0) =
      (if i + 1 < b then Real.sqrt (F.mass (i + 1)) else 0) := by
    by_cases hi : i + 1 < b
    · have hn : i < n := by omega
      have hleft : a ≤ i + 1 := by omega
      simp [hi, hn, hostMass, hleft]
    · by_cases hn : i < n
      · simp [hi, hn, hostMass]
      · simp [hi, hn]
  simp only [withinHostLoad, rootLoad, hp, hl, hr]

/-- Physical endpoint gates give exactly the same own-mass profile. -/
theorem physical_gates (C : IntegralCuts F) {a b i : ℕ}
    (hai : a ≤ i) (hib : i < b) (hb : b ≤ n + 1) (A : ℝ) :
    A * Real.sqrt (F.mass i) +
      (if C.cut a < C.cut i then A * Real.sqrt (F.mass (i - 1)) else 0) +
      (if C.cut (i + 1) < C.cut b then A * Real.sqrt (F.mass (i + 1)) else 0) =
      A * withinHostLoad F a b i := by
  simp only [NeighborLocalAlgorithm.cut_lt C (a := a) (b := i) (by omega) (by omega),
    NeighborLocalAlgorithm.cut_lt C (a := i + 1) (b := b) (by omega) hb]
  unfold withinHostLoad
  split_ifs <;> ring

/-- Actual central cells average the three original within-host masses to
at most `24 A P/M`. No weighted-charge or local-factor premise is assumed. -/
theorem central_withinHostLoad (C : IntegralCuts F) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ n + 1) (hm : 16 < C.cut b - C.cut a)
    {A : ℝ} (hA : 0 ≤ A) :
    (∑ p, centralPivotWeight (C.cut b - C.cut a) p *
      (A * withinHostLoad F a b (C.block hab hb p))) ≤
      24 * A * potential F a b / (C.cut b - C.cut a : ℕ) := by
  have h := central_rootLoad (C.block hab hb) hm (hostMass F a b)
    (hostMass_eq C hab hb)
  rw [C.sum_cell_potential hab hb] at h
  calc
    _ = A * ∑ p, centralPivotWeight (C.cut b - C.cut a) p *
        rootLoad (hostMass F a b) n (C.block hab hb p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [withinHostLoad_eq (C.block_spec hab hb p).1 (C.block_spec hab hb p).2.1 hb]
      ring
    _ ≤ A * (24 * potential F a b / (C.cut b - C.cut a : ℕ)) :=
      mul_le_mul_of_nonneg_left h hA
    _ = _ := by ring

/-- The same primary expectation holds for the common public seed table. -/
theorem public_withinHostLoad (C : IntegralCuts F) {a b N : ℕ}
    (hab : a ≤ b) (hb : b ≤ n + 1) (hm : 16 < C.cut b - C.cut a)
    (hmN : C.cut b - C.cut a ≤ N) {A : ℝ} (hA : 0 ≤ A) :
    (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight (PublicCellSeeds.Seed N) r *
      (A * withinHostLoad F a b
        (C.block hab hb (PublicCellSeeds.central r _ hm hmN)))) ≤
      24 * A * potential F a b / (C.cut b - C.cut a : ℕ) := by
  exact PublicCellSeeds.central_load_le hm hmN
    (fun p => A * withinHostLoad F a b (C.block hab hb p))
    (central_withinHostLoad C hab hb hm hA)

end MonoidProduct.Tropical.PaidPrimaryAverage

namespace MonoidProduct.DyadicNode.PaidPrimaryAverage
open Tropical.NeighborBlockGeometry Tropical.PaidPrimaryAverage PaidPrimaryHistory
open PaidBlockLocator
open scoped BigOperators

/-- The exact numerical profile of the paid three-locator theorem equals the
within-host load, using its literal physical boundary gates and original masses. -/
theorem paid_profile_eq {L : ℕ} {S : DyadicNode L → Prop}
    (h : 0 < hullCount S) (C : IntegralCuts (physicalFamily S h)) {a b i : ℕ}
    (hai : a ≤ i) (hib : i < b) (hb : b ≤ hullCount S - 1 + 1) :
    (14336 * Tropical.WidthThree.fullDualConstant *
      Real.sqrt ((physicalFamily S h).mass i) +
      neighborCost (C.cut a < (physicalBoundary S h i).coordinate / 2)
        ((physicalFamily S h).mass (i - 1))) +
      neighborCost ((physicalBoundary S h (i + 1)).coordinate / 2 < C.cut b)
        ((physicalFamily S h).mass (i + 1)) =
      (14336 * Tropical.WidthThree.fullDualConstant) *
        withinHostLoad (physicalFamily S h) a b i := by
  classical
  rw [← PaidRetainedHosts.cut_eq_boundary h C (by omega : i ≤ hullCount S),
    ← PaidRetainedHosts.cut_eq_boundary h C (by omega : i + 1 ≤ hullCount S)]
  exact physical_gates C hai hib hb _

/-- Central averaging of the actual three-locator profile costs at most
`24 * 14336 * C₃ * P/M`; absent neighbors are suppressed by physical endpoints.
This bounds discovery, not additional payload calls or root preparation. -/
theorem central_paid_profile {L : ℕ} {S : DyadicNode L → Prop}
    (h : 0 < hullCount S) (C : IntegralCuts (physicalFamily S h)) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ hullCount S - 1 + 1)
    (hm : 16 < C.cut b - C.cut a) :
    (∑ p, MonoidProduct.ColoredInversion.centralPivotWeight (C.cut b - C.cut a) p *
      ((14336 * Tropical.WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily S h).mass (C.block hab hb p)) +
        neighborCost (C.cut a < (physicalBoundary S h (C.block hab hb p)).coordinate / 2)
          ((physicalFamily S h).mass ((C.block hab hb p).val - 1))) +
        neighborCost ((physicalBoundary S h ((C.block hab hb p).val + 1)).coordinate / 2 <
          C.cut b) ((physicalFamily S h).mass ((C.block hab hb p).val + 1)))) ≤
      24 * (14336 * Tropical.WidthThree.fullDualConstant) *
        potential (physicalFamily S h) a b / (C.cut b - C.cut a : ℕ) := by
  have he (p : Fin (C.cut b - C.cut a)) := paid_profile_eq h C
    (C.block_spec hab hb p).1 (C.block_spec hab hb p).2.1 hb
  simp_rw [he]
  exact central_withinHostLoad C hab hb hm
    (mul_nonneg (by norm_num) Tropical.WidthThree.fullDualConstant_nonneg)

end MonoidProduct.DyadicNode.PaidPrimaryAverage
