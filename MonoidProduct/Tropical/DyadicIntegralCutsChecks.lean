import MonoidProduct.Tropical.DyadicIntegralCuts

set_option linter.style.header false

/-! Kernel regressions for exact original lattice cuts and fiber masses. -/
namespace MonoidProduct.DyadicNode.DyadicIntegralCutsChecks
open PaidBlockLocator MidpointHullSearch Tropical.NeighborBlockGeometry

-- A genuine nonleaf has an integral midpoint; a marked singleton would not.
example : midpoint2 (root 3) / 2 = 4 := by decide
example : midpoint2 (root 0) = 1 := by decide

variable {L : ℕ} {S : DyadicNode L → Prop} (h : 0 < hullCount S)
variable (hleaf : ∀ u, u.height = 0 → ¬ S u)

example : (physicalIntegralCuts h hleaf).cut 0 = 0 := naturalLogicalCut_zero S h

example : (physicalIntegralCuts h hleaf).cut (hullCount S) = 2 ^ L :=
  naturalLogicalCut_last S h

example {i : ℕ} (hi : i < hullCount S) :
    1 ≤ (physicalFamily S h).mass i := physical_mass_one_le h hleaf hi

-- A restricted host retains actual original masses, not renormalized blocks.
example {a b : ℕ} (hab : a ≤ b) (hb : b ≤ hullCount S - 1 + 1)
    (i : Fin (hullCount S - 1 + 1)) (hai : a ≤ i.val) (hib : i.val < b) :
    Tropical.NeighborSampling.cellMass ((physicalIntegralCuts h hleaf).block hab hb) i =
      (physicalFamily S h).mass i.val :=
  physical_cellMass_eq h hleaf hab hb i hai hib

#print axioms physicalBoundary_coordinate_even
#print axioms naturalLogicalCut_zero
#print axioms naturalLogicalCut_last
#print axioms naturalLogicalCut_agrees
#print axioms physical_mass_one_le
#print axioms physical_cellMass_eq

end MonoidProduct.DyadicNode.DyadicIntegralCutsChecks
