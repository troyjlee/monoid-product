import MonoidProduct.Tropical.NeighborBlockGeometrySampling
import MonoidProduct.Tropical.PaidBlockSentinels

set_option linter.style.header false

/-!
# Integral cells of the intrinsic dyadic block family

The original hull midpoints are integer cuts when leaves are unmarked. Thus
actual uniform-cell sampling uses the fixed intrinsic family, with no extra
integrality or fiber-mass assumption.
-/
namespace MonoidProduct.DyadicNode
open PaidBlockLocator MidpointHullSearch
open Tropical.NeighborBlockGeometry
variable {L : ℕ}

/-- Every actual original block delimiter has an even doubled coordinate.
Unmarked leaves ensure that all intrinsic hull midpoints are integral. -/
theorem physicalBoundary_coordinate_even {S : DyadicNode L → Prop}
    (h : 0 < hullCount S) (hleaf : ∀ u, u.height = 0 → ¬ S u) (j : ℕ) :
    ∃ m : ℕ, (physicalBoundary S h j).coordinate = 2 * m := by
  cases j with
  | zero => exact ⟨0, rfl⟩
  | succ j =>
    by_cases hj : j < hullCount S - 1
    · simp only [physicalBoundary, ite_eq_left hj, Boundary.coordinate]
      exact minimal_midpoint_even hleaf (physicalHull_minimal S h j)
    · simp only [physicalBoundary, ite_eq_right hj, Boundary.coordinate]
      exact ⟨2 ^ L, rfl⟩

/-- Natural coordinate of each fixed intrinsic logical delimiter. -/
noncomputable def naturalLogicalCut (S : DyadicNode L → Prop)
    (h : 0 < hullCount S) (j : ℕ) : ℕ :=
  (physicalBoundary S h j).coordinate / 2

/-- The left sentinel remains the original zero coordinate. -/
@[simp] theorem naturalLogicalCut_zero (S : DyadicNode L → Prop)
    (h : 0 < hullCount S) : naturalLogicalCut S h 0 = 0 := by
  change 0 / 2 = 0
  decide

/-- The right sentinel remains the original full padded length. -/
@[simp] theorem naturalLogicalCut_last (S : DyadicNode L → Prop)
    (h : 0 < hullCount S) : naturalLogicalCut S h (hullCount S) = 2 ^ L := by
  rw [← hullCount_pred_add_one h]
  simp only [naturalLogicalCut, physicalBoundary, ite_eq_right (lt_irrefl _),
    Boundary.coordinate]
  omega

/-- The natural delimiter is exactly the original real logical cut. -/
theorem naturalLogicalCut_agrees {S : DyadicNode L → Prop}
    (h : 0 < hullCount S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {j : ℕ} (hj : j ≤ hullCount S) :
    (naturalLogicalCut S h j : ℝ) = (physicalFamily S h).logicalCut j := by
  obtain ⟨m, hm⟩ := physicalBoundary_coordinate_even h hleaf j
  have hc := physicalBoundary_coordinate S h hj
  have hd : 2 * m / 2 = m := by omega
  simp only [naturalLogicalCut, hm, hd]
  rw [hm, Nat.cast_mul, Nat.cast_ofNat] at hc
  linarith

/-- The unchanged intrinsic original hull family supplies all lattice data
required by the actual-cell sampler. No sampling or integrality axiom remains. -/
noncomputable def physicalIntegralCuts {S : DyadicNode L → Prop}
    (h : 0 < hullCount S) (hleaf : ∀ u, u.height = 0 → ¬ S u) :
    IntegralCuts (physicalFamily S h) where
  cut := naturalLogicalCut S h
  agrees j hj := naturalLogicalCut_agrees h hleaf (by omega)

/-- Every genuine original block contains at least one actual integer cell. -/
theorem physical_mass_one_le {S : DyadicNode L → Prop}
    (h : 0 < hullCount S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {i : ℕ} (hi : i < hullCount S) :
    1 ≤ (physicalFamily S h).mass i := by
  let C := physicalIntegralCuts h hleaf
  have hlt := (physicalFamily S h).logicalCut_lt_succ (show i ≤ hullCount S - 1 by omega)
  rw [← C.agrees i (by omega), ← C.agrees (i + 1) (by omega)] at hlt
  have hn : C.cut i < C.cut (i + 1) := by exact_mod_cast hlt
  change 1 ≤ (physicalFamily S h).logicalCut (i + 1) - (physicalFamily S h).logicalCut i
  rw [← C.agrees i (by omega), ← C.agrees (i + 1) (by omega)]
  have hn' : (C.cut i : ℝ) + 1 ≤ C.cut (i + 1) := by exact_mod_cast hn
  linarith

/-- Uniform sampling of actual cells in any original induced host has exactly
its original whole-block masses as fibers. -/
theorem physical_cellMass_eq {S : DyadicNode L → Prop}
    (h : 0 < hullCount S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ hullCount S - 1 + 1)
    (i : Fin (hullCount S - 1 + 1)) (hai : a ≤ i.val) (hib : i.val < b) :
    Tropical.NeighborSampling.cellMass ((physicalIntegralCuts h hleaf).block hab hb) i =
      (physicalFamily S h).mass i.val :=
  (physicalIntegralCuts h hleaf).cellMass_eq hab hb i hai hib

end MonoidProduct.DyadicNode
