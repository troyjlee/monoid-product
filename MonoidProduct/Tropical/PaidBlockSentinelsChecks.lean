import MonoidProduct.Tropical.PaidBlockSentinelsComplete

set_option linter.style.header false

/-! Kernel regressions for sentinel-complete paid physical block discovery.
The executable tests cover the singleton family, first and final boundaries,
and inclusive-right equality. The abstract tests exercise the exact source
labels and the new real-mass completeness theorem without extra assumptions.
-/
namespace MonoidProduct.DyadicNode.PaidBlockSentinelsChecks
open PaidBlockLocator MidpointHullSearch WindowHullSearch

private def mark (u : DyadicNode 4) : Bool := decide (2 ≤ u.height)
private def coords (a c b cut : ℕ) : Option ℕ × Option ℕ :=
  let r := (NodeProgram.run mark (round 4 a c b cut)).1
  (r.1.map Boundary.coordinate, r.2.map Boundary.coordinate)

-- First block, midpoint equality, adjacent interior block, and final block.
example : coords 0 0 4 12 = (some 0, some 4) := by decide
example : coords 0 1 4 12 = (some 0, some 4) := by decide
example : coords 0 5 12 12 = (some 4, some 12) := by decide
example : coords 0 6 12 12 = (some 12, some 20) := by decide
example : coords 8 10 16 12 = (some 20, some 32) := by decide
-- The all-sentinel output persists for the first and last original pivots.
example : (NodeProgram.run (fun u : DyadicNode 3 => decide (u.height = 3))
    (round 3 0 0 8 0)).1 = (some .left, some .right) := by decide
example : (NodeProgram.run (fun u : DyadicNode 3 => decide (u.height = 3))
    (round 3 0 7 8 0)).1 = (some .left, some .right) := by decide

variable {L : ℕ} {S : DyadicNode L → Prop}
variable (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
variable (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
variable {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q) (h : 0 < hullCount S)

-- No unknown-hull existence premise is needed: one retained hull suffices.
example {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) (hc : c < 2 ^ L)
    (hx : (NodeProgram.run test (round L a c b q.lo)).1.1 = some .left)
    (hy : (NodeProgram.run test (round L a c b q.lo)).1.2 = some .right) :
    hullCount S = 1 :=
  (round_both_sentinels_singleton test hexact hmono hleaf hq h hac hcb hc hx hy).1

-- Actual dyadic-radius success follows from true mass and containing-block
-- membership, rather than from a supplied nearest-boundary oracle.
example {c t i : ℕ} (hi : i < hullCount S)
    (hp : (c + 1 : ℝ) ∈ (physicalFamily S h).logicalBlock i)
    (hD : (physicalFamily S h).mass i ≤ ((2 ^ t : ℕ) : ℝ)) :
    (NodeProgram.run test (round L (c - 2 ^ t) c (c + 2 ^ t + 1) q.lo)).1 =
      (some (physicalBoundary S h i), some (physicalBoundary S h (i + 1))) :=
  round_mass_complete test hexact hmono hleaf hq h hi hp hD

#print axioms physicalBoundary_coordinate
#print axioms unknown_physical_index
#print axioms physicalHull_ne_knownLast
#print axioms left_success_index
#print axioms right_success_index
#print axioms round_success_containing_block
#print axioms round_success_unique_block
#print axioms round_both_sentinels_singleton
#print axioms logicalBlock_index_unique
#print axioms left_incident_eligible_of_mass
#print axioms right_incident_eligible_of_mass
#print axioms round_mass_success
#print axioms round_mass_complete

end MonoidProduct.DyadicNode.PaidBlockSentinelsChecks
