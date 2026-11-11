import MonoidProduct.Tropical.DyadicPhysical
import MonoidProduct.Tropical.PhysicalLocatorScan

set_option linter.style.header false

/-!
# Exact finite locator scans for the constructed original hull family

These bridges instantiate the exact finite scan with all intrinsic minimal
hulls of the original word. The family order, original coordinates, and unit
hull lengths are now proved properties of the construction. The supplied
Boolean boundary tests must still be exact. No implementation of those tests
from word queries, free discovery of the enumeration, or clean quantum cost
is asserted here.
-/

namespace MonoidProduct.DyadicNode

open Tropical.PhysicalBlocks.HullFamily

variable {L : ℕ}

/-- For the constructed intrinsic hull family, exact Boolean boundary tests
make the finite doubling driver stop at the first successful round, return
the containing block, and use radius at most `4D`. Unit hull length follows
from original dyadic geometry; exact tests remain an explicit hypothesis. -/
theorem physicalFamily_bounded_doubling (S : DyadicNode L → Prop)
    (h : 0 < hullCount S) {tests : ℕ → BoundaryTests} {p : ℝ} {i : ℕ}
    (htests : ∀ t, (tests t).Exact (physicalFamily S h) p ((2 : ℝ) ^ t))
    (hi : i < hullCount S) (hp : p ∈ (physicalFamily S h).logicalBlock i) :
    ∃ T t, t ≤ T ∧ (2 : ℝ) ^ T ≤ 4 * (physicalFamily S h).mass i ∧
      (2 : ℝ) ^ t ≤ 4 * (physicalFamily S h).mass i ∧
      BoundaryTests.firstSuccessful tests (hullCount S - 1) (T + 1) = some t ∧
      (tests t).scan (hullCount S - 1) = some (i, i + 1) ∧
      ∀ s, s < t → (tests s).scan (hullCount S - 1) = none :=
  (physicalFamily S h).bounded_doubling_unit_hull htests (by omega) hp
    (physicalFamily_hullLength_ge_one S h i)

/-- The actual original saturated-root branch directly supplies the finite
first-success locator family and its unit-length proof. The only scanner
correctness premise is exactness of the supplied boundary tests at each
radius; neither oracle cost nor hidden-hull discovery is claimed. -/
theorem saturatedPhysicalFamily_bounded_doubling {σ : Type} [Fintype σ] [DecidableEq σ]
    {k : ℕ} (letter : σ → TMat (k + 4)) (x : Fin (2 ^ L) → σ) (τ : ℝ)
    (hroot : Saturated letter x τ (root L)) {tests : ℕ → BoundaryTests} {p : ℝ} {i : ℕ}
    (htests : ∀ t, (tests t).Exact (saturatedPhysicalFamily letter x τ hroot) p ((2 : ℝ) ^ t))
    (hi : i < hullCount (Saturated letter x τ))
    (hp : p ∈ (saturatedPhysicalFamily letter x τ hroot).logicalBlock i) :
    ∃ T t, t ≤ T ∧ (2 : ℝ) ^ T ≤ 4 * (saturatedPhysicalFamily letter x τ hroot).mass i ∧
      (2 : ℝ) ^ t ≤ 4 * (saturatedPhysicalFamily letter x τ hroot).mass i ∧
      BoundaryTests.firstSuccessful tests (hullCount (Saturated letter x τ) - 1) (T + 1) = some t ∧
      (tests t).scan (hullCount (Saturated letter x τ) - 1) = some (i, i + 1) ∧
      ∀ s, s < t → (tests s).scan (hullCount (Saturated letter x τ) - 1) = none :=
  physicalFamily_bounded_doubling _ _ htests hi hp

end MonoidProduct.DyadicNode
