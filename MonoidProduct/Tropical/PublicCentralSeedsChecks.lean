import MonoidProduct.Tropical.PublicCentralSeeds
import MonoidProduct.Tropical.NeighborPrimaryHistory

set_option linter.style.header false

/-! Central public-seed and actual three-neighbor preparation regressions. -/
namespace MonoidProduct.Tropical.PublicCentralSeedsChecks
open PublicCellSeeds NeighborPrimaryHistory
open scoped BigOperators

example (r : Seed 32) :
    MonoidProduct.ColoredInversion.CentralPivot 24 (central r 24 (by omega) (by omega)) :=
  central_spec r (by omega) (by omega)

example {N m n : ℕ} (hm : 16 < m) (hmN : m ≤ N)
    (block : Fin m → Fin (n + 1)) (D : ℕ → ℝ)
    (hD : ∀ i : Fin (n + 1), D i = NeighborSampling.cellMass block i) :
    (∑ r : Seed N, weight (Seed N) r * rootLoad D n (block (central r m hm hmN))) ≤
      24 * (∑ i, NeighborPotential.massPotential (NeighborSampling.cellMass block i)) / m := by
  exact central_load_le hm hmN _ (central_rootLoad block hm D hD)

#print axioms centralCell_card_le
#print axioms centralCell_nonempty
#print axioms central_spec
#print axioms central_mean
#print axioms central_load_le

end MonoidProduct.Tropical.PublicCentralSeedsChecks
