import MonoidProduct.Tropical.ParametricPaidHistoryFullPreparation
import MonoidProduct.Tropical.ParametricRecursionBudget

set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! Exact linkage of the actually executed rich preparation to the proved
width-independent two-seed reciprocal-budget allowance. -/
namespace MonoidProduct.DyadicNode.ParametricPreparationBudget
open Tropical Tropical.LocalQuery WidthParametricPayload PaidAuxiliaryCalls
open Tropical.NeighborBlockGeometry Tropical.PaidPrimaryAverage PaidPrimaryHistory
open PaidCentralDiscovery
open scoped BigOperators
variable {σ X : Type} [Fintype σ] [DecidableEq σ] [Fintype X]
  {L N lo m k : ℕ} (H : SmallerOutput σ k)
  {S : X → DyadicNode L → Prop} {h : ∀ x, 0 < hullCount (S x)}

/-- The actual rich preparation charges equal the within-host three-block load,
including exactly the present left and right neighbors. -/
theorem primaryCost_eq (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N) (x : X) :
    ParametricPaidHistoryFullPreparation.primaryCost H G hm hN r x =
      ParametricRecursionBudget.primaryCost H.coefficient G hm hN r x := by
  let i := index G hm hN r x
  have hai := (index_mem G hm hN r x).1
  have hib := (index_mem G hm hN r x).2
  have hb := (G.host x).bounded
  have hh := h x
  change (G.host x).right ≤ hullCount (S x) - 1 + 1 at hb
  have he : ParametricPaidHistoryFullPrimary.preparationCost H
      ((G.cuts x).cut (G.host x).left) ((G.cuts x).cut (G.host x).right)
      (descriptor (S x) (h x) i)
      ((physicalFamily (S x) (h x)).mass i)
      ((physicalFamily (S x) (h x)).mass (i - 1))
      ((physicalFamily (S x) (h x)).mass (i + 1)) =
      (14672 * H.coefficient) * withinHostLoad (physicalFamily (S x) (h x))
        (G.host x).left (G.host x).right i := by
    unfold ParametricPaidHistoryFullPrimary.preparationCost descriptor
    rw [← PaidRetainedHosts.cut_eq_boundary (h x) (G.cuts x)
      (by omega : i ≤ hullCount (S x)),
      ← PaidRetainedHosts.cut_eq_boundary (h x) (G.cuts x)
      (by omega : i + 1 ≤ hullCount (S x))]
    exact physical_gates (G.cuts x) hai hib hb _
  simpa only [ParametricPaidHistoryFullPreparation.primaryCost,
    ParametricRecursionBudget.primaryCost, G.left_eq x,
    PaidRetainedHosts.RetainedHost.right_eq G x, i] using he

/-- The rich preparation's auxiliary costs are definitionally the actual
gated programs already bounded by the two-seed accounting theorem. -/
theorem auxiliaryCost_eq (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r t : PublicCellSeeds.Seed N) (x : X) :
    ParametricPaidHistoryFullPreparation.auxiliaryCost H G hm hN r t x =
      ParametricRecursionBudget.auxiliaryCost H.coefficient G hm hN r t x := rfl

/-- The actual paid primary and fresh auxiliary histories fit one tenth of
the selected reciprocal potential saving. No history-cost premise remains. -/
theorem preparation_paid (G : RetainedHost S h lo m)
    (hm : 16 < m) (hN : m ≤ N) (x : X) :
    (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
      ∑ t : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ t *
        (ParametricPaidHistoryFullPreparation.primaryCost H G hm hN r x +
          ParametricPaidHistoryFullPreparation.auxiliaryCost H G hm hN r t x)) ≤
      ParametricRecursionBudget.coefficient H.coefficient * (G.host x).pot / (m : ℝ) / 10 := by
  simp_rw [primaryCost_eq H, auxiliaryCost_eq H]
  exact ParametricRecursionBudget.preparation_paid H.coefficient H.nonneg G hm hN x

end MonoidProduct.DyadicNode.ParametricPreparationBudget
