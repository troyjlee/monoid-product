import MonoidProduct.Tropical.PaidFullPreparation

set_option linter.style.header false

/-- info: 'MonoidProduct.DyadicNode.PaidFullPreparation.primaryCost_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidFullPreparation.primaryCost_eq

/-- info: 'MonoidProduct.DyadicNode.PaidFullPreparation.expected_primary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidFullPreparation.expected_primary

/-- info: 'MonoidProduct.DyadicNode.PaidFullPreparation.expected_preparation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidFullPreparation.expected_preparation

/-- info: 'MonoidProduct.DyadicNode.PaidFullPreparation.widthFour_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidFullPreparation.widthFour_supported

example : (24 : ℝ) * 14672 + 4 * 14336 = 409472 := by norm_num

open MonoidProduct MonoidProduct.DyadicNode
open PaidDerivedAuxiliary PaidCentralDiscovery PaidAuxiliaryCalls

example {L N lo m : ℕ} {X : Type} {S : X → DyadicNode L → Prop}
    {h : ∀ x, 0 < hullCount (S x)} (G : RetainedHost S h lo m)
    (hm : 16 < m) (hN : m ≤ N) (r : MonoidProduct.Tropical.PublicCellSeeds.Seed N)
    (x : X) :
    PaidFullPreparation.primaryCost G hm hN r x =
      PaidPrimaryPayload.preparationCost lo (lo + m)
        (PaidPrimaryHistory.descriptor (S x) (h x) (index G hm hN r x))
        ((physicalFamily (S x) (h x)).mass (index G hm hN r x))
        ((physicalFamily (S x) (h x)).mass (index G hm hN r x - 1))
        ((physicalFamily (S x) (h x)).mass (index G hm hN r x + 1)) := rfl
