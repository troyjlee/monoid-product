import MonoidProduct.Tropical.PaidDerivedAuxiliary

set_option linter.style.header false

/-! Exact guards and endpoint regressions for derived paid auxiliary children. -/
namespace MonoidProduct.DyadicNode.PaidDerivedAuxiliaryChecks
open PaidBlockLocator PaidAuxiliaryCalls PaidAuxiliaryHistory PaidDerivedAuxiliary Tropical

-- A paid left sentinel yields an empty left child and no auxiliary call.
example {X : Type} {S : X → DyadicNode 3 → Prop}
    {h : ∀ x, 0 < hullCount (S x)} (G : RetainedHost S h 0 8)
    (i : X → ℕ) (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (ha : ∀ x, Boundary.left = physicalBoundary (S x) (h x) (i x)) :
    PaidDerivedAuxiliary.left G (N := 8) le_rfl i hin .left ha = none := by
  simp [PaidDerivedAuxiliary.left, Boundary.coordinate]

-- A paid right sentinel yields no right child at the full parent endpoint.
example {X : Type} {S : X → DyadicNode 3 → Prop}
    {h : ∀ x, 0 < hullCount (S x)} (G : RetainedHost S h 0 8)
    (i : X → ℕ) (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (hb : ∀ x, Boundary.right = physicalBoundary (S x) (h x) (i x + 1)) :
    PaidDerivedAuxiliary.right G (N := 8) le_rfl i hin .right hb = none := by
  norm_num [PaidDerivedAuxiliary.right, Boundary.coordinate]

-- An impossible label outside the parent cannot request an oversized seed.
example {X : Type} {S : X → DyadicNode 3 → Prop}
    {h : ∀ x, 0 < hullCount (S x)} (G : RetainedHost S h 0 1)
    (i : X → ℕ) (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (ha : ∀ x, Boundary.right = physicalBoundary (S x) (h x) (i x)) :
    PaidDerivedAuxiliary.left G (N := 1) le_rfl i hin .right ha = none := by
  norm_num [PaidDerivedAuxiliary.left, Boundary.coordinate]

-- The symmetric impossible lower boundary also selects the harmless default.
example {X : Type} {S : X → DyadicNode 3 → Prop}
    {h : ∀ x, 0 < hullCount (S x)} (G : RetainedHost S h 1 1)
    (i : X → ℕ) (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (hb : ∀ x, Boundary.left = physicalBoundary (S x) (h x) (i x + 1)) :
    PaidDerivedAuxiliary.right G (N := 1) le_rfl i hin .left hb = none := by
  norm_num [PaidDerivedAuxiliary.right, Boundary.coordinate]

end MonoidProduct.DyadicNode.PaidDerivedAuxiliaryChecks

/-- info: 'MonoidProduct.DyadicNode.PaidDerivedAuxiliary.left_present_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDerivedAuxiliary.left_present_iff

/-- info: 'MonoidProduct.DyadicNode.PaidDerivedAuxiliary.right_present_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDerivedAuxiliary.right_present_iff

/-- info: 'MonoidProduct.DyadicNode.PaidDerivedAuxiliary.fiber_iff_paid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDerivedAuxiliary.fiber_iff_paid

/-- info: 'MonoidProduct.DyadicNode.PaidDerivedAuxiliary.widthFour_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDerivedAuxiliary.widthFour_supported

/-- info: 'MonoidProduct.DyadicNode.PaidDerivedAuxiliary.expected_profile' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDerivedAuxiliary.expected_profile
