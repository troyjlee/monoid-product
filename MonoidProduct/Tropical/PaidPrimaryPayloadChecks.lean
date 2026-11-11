import MonoidProduct.Tropical.PaidPrimaryPayload

set_option linter.style.header false

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryPayload.append' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryPayload.append

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryPayload.pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryPayload.pair

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryPayload.optional_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryPayload.optional_supported

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryPayload.payloads_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryPayload.payloads_supported

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryPayload.widthFour_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryPayload.widthFour_supported

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryPayload.preparationCost_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryPayload.preparationCost_eq

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryPayload.expected_preparation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryPayload.expected_preparation

open MonoidProduct MonoidProduct.DyadicNode PaidBlockLocator PaidPrimaryPayload

example {L : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (letter : σ → TMat 4) (τ : ℝ) (q : DyadicNode L) (x : Fin (2 ^ L) → σ) :
    optionalOutput letter τ q (none, none) x = none := rfl

example {L : ℕ} (q : DyadicNode L) : optionalSupport q (none, none) = ∅ := rfl

example {L : ℕ} (d : Boundary L × Boundary L) (m ml mr : ℝ) :
    preparationCost (d.1.coordinate / 2) (d.2.coordinate / 2) d m ml mr =
      14672 * MonoidProduct.Tropical.WidthThree.fullDualConstant * Real.sqrt m := by
  simp [preparationCost]

example {L : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (letter : σ → TMat 4) (τ : ℝ) (q : DyadicNode L) (x : Fin (2 ^ L) → σ) :
    payloads letter τ q (((.left, .right), (none, none)), (none, none)) x =
      ((PaidAllDescriptorPayload.output letter τ q (.left, .right) x, none), none) := rfl

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryPayload.payloads_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryPayload.payloads_eq
