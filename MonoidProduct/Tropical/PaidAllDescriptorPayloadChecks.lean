import MonoidProduct.Tropical.PaidAllDescriptorPayload

set_option linter.style.header false

/-! # All-block paid descriptor and sentinel checks -/

/-- info: 'MonoidProduct.DyadicNode.PaidAllDescriptorPayload.predecessorLabel_physical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAllDescriptorPayload.predecessorLabel_physical

/-- info: 'MonoidProduct.DyadicNode.PaidAllDescriptorPayload.output_right_left' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAllDescriptorPayload.output_right_left

/-- info: 'MonoidProduct.DyadicNode.PaidAllDescriptorPayload.output_final_bad_geometry' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAllDescriptorPayload.output_final_bad_geometry

/-- info: 'MonoidProduct.DyadicNode.PaidAllDescriptorPayload.output_final' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAllDescriptorPayload.output_final

/-- info: 'MonoidProduct.DyadicNode.PaidAllDescriptorPayload.descriptor_single' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAllDescriptorPayload.descriptor_single

/-- info: 'MonoidProduct.DyadicNode.PaidAllDescriptorPayload.supported_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAllDescriptorPayload.supported_fiber

/-- info: 'MonoidProduct.DyadicNode.PaidAllDescriptorPayload.supported_locator_payload' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAllDescriptorPayload.supported_locator_payload

open MonoidProduct MonoidProduct.DyadicNode
open PaidBlockLocator PaidBlockValidation PaidAllDescriptorPayload

example {L : ℕ} : predecessorLabel (.left : Boundary L) = some none := rfl

example {L : ℕ} (u : DyadicNode L) : predecessorLabel (.hull u) = some (some u) := rfl

example {L : ℕ} : predecessorLabel (.right : Boundary L) = none := rfl

example {L : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (letter : σ → TMat 4) (τ : ℝ) (q : DyadicNode L) (hq : 0 < q.height)
    (x : Fin (2 ^ L) → σ) : output letter τ q (.left, .right) x =
      .inr ⟨2 ^ L, PaidFinalValidation.validate letter τ none q x⟩ := by
  simpa [cut] using output_final letter τ q .left none rfl ⟨hq, Nat.zero_le _⟩ x

/-- info: 'MonoidProduct.DyadicNode.PaidAllDescriptorPayload.final_valid_of_last' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAllDescriptorPayload.final_valid_of_last

/-- info: 'MonoidProduct.DyadicNode.PaidAllDescriptorPayload.final_descriptor_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAllDescriptorPayload.final_descriptor_correct
