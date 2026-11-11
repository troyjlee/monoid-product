import MonoidProduct.Tropical.PaidDescriptorPayload

set_option linter.style.header false

/-! # Paid descriptor decoding and composition checks -/

/-- info: 'MonoidProduct.DyadicNode.PaidDescriptorPayload.labels_descriptor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDescriptorPayload.labels_descriptor

/-- info: 'MonoidProduct.DyadicNode.PaidDescriptorPayload.output_bad_labels' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDescriptorPayload.output_bad_labels

/-- info: 'MonoidProduct.DyadicNode.PaidDescriptorPayload.output_bad_geometry' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDescriptorPayload.output_bad_geometry

/-- info: 'MonoidProduct.DyadicNode.PaidDescriptorPayload.supported_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDescriptorPayload.supported_fiber

/-- info: 'MonoidProduct.DyadicNode.PaidDescriptorPayload.output_descriptor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDescriptorPayload.output_descriptor

/-- info: 'MonoidProduct.DyadicNode.PaidDescriptorPayload.supported_locator_payload' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDescriptorPayload.supported_locator_payload

open MonoidProduct MonoidProduct.DyadicNode
open PaidBlockLocator PaidDescriptorPayload

example {L : ℕ} (u : DyadicNode L) : labels (.left, .hull u) = some (none, u) := rfl

example {L : ℕ} (p u : DyadicNode L) :
    labels (.hull p, .hull u) = some (some p, u) := rfl

example {L : ℕ} (a : Boundary L) : labels (a, .right) = none := by
  cases a <;> rfl

example {L : ℕ} (a : Boundary L) : labels (a, .left) = none := by
  cases a <;> rfl

example {L : ℕ} (a : Boundary L) : labels (.right, a) = none := by
  cases a <;> rfl
