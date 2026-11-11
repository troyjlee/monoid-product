import MonoidProduct.Tropical.PaidSmallAuxiliary

set_option linter.style.header false

/-! Exact axiom guards and regression checks for public small-erasure gating. -/
/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.gate_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.gate_lower

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.terminal_not_gate' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.terminal_not_gate

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.large_not_gate' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.large_not_gate

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.skipped' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.skipped

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.expected_profile' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.expected_profile

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.retained_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.retained_mass

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.quarter_charge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.quarter_charge

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.charges_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.charges_le

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.expected_profile_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.expected_profile_le

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.skipped_samples' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.skipped_samples

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.sample_true' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.sample_true

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.widthFour_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.widthFour_supported

namespace MonoidProduct.DyadicNode.PaidSmallAuxiliaryChecks
open PaidBlockLocator PaidSmallAuxiliary

-- Terminal parents never sample auxiliaries, for every paid descriptor.
example {L lo c : ℕ} (d : Boundary L × Boundary L) : ¬ Gate lo 1 c d :=
  terminal_not_gate (by omega)

-- Erasing the full physical host is large and skips both locators.
example : ¬ Gate 0 8 3 ((Boundary.left : Boundary 3), Boundary.right) := by
  apply large_not_gate
  norm_num [Boundary.coordinate]

-- Accepted public tests enforce quarter-size children directly.
example {L lo m c : ℕ} {d : Boundary L × Boundary L} (hg : Gate lo m c d) :
    m ≤ 4 * (d.1.coordinate / 2 - lo) := (gate_lower hg).1

end MonoidProduct.DyadicNode.PaidSmallAuxiliaryChecks

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.accepted_present' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.accepted_present

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.gate_iff_small' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.gate_iff_small
