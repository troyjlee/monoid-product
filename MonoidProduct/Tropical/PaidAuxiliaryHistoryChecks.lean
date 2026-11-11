import MonoidProduct.Tropical.PaidAuxiliaryHistory

set_option linter.style.header false

/-! Kernel regressions and exact axiom guards for actual auxiliary histories. -/
namespace MonoidProduct.DyadicNode.PaidAuxiliaryHistoryChecks
open PaidAuxiliaryHistory PaidAuxiliaryCalls PaidPrimaryHistory PaidBlockLocator Tropical

-- Missing children do not run a search, even on an empty public seed space.
example {S : Unit → DyadicNode 3 → Prop} {h : ∀ x, 0 < hullCount (S x)}
    (test : DyadicNode 3 → Bool) (q : DyadicNode 3) (r : PublicCellSeeds.Seed 0) :
    NodeProgram.run test (program (S := S) (h := h) none q r) = ((none, none), []) := rfl

-- Both supports are literally empty when both auxiliary calls are omitted.
example {S : Unit → DyadicNode 3 → Prop} {h : ∀ x, 0 < hullCount (S x)}
    (test : DyadicNode 3 → Bool) (q : DyadicNode 3) (r : PublicCellSeeds.Seed 0) :
    callSupport test (program (S := S) (h := h) none q r) ∪
      callSupport test (program (S := S) (h := h) none q r) = ∅ := by
  simp [callSupport, program, NodeProgram.run]

-- No-host observations cannot manufacture nonzero auxiliary mass.
example {S : Unit → DyadicNode 3 → Prop} {h : ∀ x, 0 < hullCount (S x)}
    (test : DyadicNode 3 → Bool) (q : DyadicNode 3) (r : PublicCellSeeds.Seed 0) :
    observation 0 (NodeProgram.run test (program (S := S) (h := h) none q r)).1 = 0 := by
  simp [program, NodeProgram.run, observation, mass]

-- The optional two-child ledger covers zero total charge without positivity.
example {S : Unit → DyadicNode 3 → Prop} {h : ∀ x, 0 < hullCount (S x)}
    (A : ℝ) :
    charge (S := S) (h := h) (N := 0) none A () +
      charge (S := S) (h := h) (N := 0) none A () = 0 := by
  simp [charge]

end MonoidProduct.DyadicNode.PaidAuxiliaryHistoryChecks

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryHistory.expected_profile' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryHistory.expected_profile

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryHistory.expected_pair_profile' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryHistory.expected_pair_profile

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryHistory.observation_true' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryHistory.observation_true

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryHistory.widthFour_optional_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryHistory.widthFour_optional_supported

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryHistory.widthFour_pair_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryHistory.widthFour_pair_supported

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryHistory.saturation_optional_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryHistory.saturation_optional_supported

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryHistory.saturation_pair_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryHistory.saturation_pair_supported
