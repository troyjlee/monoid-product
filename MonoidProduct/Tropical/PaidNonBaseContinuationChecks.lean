import MonoidProduct.Tropical.PaidNonBaseContinuation

set_option linter.style.header false

/-! Axiom guards and empty-child load regressions for actual paid continuation. -/
namespace MonoidProduct.DyadicNode.PaidNonBaseContinuationChecks
open Tropical Tropical.NeighborORContinuation

-- Both zero loads give a zero continuation even with an arbitrary selector.
example {X I : Type} [Fintype I] (f g : X → Bool) (left right : Family X I)
    (x : X) (hl : left.load x = 0) (hr : right.load x = 0) :
    (NeighborORContinuation.continuation f g 1 1 left right).load x = 0 := by
  apply le_antisymm _ (Family.load_nonneg _ _)
  simpa only [hl, hr, add_zero] using
    PaidNonBaseContinuation.unit_load_le f g left right x

-- Either empty child can be ignored in the unit-weight upper bound.
example {X I : Type} [Fintype I] (f g : X → Bool) (left right : Family X I)
    (x : X) (hl : left.load x = 0) :
    (NeighborORContinuation.continuation f g 1 1 left right).load x ≤ right.load x := by
  simpa only [hl, zero_add] using
    PaidNonBaseContinuation.unit_load_le f g left right x

example {X I : Type} [Fintype I] (f g : X → Bool) (left right : Family X I)
    (x : X) (hr : right.load x = 0) :
    (NeighborORContinuation.continuation f g 1 1 left right).load x ≤ left.load x := by
  simpa only [hr, add_zero] using
    PaidNonBaseContinuation.unit_load_le f g left right x

end MonoidProduct.DyadicNode.PaidNonBaseContinuationChecks

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseContinuation.lengths_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseContinuation.lengths_actual

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseContinuation.unit_load_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseContinuation.unit_load_le

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseContinuation.saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseContinuation.saved

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseContinuation.empty_family_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseContinuation.empty_family_load

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseContinuation.profile_of_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseContinuation.profile_of_cuts

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseContinuation.child_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseContinuation.child_profiles

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseContinuation.continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseContinuation.continuation
