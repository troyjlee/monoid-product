import MonoidProduct.Tropical.PaidGatedContinuation

set_option linter.style.header false

/-! Exact axiom guards and skipped-call regressions for actual paid continuation. -/

/-- info: 'MonoidProduct.DyadicNode.PaidGatedContinuation.cell_cast' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidGatedContinuation.cell_cast

/-- info: 'MonoidProduct.DyadicNode.PaidGatedContinuation.sample_eq_observe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidGatedContinuation.sample_eq_observe

/-- info: 'MonoidProduct.DyadicNode.PaidGatedContinuation.observations_disabled' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidGatedContinuation.observations_disabled

/-- info: 'MonoidProduct.DyadicNode.PaidGatedContinuation.child_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidGatedContinuation.child_bounds

/-- info: 'MonoidProduct.DyadicNode.PaidGatedContinuation.observations_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidGatedContinuation.observations_eq

/-- info: 'MonoidProduct.DyadicNode.PaidGatedContinuation.gate_small' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidGatedContinuation.gate_small

/-- info: 'MonoidProduct.DyadicNode.PaidGatedContinuation.two_child_saved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidGatedContinuation.two_child_saved

namespace MonoidProduct.DyadicNode.PaidGatedContinuationChecks
open PaidBlockLocator PaidAuxiliaryCalls PaidDerivedAuxiliary PaidGatedContinuation
open Tropical

-- Skipped actual calls supply zero observations for every oracle and seed.
example {L N : ℕ} {X : Type} {S : X → DyadicNode L → Prop}
    {h : ∀ x, 0 < hullCount (S x)} (test : DyadicNode L → Bool)
    (q : DyadicNode L) (r : PublicCellSeeds.Seed N) :
    PaidSmallAuxiliary.sample (S := S) (h := h) none test q r = 0 := rfl

-- Every terminal retained history uses the zero vector, not hypothetical samples.
example {L N lo c : ℕ} {X : Type} {S : X → DyadicNode L → Prop}
    {h : ∀ x, 0 < hullCount (S x)} (G : RetainedHost S h lo 1) (hN : 1 ≤ N)
    (i : X → ℕ) (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (d : Boundary L × Boundary L) (test : DyadicNode L → Bool)
    (q : DyadicNode L) (r : PublicCellSeeds.Seed N) :
    observations G hN i hin c d test q r = fun _ => 0 :=
  observations_disabled G hN i hin c d (PaidSmallAuxiliary.terminal_not_gate (by omega))
    test q r

-- Whole-host erasures also use the zero vector independent of the oracle.
example {X : Type} {S : X → DyadicNode 3 → Prop}
    {h : ∀ x, 0 < hullCount (S x)} (G : RetainedHost S h 0 8)
    (i : X → ℕ) (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (test : DyadicNode 3 → Bool) (q : DyadicNode 3) (r : PublicCellSeeds.Seed 8) :
    observations G le_rfl i hin 3 (Boundary.left, Boundary.right) test q r = fun _ => 0 := by
  apply observations_disabled
  apply PaidSmallAuxiliary.large_not_gate
  norm_num [Boundary.coordinate]

end MonoidProduct.DyadicNode.PaidGatedContinuationChecks
