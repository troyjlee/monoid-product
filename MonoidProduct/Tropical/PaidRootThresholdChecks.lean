import MonoidProduct.Tropical.PaidRootThreshold

set_option linter.style.header false

/-! # Original paid root threshold checks -/

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.sourceCut_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.sourceCut_le

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.hull_hi_le_sourceCut' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.hull_hi_le_sourceCut

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.sourceCut_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.sourceCut_step

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.blocks_prefix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.blocks_prefix

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.blocks_whole' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.blocks_whole

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.interval_switching_mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.interval_switching_mono

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.block_saturated' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.block_saturated

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.linProd_comp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.linProd_comp

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.whole_gt_iff_neighbor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.whole_gt_iff_neighbor

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.output_matrix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.output_matrix

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.whole_gt_iff_paid_path' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.whole_gt_iff_paid_path

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.whole_gt_iff_paid_physicalPath' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.whole_gt_iff_paid_physicalPath

namespace MonoidProduct.DyadicNode.PaidRootThresholdChecks
open Tropical PaidRootThreshold

-- The final source boundary is the original padded end, not the last hull end.
example {L : ℕ} (S : DyadicNode L → Prop) (h : 0 < hullCount S) :
    sourceCut S h (hullCount S) = 2 ^ L := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  simp [hr, sourceCut, PaidBlockLocator.physicalBoundary, PaidPhysicalPayload.source]

-- The zero-block prefix is the empty original interval, without saturation.
example {L : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (letter : σ → TMat 4) (x : Fin (2 ^ L) → σ)
    (S : DyadicNode L → Prop) (h : 0 < hullCount S) :
    linProd (block letter x S h) 0 (fun i => i.val) = tone 4 := rfl

-- Negative thresholds have exactly the same complete paid-path semantics.
example {L : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {letter : σ → TMat 4} (hL : ∀ a, IsPure (letter a))
    (x : Fin (2 ^ L) → σ) (h : 0 < hullCount (Saturated letter x (-1)))
    (q : DyadicNode L)
    (hq : WindowHullSearch.Last (Saturated letter x (-1)) 0 (2 ^ L) q) :
    let out := fun i => PaidAllDescriptorPayload.output letter (-1) q
      (PaidPrimaryHistory.descriptor (Saturated letter x (-1)) h i) x
    ((-1 : ℝ) : Trop) < linProd letter (2 ^ L) x 0 3 ↔
      NeighborLocalAlgorithm.physicalPath
        (physicalIntegralCuts h (not_saturated_leaf hL x (-1))) (0, 2 ^ L)
        (fun i => PaidTermination.vertex (-1) (out i))
        (fun i => PaidTermination.edge (-1) (out i) (out (i + 1))) :=
  whole_gt_iff_paid_physicalPath hL (-1) x h q hq

end MonoidProduct.DyadicNode.PaidRootThresholdChecks
