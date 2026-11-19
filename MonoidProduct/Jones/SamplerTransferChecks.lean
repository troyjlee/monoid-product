/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.SamplerTransfer

/-!
# Regression checks for the transfer sampler

* The three hooks `h_0 h_2 h_4` on six strands (the manuscript's remark `jg:three-hooks-example`,
  `k = 4`): at level `t = 1` the dense host `[0, 2]` has the two overlapping level-one events
  `[0, 1]` and `[1, 2]` as its sources (`three_hooks_sources`), so the word has two minimal
  `I_2` intervals (`three_hooks_eventCount`), although `[0, 2]` has rank zero.  Its level-zero
  outgoing volume is `U_1 = 2`, and each source is no longer than it (`three_hooks_volume`).
* The dense base of a host of three letters is `{0, 1}`: no event starts at the last letter.
* The span guard accepts `[1, 2]` and rejects `[0, 4]` at allowance `2`; a hull `[a, b]` becomes
  the pivot `[a, b + 1)`.
* The profile exponent at the manuscript's exponents `θ_t = 1/2 - 2^{-t}`, `δ_t = 2^{1 - 2t}` is
  `ζ_t = 4^{-t}` for every `t ≥ 1` (`zeta_manuscript`), positive at every level.
-/

namespace MonoidProduct.Jones.SamplerTransferChecks

open Continuation SourceDetector DenseHost DenseSampler SamplerBudget Transfer

/-- `h_0 h_2 h_4` on six strands. -/
def threeHooks : Fin 3 → Option (Fin 5) := ![some 0, some 2, some 4]

/-- Its level-one events overlap. -/
theorem three_hooks_events : jonesEvents threeHooks 1 = {⟨0, 1⟩, ⟨1, 2⟩} := by
  decide

/-- The sources of the dense host at level one are both level-one events. -/
theorem three_hooks_sources : (denseNode 3).sources threeHooks 1 = {⟨0, 1⟩, ⟨1, 2⟩} := by
  rw [denseNode_sources (k := 4) le_rfl, three_hooks_events]

/-- Two minimal `I_2` intervals. -/
theorem three_hooks_eventCount :
    haveI : Fact ((4 + 2) % 2 ≤ 4 - 2 * 1) := ⟨by norm_num⟩
    haveI : Fact (4 - 2 * 1 < 4 + 2) := ⟨by norm_num⟩
    eventCount (Diagram.rankProjection (n := 4 + 2) (4 - 2 * 1) ∘ Diagram.hookLetter (4 + 2))
      threeHooks = 2 := by
  rw [← sourceCount_dense (k := 4) le_rfl (by norm_num), sourceCount, three_hooks_sources]
  rfl

/-- The level-zero outgoing volume of the dense host is `2`, and each source is no longer. -/
theorem three_hooks_volume :
    (denseNode 3).outVolume threeHooks 1 = 2 ∧
      ∀ e ∈ (denseNode 3).sources threeHooks 1, e.finish - e.start ≤ 2 := by
  refine ⟨by decide, fun e he => ?_⟩
  have h := hull_length_le_volume le_rfl (denseNode 3) threeHooks he
  have hv : (denseNode 3).outVolume threeHooks 1 = 2 := by decide
  omega

/-- The dense base of three letters. -/
theorem denseBase_three : denseBase 3 = {0, 1} := by
  decide

/-- The guard accepts `[1, 2]` at allowance `2`. -/
theorem guard_accepts : Guard (N := 5) 2 (1, 2) := by
  unfold Guard
  norm_num

/-- The guard rejects `[0, 4]` at allowance `2`. -/
theorem guard_rejects : ¬ Guard (N := 5) 2 (0, 4) := by
  unfold Guard
  norm_num

/-- A hull `[1, 2]` of a word of five letters is the pivot `[1, 3)`. -/
theorem pivotPair_example : pivotPair (N := 5) (1, 2) = (1, 3) := by
  decide

/-- The profile exponent at the manuscript's exponents is `4^{-t}`. -/
theorem zeta_manuscript (t : ℕ) (ht : 1 ≤ t) :
    min (alpha (1 / 2 - (1 / 2 : ℝ) ^ t)) (2 * (1 / 4 : ℝ) ^ t / 2) = (1 / 4 : ℝ) ^ t := by
  have h4 : (1 / 4 : ℝ) ^ t = (1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ t := by
    rw [← mul_pow]
    norm_num
  have hhalf : (1 / 2 : ℝ) ^ t ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
      _ = 1 / 2 := by norm_num
  have hpos : 0 ≤ (1 / 2 : ℝ) ^ t := by positivity
  unfold alpha
  rw [min_eq_right]
  · ring
  · rw [h4]
    nlinarith

end MonoidProduct.Jones.SamplerTransferChecks
