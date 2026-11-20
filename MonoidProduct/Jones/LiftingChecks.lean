/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Lifting
import MonoidProduct.Jones.FinderChecks

/-!
# Regression checks for the lifting

On six strands (`k = 4`):

* in `h_0 h_2 h_0 h_2` the level-one events `[0, 1]`, `[1, 2]`, `[2, 3]` overlap, and the pair
  `[0, 1]`, `[1, 2]` is a nontarget pair (`h_0 h_2 h_0 = h_0 h_2` keeps rank two): a valid split
  of the host `[0, 3]`.  Its pivot has rank `1`, the left child keeps no source and the right child
  the two later ones (`split_sound`, `split_rank`, `split_left`, `split_right`);
* on the thinned host `[0, 3]` with base `{0}` the same split is valid, but the right child has an
  empty base and is omitted (`thin_split_sound`, `thin_right_base`);
* in `h_0 h_2 h_4` the pair `[0, 1]`, `[1, 2]` is a target, a positive terminal, and `[1, 2]` is an
  END whose rank is the number of sources, so it is not central (`target_sound`, `end_sound`,
  `end_rank`);
* the exponents at levels two and three are `θ_2 = 1/4`, `δ_2 = 1/8`, `θ_3 = 3/8`, `δ_3 = 1/32`
  (`exponents_two`, `exponents_three`).
-/

namespace MonoidProduct.Jones.LiftingChecks

open Continuation EligibleFinding SamplerTransferChecks Lifting SamplerBudget EventHierarchy

variable {k N : ℕ}

/-- A consecutive pair whose pair hull is an event of the next level has a target bridge. -/
theorem bridge_of_mem {w : Fin N → Option (Fin (k + 1))} {t A B : ℕ} {e f : Hull}
    (hc : Consecutive (intervalEvents w t A B) e f)
    (h : pairHull e f ∈ intervalEvents w (t + 1) A B) : rankBridge w t e f := by
  rw [intervalEvents_succ, mem_next] at h
  obtain ⟨e', f', hc', hb, heq⟩ := h
  have hord := intervalEvents_strictlyOrdered w t A B
  have hs : e'.start = e.start := by
    have := congrArg Hull.start heq
    simpa [pairHull] using this
  obtain rfl := hord.1 e' hc'.1 e hc.1 hs
  obtain rfl := consecutive_successor_unique hord hc' hc
  exact hb

/-- A consecutive pair whose pair hull is not an event of the next level has a nontarget
bridge. -/
theorem not_bridge_of_not_mem {w : Fin N → Option (Fin (k + 1))} {t A B : ℕ} {e f : Hull}
    (hc : Consecutive (intervalEvents w t A B) e f)
    (h : pairHull e f ∉ intervalEvents w (t + 1) A B) : ¬ rankBridge w t e f := fun hb =>
  h (by rw [intervalEvents_succ, mem_next]; exact ⟨e, f, hc, hb, rfl⟩)

/-- `h_0 h_2 h_0 h_2` on six strands. -/
def fourHooks : Fin 4 → Option (Fin 5) := ![some 0, some 2, some 0, some 2]

/-- Its level-one events overlap. -/
theorem four_events : intervalEvents fourHooks 1 0 3 = {⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩} := by
  decide

/-- The host `[0, 3]` with base and eligible starts `{0, 1, 2}`. -/
def full : Node := ⟨0, 3, {0, 1, 2}, {0, 1, 2}, fun _ => 0⟩

/-- `[0, 1]`, `[1, 2]` is a valid nontarget pair of `[0, 3]`. -/
theorem split_sound : SourceLabel.Sound fourHooks 1 full (.split ⟨0, 1⟩ ⟨1, 2⟩) := by
  have hc : Consecutive (intervalEvents fourHooks 1 0 3) ⟨0, 1⟩ ⟨1, 2⟩ := by
    unfold Consecutive
    decide
  refine ⟨hc, by decide, not_bridge_of_not_mem hc ?_⟩
  decide

/-- Its pivot has rank one. -/
theorem split_rank : sourceRank fourHooks 1 full ⟨0, 1⟩ = 1 := by
  decide

/-- The left child keeps no source. -/
theorem split_left : ((full.leftChild ⟨0, 1⟩ ⟨1, 2⟩).sources fourHooks 1).card = 0 := by
  decide

/-- The right child keeps the two later sources. -/
theorem split_right : ((full.rightChild ⟨0, 1⟩ ⟨1, 2⟩).sources fourHooks 1).card = 2 := by
  decide

/-- The thinned host `[0, 3]` with base and eligible starts `{0}`. -/
def thin : Node := ⟨0, 3, {0}, {0}, fun _ => 0⟩

/-- The same split is valid on the thinned host. -/
theorem thin_split_sound : SourceLabel.Sound fourHooks 1 thin (.split ⟨0, 1⟩ ⟨1, 2⟩) := by
  have hc : Consecutive (intervalEvents fourHooks 1 0 3) ⟨0, 1⟩ ⟨1, 2⟩ := by
    unfold Consecutive
    decide
  refine ⟨hc, by decide, not_bridge_of_not_mem hc ?_⟩
  decide

/-- Its right child has an empty base. -/
theorem thin_right_base : (thin.rightChild ⟨0, 1⟩ ⟨1, 2⟩).base = ∅ := by
  decide

/-- In `h_0 h_2 h_4` the pair `[0, 1]`, `[1, 2]` is a target. -/
theorem target_sound :
    SourceLabel.Sound threeHooks 1 FinderChecks.host (.target ⟨0, 1⟩ ⟨1, 2⟩) := by
  have hc : Consecutive (intervalEvents threeHooks 1 0 2) ⟨0, 1⟩ ⟨1, 2⟩ := by
    unfold Consecutive
    decide
  refine ⟨hc, by decide, bridge_of_mem hc ?_⟩
  decide

/-- `[1, 2]` is the last level-one event. -/
theorem end_sound : SourceLabel.Sound threeHooks 1 FinderChecks.host (.last ⟨1, 2⟩) := by
  unfold SourceLabel.Sound IsEnd
  decide

/-- The END has rank `s = 2`. -/
theorem end_rank : sourceRank threeHooks 1 FinderChecks.host ⟨1, 2⟩ = 2 := by
  decide

/-- `θ_2 = 1/4` and `δ_2 = 1/8`. -/
theorem exponents_two : beta 0 = 1 / 4 ∧ gamma 0 (1 / 2) / 2 = 1 / 8 := by
  have h := exponents_explicit (t := 1) le_rfl
  norm_num at h ⊢
  exact h

/-- `θ_3 = 3/8` and `δ_3 = 1/32`. -/
theorem exponents_three : beta (1 / 4) = 3 / 8 ∧ gamma (1 / 4) (1 / 8) / 2 = 1 / 32 := by
  have h := exponents_explicit (t := 2) (by norm_num)
  norm_num at h ⊢
  exact h

end MonoidProduct.Jones.LiftingChecks
