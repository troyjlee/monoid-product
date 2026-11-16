/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Continuation

/-!
# Regressions for the weighted continuation geometry

The word `h_0 h_2 h_4 h_0` of `J_8` has the overlapping consecutive level-two events `[0, 2]`
and `[1, 3]`, whose bridge is not a target.  Splitting there duplicates the base address `1`,
which gets depth one in both children; the masses `3/2 + 3/2` exhaust the parent's `3`.  The
outgoing span of `[0, 2]` uses the successor's end `3`, not its start `1`.  Restriction can
strictly shorten a span.  An END can leave the physical interval unchanged, so descent needs the
eligible set.
-/

namespace MonoidProduct.Jones.ContinuationChecks

open MonoidProduct.Jones Continuation Volumes EventHierarchy

/-- `h_0 h_2 h_4 h_0` on eight strands. -/
def word : Fin 4 → Option (Fin 7) := ![some 0, some 2, some 4, some 0]

/-- The root node on `[0, 3]` with every base address eligible, at depth zero. -/
def root : Node := ⟨0, 3, {0, 1, 2}, {0, 1, 2}, fun _ => 0⟩

/-- The two level-two events overlap in `[1, 2]`. -/
theorem events_two : jonesEvents word 2 = {⟨0, 2⟩, ⟨1, 3⟩} := by
  decide

/-- There is no level-three event. -/
theorem events_three : jonesEvents word 3 = ∅ := by
  decide

/-- The two level-two events are consecutive in `[0, 3]`. -/
theorem consecutive_two : Consecutive (intervalEvents word 2 0 3) ⟨0, 2⟩ ⟨1, 3⟩ := by
  unfold Consecutive
  decide

/-- Their bridge is not a target. -/
theorem bridge_not_target : ¬ rankBridge word 2 ⟨0, 2⟩ ⟨1, 3⟩ := by
  intro h
  have hmem : pairHull ⟨0, 2⟩ ⟨1, 3⟩ ∈ intervalEvents word 3 0 3 := by
    rw [intervalEvents_succ]
    exact mem_next.mpr ⟨_, _, consecutive_two, h, rfl⟩
  have hempty : intervalEvents word 3 0 3 = ∅ := by decide
  simp [hempty] at hmem

/-- A valid nontarget pair split at the root. -/
theorem pairSplit_root : IsPairSplit word 2 root ⟨0, 2⟩ ⟨1, 3⟩ :=
  ⟨consecutive_two, by decide, bridge_not_target⟩

/-- Both children keep the duplicated address `1`, at depth one. -/
theorem duplicated_address :
    (root.leftChild ⟨0, 2⟩ ⟨1, 3⟩).base = {0, 1} ∧
      (root.rightChild ⟨0, 2⟩ ⟨1, 3⟩).base = {1, 2} ∧
      (root.leftChild ⟨0, 2⟩ ⟨1, 3⟩).depth 1 = 1 ∧
      (root.rightChild ⟨0, 2⟩ ⟨1, 3⟩).depth 1 = 1 := by
  decide

/-- The masses: `3/2 + 3/2 = 3`, with no gap address lost. -/
theorem masses :
    root.mass = 3 ∧ (root.leftChild ⟨0, 2⟩ ⟨1, 3⟩).mass = 3 / 2 ∧
      (root.rightChild ⟨0, 2⟩ ⟨1, 3⟩).mass = 3 / 2 := by
  have hl : (root.leftChild ⟨0, 2⟩ ⟨1, 3⟩).base = {0, 1} := by decide
  have hr : (root.rightChild ⟨0, 2⟩ ⟨1, 3⟩).base = {1, 2} := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp [root, Node.mass, mass, weight]
  · simp only [Node.mass, hl]
    simp [root, Node.leftChild, mass, weight, splitDepth]
    norm_num
  · simp only [Node.mass, hr]
    simp [root, Node.rightChild, mass, weight, splitDepth]
    norm_num

/-- Source counts `s_L + s_R + 1 = s`: `0 + 1 + 1 = 2` (the successor `[1, 3]` is eligible on the
right). -/
theorem sources_split :
    root.sources word 2 = {⟨0, 2⟩, ⟨1, 3⟩} ∧
      (root.leftChild ⟨0, 2⟩ ⟨1, 3⟩).sources word 2 = ∅ ∧
      (root.rightChild ⟨0, 2⟩ ⟨1, 3⟩).sources word 2 = {⟨1, 3⟩} := by
  decide

/-- The outgoing span of `[0, 2]` is measured to its successor's end `3`. -/
theorem outSpan_successor_end : outSpan (intervalEvents word 2 0 3) 3 ⟨0, 2⟩ = 3 := by
  decide

/-- The outgoing volumes `U_3`: `0 + 7 ≤ 13`. -/
theorem volumes_split :
    root.outVolume word 3 = 13 ∧ (root.leftChild ⟨0, 2⟩ ⟨1, 3⟩).outVolume word 3 = 0 ∧
      (root.rightChild ⟨0, 2⟩ ⟨1, 3⟩).outVolume word 3 = 7 := by
  decide

/-- Restriction can strictly shorten a span: `[1, 2]` loses its successor `[2, 3]` in `[0, 2]`. -/
theorem restriction_shortens :
    outSpan (intervalEvents word 1 0 3) 3 ⟨1, 2⟩ = 2 ∧
      outSpan (intervalEvents word 1 0 2) 2 ⟨1, 2⟩ = 1 := by
  decide

/-- The root with only the address `1` eligible. -/
def lateRoot : Node := ⟨0, 3, {0, 1, 2}, {1}, fun _ => 0⟩

/-- An END at the last level-two event `[1, 3]`. -/
theorem end_late : IsEnd word 2 lateRoot ⟨1, 3⟩ := by
  refine ⟨by decide, by decide, ?_⟩
  decide

/-- The END child has the same physical interval; only the eligible set shrinks. -/
theorem end_same_interval :
    (lateRoot.endChild ⟨1, 3⟩).lo = lateRoot.lo ∧ (lateRoot.endChild ⟨1, 3⟩).hi = lateRoot.hi ∧
      (lateRoot.endChild ⟨1, 3⟩).eligible = ∅ := by
  decide

end MonoidProduct.Jones.ContinuationChecks
