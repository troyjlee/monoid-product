/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.OneGuessWindow
import MonoidProduct.Jones.LiftingChecks

/-!
# Regression checks for the source sampler

On six strands (`k = 4`, `p_1 = 2`, `p_2 = 0`), at source level one:

* in `h_0 h_2 h_0 h_2` on the host `[0, 3]` with eligible starts `{0, 1, 2}`, the overlapping
  pair `[0, 1]`, `[1, 2]` is a valid nontarget pair (`fourHooks_split_valid`), the same pair
  claiming a target bridge is invalid (`fourHooks_target_invalid`), `[2, 3]` is a valid END
  (`fourHooks_end_valid`) and `[1, 2]` is not (`fourHooks_end_invalid`): the later event
  `[2, 3]` lies in `[2, 4)`;
* in `h_0 h_2 h_4` on `[0, 2]` the pair `[0, 1]`, `[1, 2]` is a valid target pair
  (`threeHooks_target_valid`);
* constants: the error exponent, the number of stages, the good stopping window, the number of
  allowance guesses and the dense allowance at small values (`constants`).

The rank conditions are decided from the event lists: a window has rank at most `p_q` exactly
when it contains a level-`q` event (`rank_le_iff_event`).
-/

namespace MonoidProduct.Jones.SourceSamplerChecks

open Finset Continuation SourceSampling SamplerTransferChecks LiftingChecks

variable {k N : ℕ}

/-- A window has rank at most `p_q` exactly when it contains a level-`q` event. -/
theorem rank_le_iff_event {q : ℕ} (hq : 2 * q + k % 2 ≤ k) (w : Fin N → Option (Fin (k + 1)))
    (a b : ℕ) :
    (win w a b).rank ≤ pth k q ↔ ∃ e ∈ jonesEvents w q, a ≤ e.start ∧ e.finish + 1 ≤ b := by
  have := levelFact (k := k) (t := q) hq
  have h := RankFinder.rank_le_iff_contains (p := pth k q) (Diagram.hookLetter (k + 2)) w ⟨a, b⟩
  change _ ↔ ∃ x y, RankFinder.RankMinimal (pth k q) _ w x y ∧ a ≤ x ∧ y ≤ b at h
  rw [h]
  constructor
  · rintro ⟨x, y, hm, hx, hy⟩
    have hxy := hm.1
    refine ⟨⟨x, y - 1⟩, (mem_jonesEvents_iff_rankMinimal w hq x (y - 1)).mpr ?_, hx, ?_⟩
    · rwa [Nat.sub_add_cancel (by omega)]
    · change y - 1 + 1 ≤ b
      omega
  · rintro ⟨e, he, hx, hy⟩
    exact ⟨e.start, e.finish + 1, (mem_jonesEvents_iff_rankMinimal w hq _ _).mp he, hx, hy⟩

/-- An event's window is rank-minimal. -/
theorem rmin_of_event {q : ℕ} (hq : 2 * q + k % 2 ≤ k) (w : Fin N → Option (Fin (k + 1)))
    {a b : ℕ} (h : (⟨a, b⟩ : Hull) ∈ jonesEvents w q) : RMin q w a (b + 1) :=
  (mem_jonesEvents_iff_rankMinimal w hq a b).mp h

/-- The level-one events of `h_0 h_2 h_0 h_2`. -/
theorem four_events_one : jonesEvents fourHooks 1 = {⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩} := by
  decide

/-- `h_0 h_2 h_0 h_2` has no level-two event. -/
theorem four_events_two : jonesEvents fourHooks 2 = ∅ := by
  decide

/-- The level-two events of `h_0 h_2 h_4`. -/
theorem three_events_two : jonesEvents threeHooks 2 = {⟨0, 2⟩} := by
  decide

/-- `[0, 1]`, `[1, 2]` is a valid nontarget pair of `h_0 h_2 h_0 h_2` on `[0, 3]`. -/
theorem fourHooks_split_valid :
    pairValid 1 0 3 {0, 1, 2} false ((0, 1) : Fin 4 × Fin 4) (1, 2) fourHooks = true := by
  simp only [pairValid, decide_eq_true_eq]
  refine ⟨by decide, rmin_of_event (by norm_num) fourHooks (by decide),
    rmin_of_event (by norm_num) fourHooks (by decide), ?_, ?_⟩
  · refine lt_of_not_ge fun h => ?_
    obtain ⟨e, he, h1, h2⟩ := (rank_le_iff_event (q := 1) (by norm_num) fourHooks 1 2).mp h
    rw [four_events_one] at he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp_all
  · simp only [Bool.false_eq_true, iff_false, not_le]
    refine lt_of_not_ge fun h => ?_
    obtain ⟨e, he, -, -⟩ := (rank_le_iff_event (q := 2) (by norm_num) fourHooks 0 3).mp h
    rw [four_events_two] at he
    exact absurd he (notMem_empty e)

/-- The same pair claiming a target bridge is invalid. -/
theorem fourHooks_target_invalid :
    pairValid 1 0 3 {0, 1, 2} true ((0, 1) : Fin 4 × Fin 4) (1, 2) fourHooks = false := by
  simp only [pairValid, decide_eq_false_iff_not]
  intro h
  obtain ⟨e, he, -, -⟩ :=
    (rank_le_iff_event (q := 2) (by norm_num) fourHooks 0 3).mp (h.2.2.2.2.mpr (by simp))
  rw [four_events_two] at he
  exact absurd he (notMem_empty e)

/-- `[2, 3]` is a valid END of `h_0 h_2 h_0 h_2` on `[0, 3]`. -/
theorem fourHooks_end_valid :
    endValid 1 0 3 {0, 1, 2} ((2, 3) : Fin 4 × Fin 4) fourHooks = true := by
  simp only [endValid, decide_eq_true_eq]
  refine ⟨by decide, rmin_of_event (by norm_num) fourHooks (by decide), ?_⟩
  refine lt_of_not_ge fun h => ?_
  obtain ⟨e, he, h1, h2⟩ := (rank_le_iff_event (q := 1) (by norm_num) fourHooks 3 4).mp h
  rw [four_events_one] at he
  simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> simp_all

/-- `[1, 2]` is not an END: the later event `[2, 3]` lies in `[2, 4)`. -/
theorem fourHooks_end_invalid :
    endValid 1 0 3 {0, 1, 2} ((1, 2) : Fin 4 × Fin 4) fourHooks = false := by
  simp only [endValid, decide_eq_false_iff_not]
  intro h
  refine absurd h.2.2 (not_lt.mpr ?_)
  exact (rank_le_iff_event (q := 1) (by norm_num) fourHooks 2 4).mpr
    ⟨⟨2, 3⟩, by rw [four_events_one]; decide, le_rfl, le_rfl⟩

/-- `[0, 1]`, `[1, 2]` is a valid target pair of `h_0 h_2 h_4` on `[0, 2]`. -/
theorem threeHooks_target_valid :
    pairValid 1 0 2 {0, 1} true ((0, 1) : Fin 3 × Fin 3) (1, 2) threeHooks = true := by
  simp only [pairValid, decide_eq_true_eq]
  refine ⟨by decide, rmin_of_event (by norm_num) threeHooks (by decide),
    rmin_of_event (by norm_num) threeHooks (by decide), ?_, ?_⟩
  · refine lt_of_not_ge fun h => ?_
    obtain ⟨e, he, h1, h2⟩ := (rank_le_iff_event (q := 1) (by norm_num) threeHooks 1 2).mp h
    rw [three_hooks_events] at he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;> simp_all
  · simp only [iff_true]
    exact (rank_le_iff_event (q := 2) (by norm_num) threeHooks 0 3).mpr
      ⟨⟨0, 2⟩, by rw [three_events_two]; decide, le_rfl, le_rfl⟩

/-- Constants at small values. -/
theorem constants :
    errExpAt 1 = 7 ∧ errExpAt 8 = 10 ∧ stagesAt 64 = 20 ∧ goodScale 64 = 1 ∧
      goodScale 128 = 2 ∧ guessCount 1 1 = 6 ∧ denseAllow 1 10 = 70 := by
  decide

end MonoidProduct.Jones.SourceSamplerChecks
