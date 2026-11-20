/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.LevelZeroSampler

/-!
# The level-zero source sampler: pivot and successor laws

On a sub-host `[lo, hi]` of the thinned dense host with eligible starts `E` (`s` eligible active
letters, `κ` base addresses):

* The pivot (`pivot_prob_some`, `pivot_prob_none_le`, `pivot_cost_le`): uniform among the
  eligible active letters, NONE with probability at most `1 / (6561 (s + 1)^2)` when `s ≥ 1` and
  with certainty when `s = 0`, expected cost at most `4096 √(|E| / (s + 1))`, `|E| ≤ κ`.
* The successor (`succ_correct`, `succ_cost_of_next`, `succ_reward_of_next`, `succ_tail_of_next`,
  `succ_none_of_last`, `succ_cost_le`): with a next active letter `j`, correct with probability at
  least `1 - 1/6561`, and expected cost, expected root length of a returned pair and NONE
  probability times the root length of the END window all `O(√(j - i))`; without one, NONE with
  certainty; expected cost always `O(√(hi - i + 1))`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.LevelOne

open Finset QuantumQueryComplexity MonoidProduct.Infix MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.FixedHeight.CarrierThinning
open Continuation SourceDetector EligibleFinding Lifting Transfer DenseHost SamplerPurification
open Volumes
open scoped BigOperators

variable {k N : ℕ}

/-! ### The pivot -/

section Pivot

variable (E : Finset ℕ) (w : Fin N → Option (Fin (k + 1)))

/-- The eligible active coordinates. -/
def activeElig : Finset (Fin N) := (eligCoords E).filter fun i => (w i).isSome

/-- The pivot on a nonempty eligible list is the pulled-back marked search. -/
private theorem pivot_of_pos (h : 0 < (eligCoords (N := N) E).card) :
    (pivot E : Preparation (Fin N) (Option (Fin (k + 1))) (Option (Fin N))) =
      ((CappedQueryVerifiedSearch.search h (fun _ (a : Option (Fin (k + 1))) => a.isSome)).pullback
        (BaseFinder.publicCoordinate (eligCoords E))).relabel
      (Option.map (BaseFinder.publicCoordinate (eligCoords E))) := by
  rw [pivot, dite_eq_left h]

/-- The pivot law at a public coordinate is the search law at its index. -/
private theorem pivot_prob_coord (h : 0 < (eligCoords (N := N) E).card)
    (o : Option (Fin (eligCoords (N := N) E).card)) :
    (pivot E).prob w (o.map (BaseFinder.publicCoordinate (eligCoords E))) =
      (CappedQueryVerifiedSearch.search h (fun _ (a : Option (Fin (k + 1))) => a.isSome)).prob
        (w ∘ BaseFinder.publicCoordinate (eligCoords E)) o := by
  rw [pivot_of_pos E h, Preparation.relabel_prob_of_injective _ _
    (Option.map_injective (BaseFinder.publicCoordinate_strictMono _).injective),
    Preparation.pullback_prob]

/-- The marks of the pulled-back search are the eligible active letters. -/
private theorem markedCount_pivot :
    markedCount (fun j => ((w ∘ BaseFinder.publicCoordinate (eligCoords (N := N) E)) j).isSome) =
      (activeElig E w).card := by
  unfold markedCount activeElig
  rw [← Finset.card_map ⟨_, (BaseFinder.publicCoordinate_strictMono (eligCoords E)).injective⟩]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨BaseFinder.publicCoordinate_mem _ j, hj⟩
  · rintro ⟨hi, ha⟩
    obtain ⟨j, rfl⟩ := BaseFinder.exists_publicCoordinate _ i hi
    exact ⟨j, ha, rfl⟩

/-- Only eligible active letters are returned. -/
theorem pivot_prob_some_of_not (i : Fin N) (h : i ∉ activeElig E w) :
    (pivot E).prob w (some i) = 0 := by
  by_cases hiE : i ∈ eligCoords (N := N) E
  · have hc : 0 < (eligCoords (N := N) E).card := Finset.card_pos.mpr ⟨i, hiE⟩
    obtain ⟨j, rfl⟩ := BaseFinder.exists_publicCoordinate _ i hiE
    have ha : (w (BaseFinder.publicCoordinate (eligCoords E) j)).isSome = false := by
      simpa [activeElig, hiE] using h
    rw [← Option.map_some, pivot_prob_coord E w hc]
    exact CappedQueryVerifiedSearch.search_verified hc _ _ j ha
  · unfold pivot
    split_ifs with hc
    · rw [Preparation.relabel_prob]
      refine Finset.sum_eq_zero fun o _ => ?_
      rw [ite_eq_right_iff]
      intro ho
      cases o with
      | none => simp at ho
      | some j =>
        simp only [Option.map_some, Option.some.injEq] at ho
        exact absurd (ho ▸ BaseFinder.publicCoordinate_mem _ j) hiE
    · simp [Preparation.pure_prob]

/-- The pivot is uniform among the eligible active letters. -/
theorem pivot_prob_some (i : Fin N) (h : i ∈ activeElig E w) :
    ((activeElig E w).card : ℝ) * (pivot E).prob w (some i) = 1 - (pivot E).prob w none := by
  have hi := Finset.mem_filter.mp h
  have hc : 0 < (eligCoords (N := N) E).card := Finset.card_pos.mpr ⟨i, hi.1⟩
  obtain ⟨j, rfl⟩ := BaseFinder.exists_publicCoordinate _ i hi.1
  rw [← Option.map_some, pivot_prob_coord E w hc, ← Option.map_none, pivot_prob_coord E w hc,
    ← markedCount_pivot E w]
  exact CappedQueryVerifiedSearch.search_uniform hc _ _ j hi.2

/-- Without eligible active letters the pivot search returns NONE with certainty. -/
theorem pivot_prob_none_of_empty (h : activeElig E w = ∅) : (pivot E).prob w none = 1 := by
  have hs := (pivot E).sum_prob w
  rw [Fintype.sum_option, Finset.sum_eq_zero fun i _ =>
    pivot_prob_some_of_not E w i (by simp [h])] at hs
  simpa using hs

/-- With eligible active letters NONE is unlikely. -/
theorem pivot_prob_none_le (h : (activeElig E w).Nonempty) :
    (pivot E).prob w none ≤ 1 / (6561 * (((activeElig E w).card : ℝ) + 1) ^ 2) := by
  obtain ⟨i, hi⟩ := h
  have hc : 0 < (eligCoords (N := N) E).card :=
    Finset.card_pos.mpr ⟨i, (Finset.mem_filter.mp hi).1⟩
  have hr : 0 < markedCount
      (fun j => ((w ∘ BaseFinder.publicCoordinate (eligCoords (N := N) E)) j).isSome) := by
    rw [markedCount_pivot]
    exact Finset.card_pos.mpr ⟨i, hi⟩
  rw [← Option.map_none, pivot_prob_coord E w hc, ← markedCount_pivot E w]
  exact CappedQueryVerifiedSearch.search_failure hc _ _ hr

/-- The expected cost of the pivot search. -/
theorem pivot_cost_le :
    (pivot E).cost w ≤
      4096 * Real.sqrt (((eligCoords (N := N) E).card : ℝ) / ((activeElig E w).card + 1)) := by
  by_cases hc : 0 < (eligCoords (N := N) E).card
  · rw [pivot_of_pos E hc, ← markedCount_pivot E w]
    exact CappedQueryVerifiedSearch.search_cost_le hc _ _
  · unfold pivot
    rw [dite_eq_right hc]
    change (0 : ℝ) ≤ _
    positivity

end Pivot

/-- On a host of `NodeDuals`, the eligible active coordinates are the level-zero sources. -/
theorem card_activeElig {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) {lo hi : ℕ}
    {E : Finset ℕ} (hE : E ⊆ pieceBase hB σ lo hi) (w : Fin N → Option (Fin (k + 1))) :
    (activeElig E w).card = sourceCount 0 (subHost hB σ lo hi E) w := by
  rw [sourceCount_zero, ← Finset.card_image_of_injective _ Fin.val_injective]
  congr 1
  ext z
  simp only [Finset.mem_image, activeElig, eligCoords, eligActive, subHost, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_activePositions]
  constructor
  · rintro ⟨i, ⟨hiE, ha⟩, rfl⟩
    have hb := Finset.mem_filter.mp (hE hiE)
    exact ⟨hiE, ⟨i.isLt, ha⟩, hb.2.1, hb.2.2.le⟩
  · rintro ⟨hzE, ⟨hzN, ha⟩, -, -⟩
    exact ⟨⟨z, hzN⟩, ⟨hzE, ha⟩, rfl⟩

/-- The public eligible list has at most `κ` coordinates. -/
theorem card_eligCoords_le {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) {lo hi : ℕ}
    {E : Finset ℕ} (hE : E ⊆ pieceBase hB σ lo hi) :
    (eligCoords (N := N) E).card ≤ (pieceBase hB σ lo hi).card := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  refine Finset.card_le_card fun z hz => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  exact hE (Finset.mem_filter.mp hi).2

/-! ### The successor -/

section Succ

variable (hi : ℕ) (w : Fin N → Option (Fin (k + 1))) (i : Fin N)

/-- Inside the host the successor is the pulled-back window search. -/
private theorem succ_of (h : i.val ≤ hi ∧ hi + 1 ≤ N) :
    (succ hi i : Preparation (Fin N) (Option (Fin (k + 1))) (Option (Fin N))) =
      ((SuccessorWindows.successor (n := hi + 1) (fun _ (a : Option (Fin (k + 1))) => a.isSome)
        (i.val + 1) (by omega)).pullback (hostEmb hi h.2)).relabel
      (Option.map (hostEmb hi h.2)) := by
  rw [succ, dite_eq_left h]

/-- Outside the host the successor returns NONE at no cost. -/
private theorem succ_of_not (h : ¬(i.val ≤ hi ∧ hi + 1 ≤ N)) :
    (succ hi i : Preparation (Fin N) (Option (Fin (k + 1))) (Option (Fin N))) =
      Preparation.pure none := by
  rw [succ, dite_eq_right h]

/-- The host embedding is injective. -/
private theorem hostEmb_injective (h : hi + 1 ≤ N) : Function.Injective (hostEmb hi h) :=
  fun _ _ he => Fin.ext (congrArg Fin.val he :)

/-- The successor law at a host coordinate is the window-search law there. -/
private theorem succ_prob_emb (h : i.val ≤ hi ∧ hi + 1 ≤ N) (o : Option (Fin (hi + 1))) :
    (succ hi i).prob w (o.map (hostEmb hi h.2)) =
      (SuccessorWindows.successor (n := hi + 1) (fun _ (a : Option (Fin (k + 1))) => a.isSome)
        (i.val + 1) (by omega)).prob (w ∘ hostEmb hi h.2) o := by
  rw [succ_of hi i h, Preparation.relabel_prob_of_injective _ _
    (Option.map_injective (hostEmb_injective hi h.2)), Preparation.pullback_prob]

/-- No coordinate beyond the host is returned. -/
private theorem succ_prob_out (j : Fin N) (hj : hi < j.val) : (succ hi i).prob w (some j) = 0 := by
  by_cases h : i.val ≤ hi ∧ hi + 1 ≤ N
  · rw [succ_of hi i h, Preparation.relabel_prob]
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [ite_eq_right_iff]
    intro ho
    cases o with
    | none => simp at ho
    | some z =>
      simp only [Option.map_some, Option.some.injEq] at ho
      have hz := z.isLt
      rw [← ho] at hj
      exact absurd hj (by simp only [hostEmb]; omega)
  · simp [succ_of_not hi i h, Preparation.pure_prob]

/-- Identity letters strictly between `i` and the host coordinate `z` are unmarked in the window
search. -/
private theorem succ_first (h : i.val ≤ hi ∧ hi + 1 ≤ N) (z : Fin (hi + 1))
    (hgap : ∀ y : Fin N, i < y → y < hostEmb hi h.2 z → w y = none) :
    ∀ y : Fin (hi + 1), i.val + 1 ≤ (y : ℕ) → y < z →
      (fun _ (a : Option (Fin (k + 1))) => a.isSome) y ((w ∘ hostEmb hi h.2) y) = false := by
  intro y hy hyz
  have hw := hgap (hostEmb hi h.2 y) (Fin.lt_def.mpr (by simp only [hostEmb]; omega))
    (Fin.lt_def.mpr (by simpa only [hostEmb] using Fin.lt_def.mp hyz))
  simp [hw]

/-- Only later active letters of the host are returned. -/
theorem succ_verified (j : Fin N) (h : (succ hi i).prob w (some j) ≠ 0) :
    i < j ∧ j.val ≤ hi ∧ (w j).isSome = true := by
  by_cases hc : i.val ≤ hi ∧ hi + 1 ≤ N
  · by_cases hj : j.val ≤ hi
    · obtain ⟨z, rfl⟩ : ∃ z : Fin (hi + 1), hostEmb hi hc.2 z = j := ⟨⟨j.val, by omega⟩, rfl⟩
      rw [← Option.map_some, succ_prob_emb hi w i hc] at h
      by_contra hn
      apply h
      unfold SuccessorWindows.successor
      apply SuccessorWindows.run_verified
      by_cases hz : i.val < z.val
      · right
        have ha : ¬(w (hostEmb hi hc.2 z)).isSome = true := fun ha =>
          hn ⟨Fin.lt_def.mpr hz, hj, ha⟩
        simpa using ha
      · left
        omega
    · exact absurd (succ_prob_out hi w i j (by omega)) h
  · exact absurd (by simp [succ_of_not hi i hc, Preparation.pure_prob]) h

/-- The next active letter is returned with probability at least `1 - 1/6561`. -/
theorem succ_correct (hih : i.val ≤ hi) (hN : hi + 1 ≤ N) {j : Fin N} (hij : i < j)
    (hjhi : j.val ≤ hi) (hja : (w j).isSome = true)
    (hgap : ∀ z : Fin N, i < z → z < j → w z = none) :
    1 - 1 / 6561 ≤ (succ hi i).prob w (some j) := by
  have hc : i.val ≤ hi ∧ hi + 1 ≤ N := ⟨hih, hN⟩
  obtain ⟨z, rfl⟩ : ∃ z : Fin (hi + 1), hostEmb hi hc.2 z = j := ⟨⟨j.val, by omega⟩, rfl⟩
  rw [← Option.map_some, succ_prob_emb hi w i hc]
  exact SuccessorWindows.successor_correct _ _ _ _ z (Fin.lt_def.mp hij) hja
    (succ_first hi w i hc z hgap)

/-- Without a later active letter in the host the search returns NONE with certainty. -/
theorem succ_none_of_last (hgap : ∀ z : Fin N, i < z → z.val ≤ hi → w z = none) :
    (succ hi i).prob w none = 1 := by
  by_cases hc : i.val ≤ hi ∧ hi + 1 ≤ N
  · rw [← Option.map_none, succ_prob_emb hi w i hc]
    unfold SuccessorWindows.successor
    refine SuccessorWindows.run_empty _ _ _ _ _ _ fun z hz => ?_
    have hw := hgap (hostEmb hi hc.2 z) (Fin.lt_def.mpr (by simp only [hostEmb]; omega))
      (by simp only [hostEmb]; omega)
    simp [hw]
  · simp [succ_of_not hi i hc, Preparation.pure_prob]

/-- With a next active letter `j` the expected cost is `O(√(j - i))`. -/
theorem succ_cost_of_next (hih : i.val ≤ hi) (hN : hi + 1 ≤ N) {j : Fin N} (hij : i < j)
    (hjhi : j.val ≤ hi) (hja : (w j).isSome = true)
    (hgap : ∀ z : Fin N, i < z → z < j → w z = none) :
    (succ hi i).cost w ≤ 47185930 * Real.sqrt ((j.val - i.val : ℕ) : ℝ) := by
  have hc : i.val ≤ hi ∧ hi + 1 ≤ N := ⟨hih, hN⟩
  obtain ⟨z, rfl⟩ : ∃ z : Fin (hi + 1), hostEmb hi hc.2 z = j := ⟨⟨j.val, by omega⟩, rfl⟩
  have hb := SuccessorWindows.successor_cost_of_exists
    (fun _ (a : Option (Fin (k + 1))) => a.isSome) (i.val + 1) (by omega)
    (w ∘ hostEmb hi hc.2) z (Fin.lt_def.mp hij) hja (succ_first hi w i hc z hgap)
  have he : (z : ℕ) - (i.val + 1) + 1 = (hostEmb hi hc.2 z).val - i.val := by
    have := Fin.lt_def.mp hij
    simp only [hostEmb] at this ⊢
    omega
  rw [he] at hb
  rw [succ_of hi i hc]
  exact hb

/-- The expected cost is always `O(√(hi - i + 1))`. -/
theorem succ_cost_le : (succ hi i).cost w ≤ 56623116 * Real.sqrt ((hi - i.val + 1 : ℕ) : ℝ) := by
  by_cases hc : i.val ≤ hi ∧ hi + 1 ≤ N
  · have hb := SuccessorWindows.successor_cost_of_empty
      (fun _ (a : Option (Fin (k + 1))) => a.isSome) (i.val + 1) (by omega) (w ∘ hostEmb hi hc.2)
    rw [show hi + 1 - (i.val + 1) + 1 = hi - i.val + 1 by omega] at hb
    rw [succ_of hi i hc]
    exact hb
  · rw [succ_of_not hi i hc]
    change (0 : ℝ) ≤ _
    positivity

/-- With a next active letter `j` the expected root length of a returned pair is `O(√(j - i))`,
erroneous returns included. -/
theorem succ_reward_of_next (hih : i.val ≤ hi) (hN : hi + 1 ≤ N) {j : Fin N} (hij : i < j)
    (hjhi : j.val ≤ hi) (hja : (w j).isSome = true)
    (hgap : ∀ z : Fin N, i < z → z < j → w z = none) :
    ∑ j', (succ hi i).prob w (some j') * Real.sqrt ((j'.val - i.val + 1 : ℕ) : ℝ) ≤
      20 * Real.sqrt ((j.val - i.val : ℕ) : ℝ) := by
  have hc : i.val ≤ hi ∧ hi + 1 ≤ N := ⟨hih, hN⟩
  obtain ⟨z, rfl⟩ : ∃ z : Fin (hi + 1), hostEmb hi hc.2 z = j := ⟨⟨j.val, by omega⟩, rfl⟩
  have hb := SuccessorWindows.successor_pairReward_of_exists
    (fun _ (a : Option (Fin (k + 1))) => a.isSome) (i.val + 1) (by omega)
    (w ∘ hostEmb hi hc.2) z (Fin.lt_def.mp hij) hja (succ_first hi w i hc z hgap)
  have he : (z : ℕ) - (i.val + 1) + 1 = (hostEmb hi hc.2 z).val - i.val := by
    have := Fin.lt_def.mp hij
    simp only [hostEmb] at this ⊢
    omega
  rw [he] at hb
  refine le_trans ?_ hb
  rw [← Fintype.sum_of_injective (hostEmb hi hc.2) (hostEmb_injective hi hc.2)
    (fun y => (succ hi i).prob w (some (hostEmb hi hc.2 y)) *
      Real.sqrt (((hostEmb hi hc.2 y).val - i.val + 1 : ℕ) : ℝ)) _ ?_ fun _ => rfl]
  · unfold SuccessorWindows.pairReward
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Option.map_some, succ_prob_emb hi w i hc]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Preparation.prob_nonneg _ _ _)
    exact_mod_cast (show (hostEmb hi hc.2 y).val - i.val + 1 ≤ (y : ℕ) - (i.val + 1) + 2 by
      simp only [hostEmb]; omega)
  · intro y hy
    have hy' : hi < y.val := by
      by_contra hle
      exact hy ⟨⟨y.val, by omega⟩, rfl⟩
    rw [succ_prob_out hi w i y hy', zero_mul]

/-- With a next active letter `j` a false NONE pays the END window: its probability times
`√(hi - i + 1)` is at most `2 √(j - i)`. -/
theorem succ_tail_of_next (hih : i.val ≤ hi) (hN : hi + 1 ≤ N) {j : Fin N} (hij : i < j)
    (hjhi : j.val ≤ hi) (hja : (w j).isSome = true)
    (hgap : ∀ z : Fin N, i < z → z < j → w z = none) :
    (succ hi i).prob w none * Real.sqrt ((hi - i.val + 1 : ℕ) : ℝ) ≤
      2 * Real.sqrt ((j.val - i.val : ℕ) : ℝ) := by
  have hc : i.val ≤ hi ∧ hi + 1 ≤ N := ⟨hih, hN⟩
  obtain ⟨z, rfl⟩ : ∃ z : Fin (hi + 1), hostEmb hi hc.2 z = j := ⟨⟨j.val, by omega⟩, rfl⟩
  have hb := successor_none_tail
    (fun _ (a : Option (Fin (k + 1))) => a.isSome) (i.val + 1) (by omega)
    (w ∘ hostEmb hi hc.2) z (Fin.lt_def.mp hij) hja (succ_first hi w i hc z hgap)
  have he : (z : ℕ) - (i.val + 1) + 1 = (hostEmb hi hc.2 z).val - i.val := by
    have := Fin.lt_def.mp hij
    simp only [hostEmb] at this ⊢
    omega
  rw [he, show hi + 1 - (i.val + 1) + 1 = hi - i.val + 1 by omega] at hb
  rw [← Option.map_none, succ_prob_emb hi w i hc]
  exact hb

end Succ

end MonoidProduct.Jones.LevelOne
