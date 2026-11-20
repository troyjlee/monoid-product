/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.LevelOne
import MonoidProduct.Jones.SourceSamplerChecks

/-!
# Regression checks for the level-zero sampler

On six strands (`k = 4`, hook letters `Fin 5`):

* the bridge relation (`bridge_checks`): `h_0 h_2` and `h_0 h_4` are bridges (rank `2 = p_1`),
  `h_0 h_1` and `h_0 h_0` are not (rank `4`);
* in `h_0 h_2 h_0 h_2` on the host `[0, 3]` with eligible starts `{0, 1, 2}`: the pair `(0, 1)`
  with letters `h_0, h_2` is valid and is a target (`fourHooks_pair_valid`,
  `fourHooks_pair_kind`); the pair `(0, 2)` is not valid, the letter at `1` is a hook
  (`fourHooks_gap_invalid`); a pair displaying a wrong letter is not valid
  (`fourHooks_letter_invalid`); EMPTY is not valid (`fourHooks_empty_invalid`);
* in `h_0 h_2 1` on the host `[0, 2]` with eligible starts `{0, 1}`: END at `1` is valid
  (`endWord_last_valid`), END at `0` is not (`endWord_last_invalid`), and the pair `(0, 1)`
  with letters `h_0, h_2` is valid; with no eligible start EMPTY is valid
  (`endWord_empty_valid`).
-/

namespace MonoidProduct.Jones.LevelOneChecks

open LevelOne LiftingChecks Continuation EventHierarchy

/-- The two-letter word `h_a h_b`. -/
def pairWord (a b : Fin 5) : Fin 2 → Option (Fin 5) := ![some a, some b]

/-- The two letters of `h_a h_b` are consecutive level-zero events of `[0, 1]`. -/
theorem pairWord_consecutive (a b : Fin 5) :
    Consecutive (intervalEvents (pairWord a b) 0 0 1) ⟨(0 : Fin 2), (0 : Fin 2)⟩
      ⟨(1 : Fin 2), (1 : Fin 2)⟩ :=
  consecutive_zero (pairWord a b) le_rfl (by decide) le_rfl rfl rfl
    (fun z h1 h2 => by fin_cases z <;> simp at h1 h2)

/-- The bridge relation from the level-one events of `h_a h_b`. -/
theorem bridgeR_iff_events (a b : Fin 5) :
    bridgeR (k := 4) a b ↔ (⟨0, 1⟩ : Hull) ∈ intervalEvents (pairWord a b) 1 0 1 := by
  have hgap : ∀ z : Fin 2, (0 : Fin 2) < z → z < 1 → pairWord a b z = none := fun z h1 h2 => by
    fin_cases z <;> simp at h1 h2
  rw [← rankBridge_zero_iff (pairWord a b) (by decide) rfl rfl hgap]
  exact ⟨fun h => by rw [intervalEvents_succ, mem_next]; exact ⟨_, _, pairWord_consecutive a b,
    h, rfl⟩, fun h => bridge_of_mem (pairWord_consecutive a b) h⟩

/-- `h_0 h_2` and `h_0 h_4` are bridges; `h_0 h_1` and `h_0 h_0` are not. -/
theorem bridge_checks :
    bridgeR (k := 4) 0 2 ∧ bridgeR (k := 4) 0 4 ∧ ¬ bridgeR (k := 4) 0 1 ∧
      ¬ bridgeR (k := 4) 0 0 := by
  simp only [bridgeR_iff_events]
  decide

/-- The pair `(0, 1)` of `h_0 h_2 h_0 h_2` with its letters is valid. -/
theorem fourHooks_pair_valid :
    zvalid 0 3 {0, 1, 2} (ZLabel.pair (N := 4) (k := 4) 0 1 0 2) fourHooks = true := by
  decide

/-- The pair `(0, 1)` with letters `h_0, h_2` is a target. -/
theorem fourHooks_pair_kind :
    zkind (ZLabel.pair (N := 4) (k := 4) 0 1 0 2) = .target ⟨0, 0⟩ ⟨1, 1⟩ := by
  have h := bridge_checks.1
  simp only [zkind, h, ↓reduceIte]
  rfl

/-- The pair `(0, 2)` is not valid: the letter at `1` is a hook. -/
theorem fourHooks_gap_invalid :
    zvalid 0 3 {0, 1, 2} (ZLabel.pair (N := 4) (k := 4) 0 2 0 0) fourHooks = false := by
  decide

/-- A pair displaying a wrong letter is not valid. -/
theorem fourHooks_letter_invalid :
    zvalid 0 3 {0, 1, 2} (ZLabel.pair (N := 4) (k := 4) 0 1 0 4) fourHooks = false := by
  decide

/-- EMPTY is not valid when an eligible letter is a hook. -/
theorem fourHooks_empty_invalid :
    zvalid 0 3 {0, 1, 2} (ZLabel.empty (N := 4) (k := 4)) fourHooks = false := by
  decide

/-- The word `h_0 h_2 1`. -/
def endWord : Fin 3 → Option (Fin 5) := ![some 0, some 2, none]

/-- END at `1` is valid on `[0, 2]`: the only later letter is the identity. -/
theorem endWord_last_valid :
    zvalid 0 2 {0, 1} (ZLabel.last (N := 3) (k := 4) 1 2) endWord = true := by
  decide

/-- END at `0` is not valid: the letter at `1` is a hook. -/
theorem endWord_last_invalid :
    zvalid 0 2 {0, 1} (ZLabel.last (N := 3) (k := 4) 0 0) endWord = false := by
  decide

/-- The pair `(0, 1)` of `h_0 h_2 1` is valid, and EMPTY is valid with no eligible start. -/
theorem endWord_empty_valid :
    zvalid 0 2 {0, 1} (ZLabel.pair (N := 3) (k := 4) 0 1 0 2) endWord = true ∧
      zvalid 0 2 ∅ (ZLabel.empty (N := 3) (k := 4)) endWord = true := by
  decide

end MonoidProduct.Jones.LevelOneChecks
