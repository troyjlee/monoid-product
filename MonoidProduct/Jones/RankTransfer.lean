/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.RankLadder
import MonoidProduct.Jones.Transfer

/-!
# The rank ladder through the transfer

`square-root-products-and-optimization.tex`, proof of `jt:jones`, step 2 at level `t ≥ 1`:
"Lemma `jt:sampler-transfer` and Proposition `jt:transfer`, applied to `I_{p_t}` and `φ_{p_t}`,
compute the complete partial action.  Every member of `I_{p_t}` acts with image size at most one by
Lemma `jt:action`.  The same lemma says that its action is empty precisely when the word product
has rank below `p_t`."

Here `I_{p_t}` is the zero set of `rankProjection (k - 2t)` (rank at most `p_t = k - 2t`) and
`φ_{p_t}` is the lower action `lowerActionHom` on the patterns `Q_{p_t}`.

* `lowerAction_rank_one`: every member of `I_p` acts with image size at most one (`jt:action`).
* **`rankLossInput_of_transfer`**: the rank-loss input `RankLossInput k` of the ladder of
  `J_{k+2}` follows from the level-`0` step (`ja:initial-quotient`) and, at every level `t ≥ 1`
  with the ladder through `R_t`, a transfer sampler for `I_{p_t}` (`jt:sampler-transfer`).
  `jt:transfer` gives the complete partial action of the product (`transfer_action_hasDual`), and
  the rank loss is its emptiness (`RankLayers.rankLoss_eq_decide_lowerAction`).
* `jonesSqrtBound_of_transfer`: the same at every strand count gives `JonesSqrtBound`.

Neither the level-`0` step nor the samplers are constructed here.
-/

namespace MonoidProduct.Jones.RankLadder

open QuantumQueryComplexity Diagram RankFinder RecordRecovery Transfer

/-- **`jt:action`, image size**: every member of `I_p` (rank at most `p`) acts on `Q_p` with image
size at most one. -/
theorem lowerAction_rank_one {w p : ℕ} [Fact (w % 2 ≤ p)] (g : Diagram w)
    (hg : rankProjection p g = 0) (t t' v v' : LowerPattern w p)
    (h : lowerActionHom w p g t = some v) (h' : lowerActionHom w p g t' = some v') : v = v' :=
  lowerAction_image_subsingleton ((rankProjection_eq_zero_iff g).mp hg) h h'

/-- **The rank-loss input from the transfer**: the level-`0` step and transfer samplers for
`I_{p_t}` at the levels `t ≥ 1` give the rank-loss input of the ladder of `J_{k+2}`. -/
theorem rankLossInput_of_transfer {k : ℕ}
    (h0 : 2 + k % 2 ≤ k → Nonempty (Ladder k 0) →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, HasDual (levelLoss k 0 n) (A * Real.sqrt n))
    (hs : ∀ t : ℕ, 1 ≤ t → ∀ ht : 2 * (t + 1) + k % 2 ≤ k, Nonempty (Ladder k t) →
      haveI := levelFact (k := k) (t := t) (by omega)
      haveI : Fact (k - 2 * t < k + 2) := ⟨by omega⟩
      Nonempty (TransferSampler (Diagram.hookLetter (k + 2))
        (rankProjection (n := k + 2) (k - 2 * t)))) :
    RankLossInput k := by
  intro t ht hlad
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · exact h0 (by omega) hlad
  · classical
    have := levelFact (k := k) (t := t) (by omega)
    have : Fact (k - 2 * t < k + 2) := ⟨by omega⟩
    obtain ⟨Sm⟩ := hs t htpos ht hlad
    obtain ⟨A, hA, hact⟩ := transfer_action_hasDual Sm (lowerActionHom (k + 2) (k - 2 * t))
      lowerAction_rank_one
    refine ⟨2 * A, by positivity, fun n => ?_⟩
    have hc := HasDual.combine'
      (fun r : Unit → PT (LowerPattern (k + 2) (k - 2 * t)) => decide (∀ s, r () s = none))
      (g := fun _ (x : Fin n → Option (Fin (k + 1))) =>
        lowerActionHom (k + 2) (k - 2 * t) (MonoidProduct.wordProd (Diagram.hookLetter (k + 2)) x))
      (c := fun _ => A * Real.sqrt n) (fun _ => mul_nonneg hA (Real.sqrt_nonneg _))
      (fun _ => hact n)
    rw [Fintype.sum_unique] at hc
    refine (hc.ofEq fun x => ?_).mono (le_of_eq (by ring))
    have hpar : (k - 2 * t) % 2 = (k + 2) % 2 := by omega
    rw [levelLoss, RankLayers.rankLoss_eq_decide_lowerAction _ hpar]
    exact decide_eq_decide.mpr Iff.rfl

/-- **`JonesSqrtBound` from the transfer**: the level-`0` steps and the transfer samplers at every
strand count. -/
theorem jonesSqrtBound_of_transfer
    (h0 : ∀ k : ℕ, 2 + k % 2 ≤ k → Nonempty (Ladder k 0) →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, HasDual (levelLoss k 0 n) (A * Real.sqrt n))
    (hs : ∀ k t : ℕ, 1 ≤ t → ∀ ht : 2 * (t + 1) + k % 2 ≤ k, Nonempty (Ladder k t) →
      haveI := levelFact (k := k) (t := t) (by omega)
      haveI : Fact (k - 2 * t < k + 2) := ⟨by omega⟩
      Nonempty (TransferSampler (Diagram.hookLetter (k + 2))
        (rankProjection (n := k + 2) (k - 2 * t)))) :
    BlockTriangular.JonesSqrtBound :=
  jonesSqrtBound_of_jonesRankLoss fun k => rankLossInput_of_transfer (h0 k) (hs k)

end MonoidProduct.Jones.RankLadder
