/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.RankLayers
import MonoidProduct.Jones.DualFamilies
import MonoidProduct.Jones.InitialQuotient
import MonoidProduct.Jones.RecordRecovery
import MonoidProduct.Jones.Auinger.Generation

/-!
# The rank ladder of `jt:jones`

`square-root-products-and-optimization.tex`, proof of `jt:jones` (Section
`jt:completion-section`), on the hook–identity alphabet of `J_{k+2}`.  The rank thresholds are
`p_t = k - 2t` and the quotients `R_t = J_{k+2} / I_{p_t}`; `Ladder k q` holds verified product
families of `R_0, …, R_q`, and `R_0` is constructed (`initialFamily`).

The manuscript climbs the ladder by a paired induction.  At level `t` the transfer
(`jt:sampler-transfer`, `jt:transfer`, the partial-constant action `jt:action`; at level `0` the
initial quotient `ja:initial-quotient`) computes the rank-loss predicate `rank (x₁ ⋯ x_N) < p_t`
with root cost, using only the quotients through `R_t`; then `jt:recover-layer` gives `R_{t+1}`.
At the minimum rank `p_t = (k + 2) mod 2`, `jt:rectangular-lift` gives the whole product.

This file proves everything except the transfer, which appears as one named statement:

* `RankLossInput k`: at every level `t` with `p_{t+1}` admissible, given product families of
  `R_0, …, R_t` (`Ladder k t`), the rank-loss predicate at `p_t` has total duals of cost
  `A √N`.  `JonesRankLoss` asks this for every `k`.  It is proved in `Jones/LevelOne.lean`
  (`LevelOne.rankLossInput`).
* `nonempty_ladder`: the ladder through every admissible level (`jt:recover-layer` at each step,
  with the predicate family from `PredFamily.ofHasDual`); `nonempty_productFamily`: the product
  family of `J_{k+2}` itself (`jt:rectangular-lift` at the top).
* `exists_jonesHookRootFamily`: a square-root family on the hook–identity alphabet of `J_{k+2}`.
* **`jonesSqrtBound_of_jonesRankLoss`**: `JonesRankLoss → JonesSqrtBound`, and with Auinger's
  theorem the block theorem for every configuration (`productSqrtBound_of_jonesRankLoss`).
* For `k ≤ 1` there is no step, so `RankLossInput k` holds vacuously: the minimum-rank quotient is
  already `R_0`.  Hence `J_3` has a square-root family unconditionally
  (`hasRootFamily_jones_three`; for `J_2` this was known from commutativity).
-/

namespace MonoidProduct.Jones.RankLadder

open QuantumQueryComplexity Diagram QuotientSearch RankFinder RankLayers RecordRecovery
open BlockTriangular

/-- The rank-loss predicate of level `t` of `J_{k+2}` on the hook–identity alphabet: the product
has rank below `p_t = k - 2t`. -/
noncomputable def levelLoss (k t : ℕ) : (n : ℕ) → (Fin n → Option (Fin (k + 1))) → Bool :=
  rankLoss (Diagram.hookLetter (k + 2)) (k - 2 * t)

/-- **The rank-loss input of the ladder of `J_{k+2}`**: at every level `t` whose successor
threshold `p_{t+1} = k - 2(t+1)` is a possible rank, product families of `R_0, …, R_t` give total
duals of cost `A √N` for the rank-loss predicate at `p_t`.  In the manuscript this is
`ja:initial-quotient` at level `0`, and `jt:sampler-transfer`, `jt:transfer` and `jt:action` at
the levels `t ≥ 1`.  A statement, not a theorem.  (`jt:action` itself is proved: the predicate
is the emptiness of the action of the product, `RankLayers.rankLoss_eq_decide_lowerAction` in
`Jones/LowerAction.lean`; and `jt:transfer` is proved for a supplied sampler, so that
`rankLossInput_of_transfer` in `Jones/RankTransfer.lean` derives this input from the level-`0`
step and the samplers of `jt:sampler-transfer`.) -/
def RankLossInput (k : ℕ) : Prop :=
  ∀ t : ℕ, 2 * (t + 1) + k % 2 ≤ k → Nonempty (Ladder k t) →
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, HasDual (levelLoss k t n) (A * Real.sqrt n)

/-- **The rank-loss input for every strand count.**  A statement, not a theorem. -/
def JonesRankLoss : Prop := ∀ k : ℕ, RankLossInput k

/-- Extend a ladder by a product family of the next quotient. -/
noncomputable def extendLadder {k q : ℕ} (L : Ladder k q) (hq : 2 * (q + 1) + k % 2 ≤ k)
    (F : haveI := levelFact (k := k) (t := q + 1) hq
      RankProductFamily (w := k + 2) (p := k - 2 * (q + 1)) (Diagram.hookLetter (k + 2))) :
    Ladder k (q + 1) where
  levelOK := hq
  coefficient :=
    have := levelFact (k := k) (t := q + 1) hq
    max L.coefficient F.coefficient
  family t ht :=
    if h : t ≤ q then L.family t h
    else by
      obtain rfl : t = q + 1 := by omega
      exact F
  coefficient_le t ht := by
    have := levelFact (k := k) (t := q + 1) hq
    split
    next h => exact (L.coefficient_le t h).trans (le_max_left _ _)
    next h =>
      obtain rfl : t = q + 1 := by omega
      exact le_max_right _ _

/-- **The ladder through every admissible level.** -/
theorem nonempty_ladder {k : ℕ} (h : RankLossInput k) {q : ℕ} (hq : 2 * q + k % 2 ≤ k) :
    Nonempty (Ladder k q) := by
  induction q with
  | zero =>
    exact ⟨Ladder.ofUpper (q := 0) (by omega) 4718593
      (fun t h1 ht => absurd ht (by omega)) (fun t h1 ht => absurd ht (by omega)) le_rfl⟩
  | succ q ih =>
    obtain ⟨L⟩ := ih (by omega)
    obtain ⟨A, hA, hdual⟩ := h q hq ⟨L⟩
    have := levelFact (k := k) (t := q) (by omega)
    have := levelFact (k := k) (t := q + 1) hq
    exact ⟨extendLadder L hq (recoverLayer (Diagram.hookLetter (k + 2)) (p := k - 2 * q)
      (p' := k - 2 * (q + 1)) (by omega) (by omega) (L.family q le_rfl)
      (PredFamily.ofHasDual hA hdual))⟩

/-- **The product family of `J_{k+2}`** on the hook–identity alphabet. -/
theorem nonempty_productFamily {k : ℕ} (h : RankLossInput k) :
    Nonempty (OutputFamily (Diagram (k + 2)) fun _ (x : Fin _ → Option (Fin (k + 1))) =>
      MonoidProduct.wordProd (Diagram.hookLetter (k + 2)) x) := by
  obtain ⟨L⟩ := nonempty_ladder h (q := k / 2) (by omega)
  have := levelFact (k := k) (t := k / 2) (by omega)
  exact ⟨minRankLift (Diagram.hookLetter (k + 2)) (p := k - 2 * (k / 2)) (by omega)
    (L.family (k / 2) le_rfl)⟩

/-- A square-root family on the hook–identity alphabet of `J_{k+2}`. -/
theorem exists_jonesHookRootFamily {k : ℕ} (h : RankLossInput k) :
    ∃ A : ℝ, JonesHookRootFamily (k + 2) A := by
  obtain ⟨F⟩ := nonempty_productFamily h
  exact ⟨_, rootFamilyOn_of_outputFamily (Diagram.hookLetter (k + 2)) F⟩

/-- For `k ≤ 1` the ladder has no step, so its rank-loss input holds vacuously. -/
theorem rankLossInput_of_le_one {k : ℕ} (hk : k ≤ 1) : RankLossInput k := by
  intro t ht
  omega

/-- **`J_3` has a square-root family**, with no hypothesis. -/
theorem hasRootFamily_jones_three : HasRootFamily (Diagram 3) :=
  (hasRootFamily_jones_iff 3).2
    (exists_jonesHookRootFamily (k := 1) (rankLossInput_of_le_one le_rfl))

/-- **The hook–identity Jones bound from the rank-loss input.** -/
theorem jonesSqrtBound_of_jonesRankLoss (h : JonesRankLoss) : JonesSqrtBound
  | 0 => (hasRootFamily_jones_iff 0).1 (hasRootFamily_jones_of_le_two (by norm_num))
  | 1 => (hasRootFamily_jones_iff 1).1 (hasRootFamily_jones_of_le_two (by norm_num))
  | k + 2 => exists_jonesHookRootFamily (h k)

/-- **The block theorem for every configuration from the rank-loss input** (with Auinger's
theorem, `auingerGeneration`). -/
theorem productSqrtBound_of_jonesRankLoss (h : JonesRankLoss) (cfg : BlockConfig) :
    ProductSqrtBound cfg :=
  productSqrtBound_of_jonesSqrtBound (jonesSqrtBound_of_jonesRankLoss h) cfg

end MonoidProduct.Jones.RankLadder
