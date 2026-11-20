/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.FinderAssembly
import MonoidProduct.Jones.CompositeThinning

/-!
# The capped eligible finder on a sub-host

`square-root-products-and-optimization.tex`, Lemma `jf:eligible-finder` as used in the proof of
`js:one-guess` ("Fresh isolation and paid physical access"): the first eligible level-`t` event
of a sub-host `[lo, hi]` of a thinned dense host, with eligible starts `E`, from the level duals
of `𝓘_t` and the product families of `R_0, …, R_t`.

* `subFinder D L ε hB σ W lo hi E`: the first-event procedure of `EligibleFinding.procs` at
  level `t` on `[lo, hi]`, at the accuracy offset of error `ε`.
* `subFinder_correct`: it returns the first eligible event (`extremePair false`) with probability
  at least `1 - ε` when `U_t ≤ W`.
* `subFinder_cost`: its expected cost is at most `A_ε B^{θ/2} (ℓ W)^{1/4} (1 + log(B + 2))^c`
  (`ℓ = hi + 1 - lo`) on every input, when `W ≥ 1` and the thinned base has at most `W` addresses
  in the closed interval `[lo, hi]` (`pieceBase hB σ lo (hi + 1)`, at most one more than the
  sub-host's base `pieceBase hB σ lo hi` in `[lo, hi)`; `EligibleFinding.procs_cost_piece`).  The
  sampler checks this count publicly before running the finder.
* `extremePair_of_sources_eq`: a host with a single eligible source `e` has `e` as its first
  eligible event.
-/

set_option linter.unusedSectionVars false

namespace MonoidProduct.Jones.SourceSampling

open Finset QuantumQueryComplexity MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.Infix.CappedQueryStopped
open Continuation SourceDetector DenseHost EligibleFinding RecordRecovery
open scoped BigOperators

variable {k t : ℕ}

/-- **The capped eligible finder on a sub-host** at error `ε`. -/
noncomputable def subFinder (D : NodeDuals k t) (L : Ladder k t) (ε : ℝ) {N B : ℕ}
    (hB : 0 < B) (σ : Mask (denseBase N) B) (W : ℝ) (lo hi : ℕ) (E : Finset ℕ) :
    Preparation (Fin N) (Option (Fin (k + 1))) (Option (Fin N × Fin N)) :=
  (procs D hB σ W L t le_rfl).find false (topFuel N) lo hi E
    (offset (procs_correct D L t le_rfl).choose ε)

/-- A sub-host of a word of `N` letters fits in the fuel of a fresh bisection. -/
private theorem subFinder_fuel {N lo hi : ℕ} (hhi : hi < N) : hi + 1 - lo ≤ 2 ^ topFuel N := by
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  unfold topFuel
  omega

/-- The finder returns the first eligible event with probability at least `1 - ε` when the
outgoing volume `U_t` is at most the allowance. -/
theorem subFinder_correct (D : NodeDuals k t) (L : Ladder k t) {ε : ℝ} (hε : 0 < ε) {N B : ℕ}
    (hB : 0 < B) (σ : Mask (denseBase N) B) (W : ℝ) {lo hi : ℕ} {E : Finset ℕ}
    (w : Fin N → Option (Fin (k + 1))) (hlh : lo ≤ hi) (hhi : hi < N)
    (hE : E ⊆ pieceBase hB σ lo hi) (hU : sourceVolume t (subHost hB σ lo hi E) w ≤ W) :
    1 - ε ≤
      (subFinder D L ε hB σ W lo hi E).prob w (extremePair false w t (subHost hB σ lo hi E)) := by
  obtain ⟨hK, hc⟩ := (procs_correct D L t le_rfl).choose_spec
  have h := (hc N B hB σ W w).2 false (topFuel N) lo hi E
    (offset (procs_correct D L t le_rfl).choose ε) hlh hhi (subFinder_fuel hhi)
    (hE.trans (pieceBase_subset hB σ lo hi)) hU
  have ho := offset_spec hK hε
  unfold subFinder
  linarith

/-- The constant of the sub-host finder at error `ε`. -/
noncomputable def subFinderConst (D : NodeDuals k t) (L : Ladder k t) (ε : ℝ) : ℝ :=
  (procs_cost_piece D L t le_rfl).choose *
    ((offset (procs_correct D L t le_rfl).choose ε : ℝ) + 1) ^
      (procs_cost_piece D L t le_rfl).choose_spec.2.choose

/-- The constant is nonnegative. -/
theorem subFinderConst_nonneg (D : NodeDuals k t) (L : Ladder k t) (ε : ℝ) :
    0 ≤ subFinderConst D L ε := by
  have hK := (procs_cost_piece D L t le_rfl).choose_spec.1
  unfold subFinderConst
  positivity

/-- **The finder cap on a sub-host**, on every input, when the thinned base has at most `W`
addresses in the closed interval `[lo, hi]` (one more address than the sub-host's base in
`[lo, hi)` at most). -/
theorem subFinder_cost (D : NodeDuals k t) (L : Ladder k t) (ε : ℝ) {N B : ℕ} (hB : 0 < B)
    (σ : Mask (denseBase N) B) {W : ℝ} {lo hi : ℕ} {E : Finset ℕ}
    (w : Fin N → Option (Fin (k + 1))) (hW : 1 ≤ W) (hlh : lo ≤ hi) (hhi : hi < N)
    (hE : E ⊆ pieceBase hB σ lo hi) (hκ : ((pieceBase hB σ lo (hi + 1)).card : ℝ) ≤ W) :
    (subFinder D L ε hB σ W lo hi E).cost w ≤
      subFinderConst D L ε * finderCap D B (hi + 1 - lo) W := by
  have hp := (procs_cost_piece D L t le_rfl).choose_spec.2.choose_spec
  exact (hp N B hB σ W w hW).2 false (topFuel N) lo hi E
    (offset (procs_correct D L t le_rfl).choose ε) hlh hhi (subFinder_fuel hhi)
    (hE.trans (pieceBase_subset hB σ lo hi)) hκ

/-- A host with a single eligible source has it as its first (and last) eligible event. -/
theorem extremePair_of_sources_eq {N : ℕ} (last : Bool) (w : Fin N → Option (Fin (k + 1)))
    (q : ℕ) (x : Node) {e : Hull} (h : x.sources w q = {e}) (hs : e.start < N)
    (hf : e.finish < N) : extremePair last w q x = some (⟨e.start, hs⟩, ⟨e.finish, hf⟩) := by
  have hmem : ∀ p : Fin N × Fin N, p ∈ sourcePairs w q x ↔
      (⟨p.1.val, p.2.val⟩ : Hull) = e := by
    intro p
    simp [sourcePairs, h]
  unfold extremePair
  refine (pick_eq_some last _ (sourcePairs_inj w q x) _).mpr ⟨(hmem _).mpr rfl, fun p' hp' => ?_⟩
  have he := (hmem p').mp hp'
  have h1 : p'.1 = ⟨e.start, hs⟩ := Fin.ext (congrArg Hull.start he)
  rw [h1]
  split_ifs <;> exact le_rfl

end MonoidProduct.Jones.SourceSampling
