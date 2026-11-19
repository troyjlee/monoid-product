/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.FinderCorrect
import MonoidProduct.Jones.FinderCost
import MonoidProduct.Jones.SamplerTransfer

/-!
# The capped eligible finder (`jf:eligible-finder`) and the transfer from the level duals

`square-root-products-and-optimization.tex`, Lemma `jf:eligible-finder` on the thinned dense hosts,
and its use in `jt:sampler-transfer`.

* **`eligibleFinder_of_nodeDuals`**: the level duals of `𝓘_t` on the sub-hosts of the thinned
  dense hosts (`NodeDuals k t`) and the product families of `R_0, …, R_t` give the capped
  eligible finder `DenseHost.EligibleFinder k t θ`: at error `ε` the finder of level `t` runs at
  accuracy offset `e` with `K 2^{-e} ≤ ε` (`procs_correct`), and its expected cost is at most
  `K' (e + 1)^p B^{θ/2} (L W)^{1/4} (1 + log(B + 2))^c` (`procs_cost`, using `N ≤ 2 L`).
* `levelDualOf`: the level-`t` dual of `DenseHost.LevelDual` is the node dual of the whole host
  `[0, N - 1]` with all of the thinned base eligible.
* **`exists_transferSampler_of_nodeDuals`**: `jt:sampler-transfer` from the level duals and the
  quotient families alone.
* **`rankLossInput_of_nodeDuals`**, **`jonesSqrtBound_of_nodeDuals`**: the rank-loss input of
  the ladder, hence `JonesSqrtBound`, from the level-`0` step and, at every level `t ≥ 1` with the
  ladder through `R_t`, the level duals of `𝓘_t`.
-/

set_option linter.unusedSectionVars false

namespace MonoidProduct.Jones.EligibleFinding

open Finset QuantumQueryComplexity MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.Infix.CappedQueryStopped
open Continuation SourceDetector ThresholdDetector SamplerBudget DenseHost RecordRecovery
open Transfer RankLadder
open scoped BigOperators

variable {k t : ℕ}

/-- The whole thinned base is the base of the sub-host `[0, N - 1]`. -/
theorem pieceBase_top {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) :
    pieceBase hB σ 0 (N - 1) = (denseThin N hB σ).base := by
  unfold pieceBase
  refine filter_true_of_mem fun z hz => ⟨Nat.zero_le _, ?_⟩
  have h := selectedCarrier_subset (denseBase N) hB σ hz
  simpa [denseBase] using h

/-- Transporting a dual along an equality of hosts keeps its loads. -/
theorem load_transport {N : ℕ} (q : ℕ) {X Y : Node} (h : X = Y)
    (F : SourceDual (sourceCount (k := k) (N := N) q X)) (w : Fin N → Option (Fin (k + 1))) :
    (h ▸ F : SourceDual (sourceCount (k := k) (N := N) q Y)).load w = F.load w := by
  subst h
  rfl

/-- **The level-`t` dual of the whole thinned dense host**, from the node duals. -/
noncomputable def levelDualOf (D : NodeDuals k t) (ht1 : 1 ≤ t) : LevelDual k t where
  θ := D.θ
  δ := D.δ
  C := D.C
  c := D.c
  θ_nonneg := D.θ_nonneg
  θ_lt := D.θ_lt
  δ_pos := D.δ_pos
  C_pos := D.C_pos
  dual N B hB σ := subHost_top hB σ ▸
    D.dual t ht1 le_rfl N B hB σ 0 (N - 1) (denseThin N hB σ).base (Nat.zero_le _) le_rfl
      (pieceBase_top hB σ).symm.subset
  neg N B hB σ w h := by
    rw [load_transport]
    have h' : sourceCount t (subHost hB σ 0 (N - 1) (denseThin N hB σ).base) w = 0 := by
      rw [subHost_top]
      exact h
    refine (D.neg t ht1 le_rfl N B hB σ 0 (N - 1) _ (Nat.zero_le _) le_rfl _ w h').trans
      (le_of_eq ?_)
    rw [pieceBase_top, subHost_top]
  pos N B hB σ w h := by
    rw [load_transport]
    have h' : 0 < sourceCount t (subHost hB σ 0 (N - 1) (denseThin N hB σ).base) w := by
      rw [subHost_top]
      exact h
    refine (D.pos t ht1 le_rfl N B hB σ 0 (N - 1) _ (Nat.zero_le _) le_rfl _ w h').trans
      (le_of_eq ?_)
    rw [pieceBase_top, subHost_top]

/-- An accuracy offset `e` with `K 2^{-e} ≤ ε`. -/
noncomputable def offset (K ε : ℝ) : ℕ :=
  if h : 0 < ε then
    (exists_pow_lt_of_lt_one (show 0 < ε / (|K| + 1) by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).choose
  else 0

/-- The offset reaches the error. -/
theorem offset_spec {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) : K * (1 / 2 : ℝ) ^ offset K ε ≤ ε := by
  unfold offset
  rw [dite_eq_left hε]
  have h := (exists_pow_lt_of_lt_one (show 0 < ε / (|K| + 1) by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)).choose_spec
  have hK1 : 0 < |K| + 1 := by positivity
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ (exists_pow_lt_of_lt_one (show 0 < ε / (|K| + 1) by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)).choose := by positivity
  calc K * (1 / 2 : ℝ) ^ _ ≤ (|K| + 1) * (1 / 2 : ℝ) ^ _ :=
        mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg hK]; linarith) hpow
    _ ≤ (|K| + 1) * (ε / (|K| + 1)) := mul_le_mul_of_nonneg_left h.le hK1.le
    _ = ε := by field_simp

/-- A word with a nonempty thinned base has at least two letters. -/
theorem two_le_of_card {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (h : 1 ≤ (denseThin N hB σ).base.card) : 2 ≤ N := by
  obtain ⟨z, hz⟩ := Finset.card_pos.mp h
  have h' := selectedCarrier_subset (denseBase N) hB σ hz
  simp only [denseBase, mem_range] at h'
  omega

/-- **`jf:eligible-finder` on the thinned dense hosts**, from the level duals of `𝓘_t` and the
product families of `R_0, …, R_t`. -/
noncomputable def eligibleFinder_of_nodeDuals (D : NodeDuals k t) (L : Ladder k t) :
    EligibleFinder k t D.θ where
  d := D.c
  A ε := 2 * (procs_cost D L t le_rfl).choose *
    ((offset (procs_correct D L t le_rfl).choose ε : ℝ) + 1) ^
      (procs_cost D L t le_rfl).choose_spec.2.choose
  finder ε N B hB σ W := (procs D hB σ W L t le_rfl).find false (topFuel N) 0 (N - 1)
    (denseThin N hB σ).base (offset (procs_correct D L t le_rfl).choose ε)
  cost ε N B hB σ W w hε hκ hW := by
    have hspec := (procs_cost D L t le_rfl).choose_spec
    have hp := hspec.2.choose_spec
    have hN := two_le_of_card hB σ hκ
    have hW1 : (1 : ℝ) ≤ W := le_trans (by exact_mod_cast hκ) hW
    have hfuel : N - 1 + 1 - 0 ≤ 2 ^ topFuel N := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
      unfold topFuel
      omega
    have h := (hp N B hB σ W w hW1 hW).2 false (topFuel N) 0 (N - 1) (denseThin N hB σ).base
      (offset (procs_correct D L t le_rfl).choose ε) (Nat.zero_le _) (by omega) hfuel
      subset_rfl
    refine h.trans ?_
    have hN' : (N - 1 + 1 - 0 : ℕ) = N := by omega
    rw [hN']
    unfold finderCap
    set K := (procs_cost D L t le_rfl).choose
    have hK : 0 ≤ K := hspec.1
    set e := offset (procs_correct D L t le_rfl).choose ε
    set p := (procs_cost D L t le_rfl).choose_spec.2.choose
    have hB0 : (0 : ℝ) ≤ (B : ℝ) ^ (D.θ / 2) := by positivity
    have hl : 0 ≤ ellog (B : ℝ) ^ D.c :=
      pow_nonneg (le_trans zero_le_one (one_le_ellog (Nat.cast_nonneg _))) _
    have hNle : (N : ℝ) * W ≤ 2 * (((N - 1 : ℕ) : ℝ) * W) := by
      have : (N : ℝ) ≤ 2 * ((N - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        have : (2 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      nlinarith
    have hroot : ((N : ℝ) * W) ^ (1 / 4 : ℝ) ≤ 2 * (((N - 1 : ℕ) : ℝ) * W) ^ (1 / 4 : ℝ) := by
      have h0 : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) * W := by positivity
      calc ((N : ℝ) * W) ^ (1 / 4 : ℝ) ≤ (2 * (((N - 1 : ℕ) : ℝ) * W)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hNle (by norm_num)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (((N - 1 : ℕ) : ℝ) * W) ^ (1 / 4 : ℝ) :=
            Real.mul_rpow (by norm_num) h0
        _ ≤ 2 * (((N - 1 : ℕ) : ℝ) * W) ^ (1 / 4 : ℝ) := by
            gcongr
            calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    have hpow : 0 ≤ ((e : ℝ) + 1) ^ p := by positivity
    calc K * ((e : ℝ) + 1) ^ p * ((B : ℝ) ^ (D.θ / 2) * ((N : ℝ) * W) ^ (1 / 4 : ℝ) *
          ellog (B : ℝ) ^ D.c)
        ≤ K * ((e : ℝ) + 1) ^ p * ((B : ℝ) ^ (D.θ / 2) *
          (2 * (((N - 1 : ℕ) : ℝ) * W) ^ (1 / 4 : ℝ)) * ellog (B : ℝ) ^ D.c) := by
          gcongr
      _ = 2 * K * ((e : ℝ) + 1) ^ p * (B : ℝ) ^ (D.θ / 2) *
          (((N - 1 : ℕ) : ℝ) * W) ^ (1 / 4 : ℝ) * ellog (B : ℝ) ^ D.c := by ring
  correct ε N B hB σ W w hε hκ hW hU := by
    obtain ⟨hK, hc⟩ := (procs_correct D L t le_rfl).choose_spec
    have hN := two_le_of_card hB σ hκ
    have hfuel : N - 1 + 1 - 0 ≤ 2 ^ topFuel N := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
      unfold topFuel
      omega
    have h := (hc N B hB σ W w).2 false (topFuel N) 0 (N - 1) (denseThin N hB σ).base
      (offset (procs_correct D L t le_rfl).choose ε) (Nat.zero_le _) (by omega) hfuel
      subset_rfl (by rw [subHost_top]; exact hU)
    rw [subHost_top, ← firstPair_eq_extremePair w t _ (show N - 1 < N by omega)] at h
    have ho := offset_spec hK hε
    linarith

/-- **`jt:sampler-transfer` from the level duals**: the level duals of `𝓘_t` on the sub-hosts of
the thinned dense hosts and the quotient algorithms through `R_t` give a transfer sampler for the
minimal `I_{p_t}` intervals with profile `C (1 + log(m + 2))^d / (m + 1)^{ζ_t}`. -/
theorem exists_transferSampler_of_nodeDuals {k t : ℕ} (ht1 : 1 ≤ t)
    (ht : 2 * (t + 1) + k % 2 ≤ k) (L : Ladder k t) (D : NodeDuals k t) :
    haveI := levelFact (k := k) (t := t) (by omega)
    haveI : Fact (k - 2 * t < k + 2) := ⟨by omega⟩
    ∃ (Sm : TransferSampler (Diagram.hookLetter (k + 2))
        (Diagram.rankProjection (n := k + 2) (k - 2 * t))) (C : ℝ) (d : ℕ),
      ∀ m : ℕ, Sm.h m = C * ellog m ^ d / ((m : ℝ) + 1) ^ min (1 / 4 - D.θ / 2) (D.δ / 2) :=
  SamplerTransfer.exists_transferSampler ht1 ht L (levelDualOf D ht1)
    (eligibleFinder_of_nodeDuals D L)

/-- **The rank-loss input from the level duals**: the level-`0` step and, at every level `t ≥ 1`
with the ladder through `R_t`, the level duals of `𝓘_t`. -/
theorem rankLossInput_of_nodeDuals {k : ℕ}
    (h0 : 2 + k % 2 ≤ k → Nonempty (Ladder k 0) →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, HasDual (levelLoss k 0 n) (A * Real.sqrt n))
    (hD : ∀ t : ℕ, 1 ≤ t → 2 * (t + 1) + k % 2 ≤ k → Nonempty (Ladder k t) →
      Nonempty (NodeDuals k t)) :
    RankLossInput k := by
  refine SamplerTransfer.rankLossInput_of_samplerInputs h0 fun t ht1 ht hlad => ?_
  obtain ⟨D⟩ := hD t ht1 ht hlad
  obtain ⟨L⟩ := hlad
  exact ⟨levelDualOf D ht1, ⟨eligibleFinder_of_nodeDuals D L⟩⟩

/-- **`JonesSqrtBound` from the level duals** at every strand count. -/
theorem jonesSqrtBound_of_nodeDuals
    (h0 : ∀ k : ℕ, 2 + k % 2 ≤ k → Nonempty (Ladder k 0) →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, HasDual (levelLoss k 0 n) (A * Real.sqrt n))
    (hD : ∀ k t : ℕ, 1 ≤ t → 2 * (t + 1) + k % 2 ≤ k → Nonempty (Ladder k t) →
      Nonempty (NodeDuals k t)) :
    BlockTriangular.JonesSqrtBound :=
  jonesSqrtBound_of_jonesRankLoss fun k => rankLossInput_of_nodeDuals (h0 k) (hD k)

end MonoidProduct.Jones.EligibleFinding
