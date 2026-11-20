/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.OneGuessLoad
import MonoidProduct.Jones.OneGuessIsolation

/-!
# The source sampler with two simultaneous bounds (`js:sampler`)

`square-root-products-and-optimization.tex`, Lemma `js:sampler`: from the level duals of `𝓘_t`
(`NodeDuals k t`, `t ≥ 1`) and the product families of `R_0, …, R_{t+1}`
(`Ladder k (t + 1)`), the conclusion `Lifting.SourceSampler k t θ_t δ_t` on the hosts of the level
duals, with centrality fraction `1/8` and cutoff `m₁ = 4`.

The sampler (`OneGuess.sampler`) mixes the one-allowance samplers at `W_j = 2^j κ`, `j < J`, with
probabilities `(1 - B^{-α}/2) c 2^{-j/4}`, and the one-allowance sampler on the dense base of
`[lo, hi]` with probability `B^{-α}/2`.  On every input, with `U = U_{t+1}`:

* the raw load of the non-EMPTY labels is at most `X B^β √κ (1 + log(B + 2))^c h(s)`
  (`OneGuessLoad.oneGuess_load`, `SamplerBudget.guess_cost_le` with `J = O(log B)`,
  `SamplerBudget.dense_branch_le` with `L < 3 B κ`);
* EMPTY is charged the load of the level-`t` dual of the host: when `s ≥ 1` its probability is at
  most `1 / (B (s + 1))` in a sparse branch and `1 / (s + 1)` in the dense one, and the load is at
  most `C (1 + log(B + 2))^c √(B κ) / s^δ`, so this charge also fits `B^β √κ h(s)`; when `s = 0`,
  EMPTY is useful and its load is at most `C B^θ (1 + log(B + 2))^c √(κ + U_t)`;
* the useful mass is at least `c (κ / (κ + U))^{1/4}` (the first adequate allowance,
  `SamplerBudget.first_adequate_guess`, with `OneGuessWindow.oneGuess_empty_mass` at `s = 0` and
  `OneGuessIsolation.oneGuess_source_mass` with the central sources, or all sources when
  `s < 4`), and at least `c B^{-α}` when `s ≥ 1` (the dense branch, whose allowance is always
  adequate).

`SamplerBudget.ratio_negative` and `SamplerBudget.ratio_positive` give the two bounds
(`js:first-bound`, `js:second-bound`).

Consequences:

* **`sourceSampler_of_nodeDuals`**: `js:sampler`.
* **`nodeDuals_of_levelOne`**: the level duals at every level `t ≥ 1` whose successor rank is
  admissible and whose ladder through `R_t` is given, from `NodeDuals k 1` (`ja:level-one`), by
  the paired induction of `jt:jones` (`Lifting.nonempty_nodeDuals_succ` with the sampler built
  from the ladder through `R_{t+1}`).
* **`rankLossInput_of_levelOne`**, **`jonesSqrtBound_of_levelOne`**: with the level-`0` step
  (`ja:initial-quotient`), the rank-loss input and `JonesSqrtBound`.
* From an unconditional level-one dual: **`levelZero_of_levelDual`**, the level-`0` step itself
  (on the dense host at scale one, level-`0` rank loss is the existence of a level-one source,
  `levelLoss_zero_eq`, and the level-one dual there has load `O(√n)`); hence
  **`rankLossInput_of_levelDual`**, **`nodeDuals_of_levelDual`** (the level duals at every needed
  level with no ladder premise: the ladders come from the rank-loss input) and
  **`jonesSqrtBound_of_levelDual`**.
-/

set_option linter.unusedSectionVars false

namespace MonoidProduct.Jones.SourceSampling

open Finset QuantumQueryComplexity MonoidProduct.M2 MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.Infix.CappedQueryStopped
open Continuation SourceDetector ThresholdDetector SamplerBudget ScaleEstimation SourceIsolation
open DenseHost EligibleFinding RecordRecovery Lifting Transfer SamplerPurification RankLadder
open scoped BigOperators

variable {k t : ℕ}

section Build

variable (D : NodeDuals k t) (L : Ladder k (t + 1))

/-- The output law of the sampler: the dense branch and the allowance guesses. -/
private theorem ssb_sampler_prob (ht1 : 1 ≤ t) {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (w : Fin N → Option (Fin (k + 1))) (o : SLabel N) :
    (sampler D L ht1 hB σ lo hi E hlh hhi hE).prob w o =
      denseWeight D.θ B * (oneGuess D L ht1 Nat.one_pos (oneMask N) lo hi E hlh hhi
        (hE.trans (pieceBase_subset_one hB σ hhi)) (denseAllow t (hi - lo))).prob w o +
      ∑ j : Fin (guessCount t B), (1 - denseWeight D.θ B) * guessWeight (guessCount t B) j.val *
        (oneGuess D L ht1 hB σ lo hi E hlh hhi hE (2 ^ j.val * baseCard hB σ lo hi)).prob w o := by
  unfold sampler
  rw [Preparation.bind_prob, Fintype.sum_option]
  simp only [branchSeed, Preparation.classicalSeed_prob]
  rfl

/-- The event masses of the sampler. -/
private theorem ssb_sampler_eventMass (ht1 : 1 ≤ t) {N B : ℕ} (hB : 0 < B)
    (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (ev : SLabel N → (Fin N → Option (Fin (k + 1))) → Bool)
    (w : Fin N → Option (Fin (k + 1))) :
    eventMass (sampler D L ht1 hB σ lo hi E hlh hhi hE) ev w =
      denseWeight D.θ B * eventMass (oneGuess D L ht1 Nat.one_pos (oneMask N) lo hi E hlh hhi
        (hE.trans (pieceBase_subset_one hB σ hhi)) (denseAllow t (hi - lo))) ev w +
      ∑ j : Fin (guessCount t B), (1 - denseWeight D.θ B) * guessWeight (guessCount t B) j.val *
        eventMass (oneGuess D L ht1 hB σ lo hi E hlh hhi hE (2 ^ j.val * baseCard hB σ lo hi))
          ev w := by
  unfold sampler
  rw [DenseSampler.eventMass_bind, Fintype.sum_option]
  simp only [branchSeed, Preparation.classicalSeed_prob]
  rfl

/-- The raw charges of the sampler. -/
private theorem ssb_sampler_rawCharge (ht1 : 1 ≤ t) {N B : ℕ} (hB : 0 < B)
    (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (c : SLabel N → (Fin N → Option (Fin (k + 1))) → ℝ)
    (w : Fin N → Option (Fin (k + 1))) :
    rawCharge (sampler D L ht1 hB σ lo hi E hlh hhi hE) c w =
      denseWeight D.θ B * rawCharge (oneGuess D L ht1 Nat.one_pos (oneMask N) lo hi E hlh hhi
        (hE.trans (pieceBase_subset_one hB σ hhi)) (denseAllow t (hi - lo))) c w +
      ∑ j : Fin (guessCount t B), (1 - denseWeight D.θ B) * guessWeight (guessCount t B) j.val *
        rawCharge (oneGuess D L ht1 hB σ lo hi E hlh hhi hE (2 ^ j.val * baseCard hB σ lo hi))
          c w := by
  unfold sampler
  rw [DenseSampler.rawCharge_bind, Fintype.sum_option]
  simp only [branchSeed, Preparation.classicalSeed_prob]
  change 2 * 0 + _ = _
  rw [mul_zero, zero_add]
  rfl

/-- The validity load splits into the non-EMPTY loads and the EMPTY charge of the host dual. -/
private theorem ssb_rawCharge_svload (ht1 : 1 ≤ t) {N B : ℕ} (hB : 0 < B)
    (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (P : Preparation (Fin N) (Option (Fin (k + 1))) (SLabel N))
    (w : Fin N → Option (Fin (k + 1))) :
    rawCharge P (svload ht1 D L hB σ lo hi E hlh hhi hE) w =
      rawCharge P (fun o _ => svloadNE L hi o) w +
        P.prob w emptyLabel * (hostDual ht1 D hB σ lo hi E hlh hhi hE).load w := by
  have h : ∀ o : SLabel N, svload ht1 D L hB σ lo hi E hlh hhi hE o w = svloadNE L hi o +
      if o = emptyLabel then (hostDual ht1 D hB σ lo hi E hlh hhi hE).load w else 0 := by
    intro o
    unfold svload
    by_cases ho : o = emptyLabel
    · subst ho
      simp only [↓reduceIte, svloadNE, zero_add]
    · simp only [ho, ↓reduceIte, add_zero]
  unfold rawCharge
  simp_rw [h, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

open Classical in
/-- The designated sources: all of them when `s < 4`, the central ones otherwise. -/
private noncomputable def ssbDesignated {N : ℕ} (w : Fin N → Option (Fin (k + 1))) (t : ℕ)
    (x : Node) : Finset Hull :=
  (x.sources w t).filter fun e => (x.sources w t).card < 4 ∨ Central w t x (1 / 8) e

/-- The designated sources are sources. -/
private theorem ssb_designated_subset {N : ℕ} (w : Fin N → Option (Fin (k + 1))) (t : ℕ)
    (x : Node) : ssbDesignated w t x ⊆ x.sources w t := by
  classical
  exact Finset.filter_subset _ _

/-- The designated sources hold at least half of the sources. -/
private theorem ssb_designated_card {N : ℕ} (w : Fin N → Option (Fin (k + 1))) (t : ℕ)
    (x : Node) : sourceCount t x w ≤ 2 * (ssbDesignated w t x).card := by
  classical
  unfold sourceCount ssbDesignated
  set R := x.sources w t with hR
  by_cases h4 : R.card < 4
  · rw [Finset.filter_true_of_mem fun e _ => Or.inl h4]
    omega
  · push Not at h4
    refine (card_le_two_mul_central R (sources_start_inj w t x) h4).trans ?_
    refine Nat.mul_le_mul_left 2 (Finset.card_le_card fun e he => ?_)
    rw [Finset.mem_filter] at he ⊢
    refine ⟨he.1, Or.inr ⟨?_, ?_⟩⟩
    · have h1 : (R.card : ℝ) ≤ 8 * (startRank R e : ℝ) := by
        exact_mod_cast he.2.1
      change 1 / 8 * (R.card : ℝ) ≤ (startRank R e : ℝ)
      linarith
    · have h2 : 8 * (startRank R e : ℝ) ≤ 7 * (R.card : ℝ) := by
        exact_mod_cast he.2.2
      change (startRank R e : ℝ) ≤ (1 - 1 / 8) * (R.card : ℝ)
      linarith

/-- The useful labels of the sampler, as an event on its labels. -/
private noncomputable def ssbUsefulEv (ht1 : 1 ≤ t) {N B : ℕ} (hB : 0 < B)
    (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) : SLabel N → (Fin N → Option (Fin (k + 1))) → Bool :=
  (sourcePrep D L ht1 hB σ lo hi E hlh hhi hE).useful (1 / 8) 4

/-- A valid label displaying a designated source is useful. -/
private theorem ssb_useful_of_showsIn (ht1 : 1 ≤ t) {N B : ℕ} (hB : 0 < B)
    (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (o : SLabel N) (w : Fin N → Option (Fin (k + 1)))
    (h : showsIn t (subHost hB σ lo hi E)
      (ssbDesignated w t (subHost hB σ lo hi E)) o w = true) :
    ssbUsefulEv D L ht1 hB σ lo hi E hlh hhi hE o w = true := by
  classical
  have hd : ∀ e : Hull, e ∈ ssbDesignated w t (subHost hB σ lo hi E) →
      ((subHost hB σ lo hi E).sources w t).card < 4 ∨
        Central w t (subHost hB σ lo hi E) (1 / 8) e := fun e he =>
    (Finset.mem_filter.mp he).2
  rcases o with _ | (⟨⟩ | (⟨b, e, f⟩ | e))
  · simp only [showsIn, svalid, Bool.false_and, Bool.false_eq_true] at h
  · simp only [showsIn, slabelPivot, Option.any_none, Bool.and_false, Bool.false_eq_true] at h
  · simp only [showsIn, slabelPivot, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at h
    cases b
    · simp only [ssbUsefulEv, SourcePrep.useful, sourcePrep, slabelKind, h.1, Bool.true_and,
        decide_eq_true_eq]
      exact hd _ h.2
    · simp only [ssbUsefulEv, SourcePrep.useful, sourcePrep, h.1, slabelKind, Bool.and_self]
  · simp only [showsIn, slabelPivot, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [ssbUsefulEv, SourcePrep.useful, sourcePrep, slabelKind, h.1, Bool.true_and,
      decide_eq_true_eq]
    exact hd _ h.2

/-- EMPTY is useful when there is no eligible source. -/
private theorem ssb_useful_empty (ht1 : 1 ≤ t) {N B : ℕ} (hB : 0 < B)
    (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (w : Fin N → Option (Fin (k + 1)))
    (hs : sourceCount t (subHost hB σ lo hi E) w = 0) :
    ssbUsefulEv D L ht1 hB σ lo hi E hlh hhi hE emptyLabel w = true := by
  simp only [ssbUsefulEv, SourcePrep.useful, sourcePrep, svalid, hs, decide_true, slabelKind,
    Bool.and_self]

/-- Event inclusion at one input. -/
private theorem ssb_eventMass_mono_at {N : ℕ} {O : Type} [Fintype O] [DecidableEq O]
    (P : Preparation (Fin N) (Option (Fin (k + 1))) O)
    {good valid : O → (Fin N → Option (Fin (k + 1))) → Bool} (w : Fin N → Option (Fin (k + 1)))
    (hsub : ∀ o, good o w = true → valid o w = true) :
    eventMass P good w ≤ eventMass P valid w :=
  eventMass_mono P (good := fun o _ => good o w) (valid := fun o _ => valid o w)
    (fun o _ h => hsub o h) w

/-- **An adequate one-allowance branch** has useful mass at least a positive constant, on the
host's own base or on any other base of `[lo, hi]` containing `E`. -/
private theorem ssb_exists_branch_mass (ht1 : 1 ≤ t) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ)
      (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1) (hE : E ⊆ pieceBase hB σ lo hi)
      (B' : ℕ) (hB' : 0 < B') (σ' : Mask (denseBase N) B') (hE' : E ⊆ pieceBase hB' σ' lo hi)
      (W : ℕ) (w : Fin N → Option (Fin (k + 1))),
      sourceVolume (t + 1) (subHost hB σ lo hi E) w ≤ W →
      c ≤ eventMass (oneGuess D L ht1 hB' σ' lo hi E hlh hhi hE' W)
        (ssbUsefulEv D L ht1 hB σ lo hi E hlh hhi hE) w := by
  obtain ⟨c₁, hc₁, hsrc⟩ := oneGuess_source_mass ht1 D L
  refine ⟨min (1 / 2) c₁, lt_min (by norm_num) hc₁, ?_⟩
  intro N B hB σ lo hi E hlh hhi hE B' hB' σ' hE' W w hU
  rcases Nat.eq_zero_or_pos (sourceCount t (subHost hB σ lo hi E) w) with hs | hs
  · refine (min_le_left _ _).trans ((oneGuess_empty_mass ht1 D L hB' σ' lo hi E hlh hhi hE' W w
      hU hs).trans ?_)
    exact DenseSampler.prob_le_eventMass _ _ w _
      (ssb_useful_empty D L ht1 hB σ lo hi E hlh hhi hE w hs)
  · refine (min_le_right _ _).trans ((hsrc N B' hB' σ' lo hi E hlh hhi hE' W w
      (ssbDesignated w t (subHost hB σ lo hi E)) hU (ssb_designated_subset w t _) hs
      (ssb_designated_card w t _)).trans ?_)
    exact ssb_eventMass_mono_at _ w fun o h =>
      ssb_useful_of_showsIn D L ht1 hB σ lo hi E hlh hhi hE o w h

/-- The dense branch probability is nonnegative. -/
private theorem ssb_denseWeight_nonneg (θ : ℝ) (B : ℕ) : 0 ≤ denseWeight θ B := by
  unfold denseWeight
  positivity

/-- The dense branch probability is at most `1/2`. -/
private theorem ssb_denseWeight_le_half {θ : ℝ} (hθ : θ < 1 / 2) {B : ℕ} (hB : 0 < B) :
    denseWeight θ B ≤ 1 / 2 := by
  have h1 : (B : ℝ) ^ (-alpha θ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hB) (by linarith [alpha_pos hθ])
  unfold denseWeight
  linarith

/-- The outgoing volume of a sub-host is a natural number `u` with `2 u ≤ (t+1)(t+2)(hi - lo)`. -/
private theorem ssb_volume_nat {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ)
    (E : Finset ℕ) (w : Fin N → Option (Fin (k + 1))) :
    ∃ u : ℕ, sourceVolume (t + 1) (subHost hB σ lo hi E) w = u ∧
      2 * u ≤ (t + 1) * (t + 2) * (hi - lo) :=
  ⟨jonesVolume w (t + 1) lo hi E, rfl, jonesVolume_le w (t + 1) lo hi E⟩

/-- The last allowance guess `2^{J-1} κ` exceeds the outgoing volume. -/
private theorem ssb_volume_le_lastGuess {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    {lo hi : ℕ} (E : Finset ℕ) (hhi : hi ≤ N - 1) (hne : (pieceBase hB σ lo hi).Nonempty)
    (w : Fin N → Option (Fin (k + 1))) :
    sourceVolume (t + 1) (subHost hB σ lo hi E) w ≤
      2 ^ (guessCount t B - 1) * ((pieceBase hB σ lo hi).card : ℝ) := by
  obtain ⟨u, hu, hu2⟩ := ssb_volume_nat (t := t) hB σ lo hi E w
  set κ := (pieceBase hB σ lo hi).card with hκ
  have hκ1 : 1 ≤ κ := Finset.card_pos.mpr hne
  set m := (t + 1) * (t + 2) with hm
  have h1 : hi - lo < B * (κ + 2) := length_lt_pieceBase hB σ hhi
  have h2 : m * (hi - lo) ≤ m * (B * (κ + 2)) := Nat.mul_le_mul_left _ h1.le
  have h3 : B * (κ + 2) ≤ 3 * (B * κ) := by nlinarith
  have h4 : m * (B * (κ + 2)) ≤ 3 * (B * m * κ) := by
    calc m * (B * (κ + 2)) ≤ m * (3 * (B * κ)) := Nat.mul_le_mul_left _ h3
      _ = 3 * (B * m * κ) := by ring
  have h5 : u ≤ 2 * (B * m * κ) := by omega
  have hB2 : B ≤ 2 ^ (Nat.log 2 B + 1) := (Nat.lt_pow_succ_log_self (by norm_num) B).le
  have hm2 : m ≤ 2 ^ (Nat.log 2 m + 1) := (Nat.lt_pow_succ_log_self (by norm_num) m).le
  have h6 : 2 * (B * m * κ) ≤ 2 ^ (guessCount t B - 1) * κ := by
    have e : guessCount t B - 1 = (Nat.log 2 B + 1) + (Nat.log 2 m + 1) + 1 := by
      change Nat.log 2 B + Nat.log 2 m + 4 - 1 = _
      omega
    rw [e, pow_add, pow_add, pow_one]
    have := Nat.mul_le_mul hB2 hm2
    calc 2 * (B * m * κ) = (B * m) * κ * 2 := by ring
      _ ≤ (2 ^ (Nat.log 2 B + 1) * 2 ^ (Nat.log 2 m + 1)) * κ * 2 := by gcongr
      _ = _ := by ring
  rw [hu]
  exact_mod_cast h5.trans h6

/-- The dense allowance exceeds the outgoing volume. -/
private theorem ssb_volume_le_denseAllow {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (lo hi : ℕ) (E : Finset ℕ) (w : Fin N → Option (Fin (k + 1))) :
    sourceVolume (t + 1) (subHost hB σ lo hi E) w ≤ (denseAllow t (hi - lo) : ℕ) := by
  obtain ⟨u, hu, hu2⟩ := ssb_volume_nat (t := t) hB σ lo hi E w
  rw [hu]
  have : u ≤ denseAllow t (hi - lo) := by
    unfold denseAllow
    nlinarith
  exact_mod_cast this

/-- **The useful mass is at least `c (κ / (κ + U))^{1/4}`** (the first adequate allowance). -/
private theorem ssb_exists_mass_first (ht1 : 1 ≤ t) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ)
      (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1) (hE : E ⊆ pieceBase hB σ lo hi),
      (pieceBase hB σ lo hi).Nonempty → ∀ w : Fin N → Option (Fin (k + 1)),
      c * (((pieceBase hB σ lo hi).card : ℝ) / ((pieceBase hB σ lo hi).card +
          sourceVolume (t + 1) (subHost hB σ lo hi E) w)) ^ (1 / 4 : ℝ) ≤
        eventMass (sampler D L ht1 hB σ lo hi E hlh hhi hE)
          (ssbUsefulEv D L ht1 hB σ lo hi E hlh hhi hE) w := by
  obtain ⟨cm, hcm, hbm⟩ := ssb_exists_branch_mass D L ht1
  set c₀ : ℝ := (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) with hc₀
  have hr : (2 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hc₀pos : 0 < c₀ := mul_pos (by linarith) (by positivity)
  refine ⟨1 / 2 * c₀ * cm, by positivity, ?_⟩
  intro N B hB σ lo hi E hlh hhi hE hne w
  have hκ : (0 : ℝ) < (pieceBase hB σ lo hi).card := by exact_mod_cast Finset.card_pos.mpr hne
  have hU0 : 0 ≤ sourceVolume (t + 1) (subHost hB σ lo hi E) w := by
    unfold sourceVolume; positivity
  obtain ⟨j, hj, hUj, hgw⟩ := first_adequate_guess hκ hU0 (guessCount_pos t B)
    (ssb_volume_le_lastGuess hB σ E hhi hne w)
  set J := guessCount t B with hJ
  set dw := denseWeight D.θ B with hdw
  have hdw0 : 0 ≤ dw := ssb_denseWeight_nonneg _ _
  have hdw1 : dw ≤ 1 / 2 := ssb_denseWeight_le_half D.θ_lt hB
  have hmj : cm ≤ eventMass (oneGuess D L ht1 hB σ lo hi E hlh hhi hE
      (2 ^ j * baseCard hB σ lo hi)) (ssbUsefulEv D L ht1 hB σ lo hi E hlh hhi hE) w := by
    refine hbm N B hB σ lo hi E hlh hhi hE B hB σ hE _ w ?_
    push_cast
    exact hUj
  rw [ssb_sampler_eventMass]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin J)), 0 ≤ (1 - dw) * guessWeight J i.val *
      eventMass (oneGuess D L ht1 hB σ lo hi E hlh hhi hE (2 ^ i.val * baseCard hB σ lo hi))
        (ssbUsefulEv D L ht1 hB σ lo hi E hlh hhi hE) w := fun i _ =>
    mul_nonneg (mul_nonneg (by linarith) (guessWeight_nonneg _ _)) (eventMass_nonneg _ _ _)
  have hsingle := Finset.single_le_sum hterm (Finset.mem_univ (⟨j, hj⟩ : Fin J))
  have hdense : 0 ≤ dw * eventMass (oneGuess D L ht1 Nat.one_pos (oneMask N) lo hi E hlh hhi
      (hE.trans (pieceBase_subset_one hB σ hhi)) (denseAllow t (hi - lo)))
        (ssbUsefulEv D L ht1 hB σ lo hi E hlh hhi hE) w :=
    mul_nonneg hdw0 (eventMass_nonneg _ _ _)
  have hq0 : 0 ≤ (((pieceBase hB σ lo hi).card : ℝ) / ((pieceBase hB σ lo hi).card +
      sourceVolume (t + 1) (subHost hB σ lo hi E) w)) ^ (1 / 4 : ℝ) := by positivity
  have key : 1 / 2 * c₀ * cm * (((pieceBase hB σ lo hi).card : ℝ) /
      ((pieceBase hB σ lo hi).card + sourceVolume (t + 1) (subHost hB σ lo hi E) w)) ^
        (1 / 4 : ℝ) ≤ (1 - dw) * guessWeight J j * eventMass (oneGuess D L ht1 hB σ lo hi E hlh
          hhi hE (2 ^ j * baseCard hB σ lo hi))
            (ssbUsefulEv D L ht1 hB σ lo hi E hlh hhi hE) w := by
    have hgw0 : 0 ≤ guessWeight J j := guessWeight_nonneg _ _
    calc 1 / 2 * c₀ * cm * (((pieceBase hB σ lo hi).card : ℝ) /
          ((pieceBase hB σ lo hi).card + sourceVolume (t + 1) (subHost hB σ lo hi E) w)) ^
            (1 / 4 : ℝ)
        = 1 / 2 * (c₀ * (((pieceBase hB σ lo hi).card : ℝ) /
          ((pieceBase hB σ lo hi).card + sourceVolume (t + 1) (subHost hB σ lo hi E) w)) ^
            (1 / 4 : ℝ)) * cm := by ring
      _ ≤ (1 - dw) * guessWeight J j * cm :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hgw (by positivity) (by linarith))
            hcm.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hmj (mul_nonneg (by linarith) hgw0)
  exact key.trans (hsingle.trans (le_add_of_nonneg_left hdense))

/-- **The useful mass is at least `c B^{-α}`** (the dense branch, always adequate). -/
private theorem ssb_exists_mass_second (ht1 : 1 ≤ t) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ)
      (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1) (hE : E ⊆ pieceBase hB σ lo hi)
      (w : Fin N → Option (Fin (k + 1))),
      c * (B : ℝ) ^ (-alpha D.θ) ≤
        eventMass (sampler D L ht1 hB σ lo hi E hlh hhi hE)
          (ssbUsefulEv D L ht1 hB σ lo hi E hlh hhi hE) w := by
  obtain ⟨cm, hcm, hbm⟩ := ssb_exists_branch_mass D L ht1
  refine ⟨cm / 2, by positivity, ?_⟩
  intro N B hB σ lo hi E hlh hhi hE w
  have hdw1 : denseWeight D.θ B ≤ 1 / 2 := ssb_denseWeight_le_half D.θ_lt hB
  have hmd := hbm N B hB σ lo hi E hlh hhi hE 1 Nat.one_pos (oneMask N)
    (hE.trans (pieceBase_subset_one hB σ hhi)) (denseAllow t (hi - lo)) w
    (ssb_volume_le_denseAllow hB σ lo hi E w)
  rw [ssb_sampler_eventMass]
  have hsum : 0 ≤ ∑ j : Fin (guessCount t B), (1 - denseWeight D.θ B) *
      guessWeight (guessCount t B) j.val * eventMass (oneGuess D L ht1 hB σ lo hi E hlh hhi hE
        (2 ^ j.val * baseCard hB σ lo hi)) (ssbUsefulEv D L ht1 hB σ lo hi E hlh hhi hE) w :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (by linarith) (guessWeight_nonneg _ _)) (eventMass_nonneg _ _ _)
  have key : cm / 2 * (B : ℝ) ^ (-alpha D.θ) ≤ denseWeight D.θ B * eventMass (oneGuess D L ht1
      Nat.one_pos (oneMask N) lo hi E hlh hhi (hE.trans (pieceBase_subset_one hB σ hhi))
        (denseAllow t (hi - lo))) (ssbUsefulEv D L ht1 hB σ lo hi E hlh hhi hE) w := by
    unfold denseWeight
    have : (0 : ℝ) ≤ (B : ℝ) ^ (-alpha D.θ) / 2 := by positivity
    calc cm / 2 * (B : ℝ) ^ (-alpha D.θ) = (B : ℝ) ^ (-alpha D.θ) / 2 * cm := by ring
      _ ≤ _ := by gcongr
  exact key.trans (le_add_of_nonneg_right hsum)

/-- The decay factor is nonnegative. -/
private theorem ssb_decay_nonneg (d : ℕ) (γ : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ decay d γ s := by
  unfold decay
  have : 0 ≤ ellog s := zero_le_one.trans (one_le_ellog hs)
  positivity

/-- `J = O(log B)`: the number of guesses is at most `(log₂ ((t+1)(t+2)) + 6) (1 + log (B + 2))`. -/
private theorem ssb_guessCount_le {B : ℕ} (hB : 0 < B) :
    (guessCount t B : ℝ) ≤ ((Nat.log 2 ((t + 1) * (t + 2)) : ℕ) + 6) * ellog B := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hℓ : 1 ≤ ellog B := one_le_ellog (by positivity)
  have hpow : ((2 : ℝ) ^ Nat.log 2 B) ≤ B := by exact_mod_cast Nat.pow_log_le_self 2 hB.ne'
  have hlog : (Nat.log 2 B : ℝ) * Real.log 2 ≤ Real.log B := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlB : Real.log B ≤ ellog B - 1 := by
    unfold ellog
    have := Real.log_le_log (by positivity) (by linarith : (B : ℝ) ≤ B + 2)
    linarith
  have hn : (Nat.log 2 B : ℝ) ≤ 2 * ellog B := by
    have h0 : (0 : ℝ) ≤ Nat.log 2 B := by positivity
    nlinarith
  have hT : (0 : ℝ) ≤ (Nat.log 2 ((t + 1) * (t + 2)) : ℕ) := by positivity
  unfold guessCount
  push_cast
  nlinarith

/-- The allowance cost of the dense branch is `O(√L)`. -/
private theorem ssb_denseCost_le (θ : ℝ) (ℓ : ℕ) :
    allowanceCost θ ((1 : ℕ) : ℝ) (ℓ : ℝ) ((denseAllow t ℓ : ℕ) : ℝ) ≤
      Real.sqrt (((t + 1) * (t + 2) : ℕ) + 2) * Real.sqrt ℓ := by
  set m : ℝ := (((t + 1) * (t + 2) : ℕ) : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  have hℓ0 : (0 : ℝ) ≤ ℓ := by positivity
  have e : ((denseAllow t ℓ : ℕ) : ℝ) = (m + 1) * ℓ := by
    unfold denseAllow
    rw [hm]
    push_cast
    ring
  unfold allowanceCost
  rw [e, Nat.cast_one, Real.one_rpow, one_mul, ← Real.sqrt_mul (by positivity)]
  have hle : (ℓ : ℝ) * (ℓ + (m + 1) * ℓ) ≤ ((m + 2) * ℓ) ^ (2 : ℕ) := by
    have : (ℓ : ℝ) * (ℓ + (m + 1) * ℓ) = (m + 2) * ℓ ^ 2 := by ring
    rw [this]
    nlinarith [sq_nonneg (ℓ : ℝ)]
  calc ((ℓ : ℝ) * (ℓ + (m + 1) * ℓ)) ^ (1 / 4 : ℝ) ≤ (((m + 2) * ℓ) ^ (2 : ℕ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hle (by norm_num)
    _ = Real.sqrt ((m + 2) * ℓ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
        norm_num

/-- **The non-EMPTY load of the sampler** is at most `X B^β √κ (1 + log(B + 2))^c h(s)`. -/
private theorem ssb_exists_load_nonEmpty (ht1 : 1 ≤ t) :
    ∃ X : ℝ, 0 ≤ X ∧ ∃ c d : ℕ, ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B)
      (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
      (hE : E ⊆ pieceBase hB σ lo hi), (pieceBase hB σ lo hi).Nonempty →
      ∀ w : Fin N → Option (Fin (k + 1)),
      rawCharge (sampler D L ht1 hB σ lo hi E hlh hhi hE) (fun o _ => svloadNE L hi o) w ≤
        X * (B : ℝ) ^ beta D.θ * Real.sqrt ((pieceBase hB σ lo hi).card : ℝ) *
          (ellog B ^ c * decay d (gamma D.θ D.δ) (sourceCount t (subHost hB σ lo hi E) w)) := by
  obtain ⟨K, hK, c₀, d₀, hload⟩ := oneGuess_load ht1 D L
  set T : ℝ := ((Nat.log 2 ((t + 1) * (t + 2)) : ℕ) : ℝ) with hT
  set m : ℝ := (((t + 1) * (t + 2) : ℕ) : ℝ) with hm
  have hT0 : 0 ≤ T := by positivity
  refine ⟨K * 2 ^ (1 / 4 : ℝ) * (T + 6) + K * Real.sqrt (m + 2) * Real.sqrt 3, by positivity,
    c₀ + 1, d₀, ?_⟩
  intro N B hB σ lo hi E hlh hhi hE hne w
  have hκ1 : 1 ≤ baseCard hB σ lo hi := Finset.card_pos.mpr hne
  have hκ0 : (0 : ℝ) ≤ (baseCard hB σ lo hi : ℝ) := by positivity
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  set ℓ := ellog (B : ℝ) with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_ellog hBpos.le
  set h := decay d₀ (gamma D.θ D.δ) (sourceCount t (subHost hB σ lo hi E) w : ℝ) with hh
  have hh0 : 0 ≤ h := ssb_decay_nonneg _ _ (by positivity)
  set J := guessCount t B with hJ
  set dw := denseWeight D.θ B with hdw
  have hdw0 : 0 ≤ dw := ssb_denseWeight_nonneg _ _
  have hdw1 : dw ≤ 1 / 2 := ssb_denseWeight_le_half D.θ_lt hB
  have hbb : 0 ≤ (B : ℝ) ^ beta D.θ := by positivity
  have hℓc : ℓ ^ c₀ ≤ ℓ ^ (c₀ + 1) := pow_le_pow_right₀ hℓ1 (Nat.le_succ c₀)
  have hℓc0 : 0 ≤ ℓ ^ c₀ := by positivity
  have hsparse : ∑ j : Fin J, (1 - dw) * guessWeight J j.val *
      rawCharge (oneGuess D L ht1 hB σ lo hi E hlh hhi hE (2 ^ j.val * baseCard hB σ lo hi))
        (fun o _ => svloadNE L hi o) w ≤
      K * 2 ^ (1 / 4 : ℝ) * (T + 6) * (B : ℝ) ^ beta D.θ *
        Real.sqrt (baseCard hB σ lo hi : ℝ) * (ℓ ^ (c₀ + 1) * h) := by
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin J)), (1 - dw) * guessWeight J j.val *
        rawCharge (oneGuess D L ht1 hB σ lo hi E hlh hhi hE (2 ^ j.val * baseCard hB σ lo hi))
          (fun o _ => svloadNE L hi o) w ≤
        (K * ℓ ^ c₀ * h) * (guessWeight J j.val *
          allowanceCost D.θ B (baseCard hB σ lo hi) (2 ^ j.val * (baseCard hB σ lo hi : ℝ))) := by
      intro j _
      have h1 := hload N B hB σ lo hi E hlh hhi hE (2 ^ j.val * baseCard hB σ lo hi) w hκ1
      have e : ((2 ^ j.val * baseCard hB σ lo hi : ℕ) : ℝ) =
          2 ^ j.val * (baseCard hB σ lo hi : ℝ) := by push_cast; rfl
      rw [e] at h1
      have hA : 0 ≤ allowanceCost D.θ B (baseCard hB σ lo hi)
          (2 ^ j.val * (baseCard hB σ lo hi : ℝ)) := by
        unfold allowanceCost; positivity
      have hgw := guessWeight_nonneg J j.val
      have hK' : 0 ≤ K * allowanceCost D.θ B (baseCard hB σ lo hi)
          (2 ^ j.val * (baseCard hB σ lo hi : ℝ)) * ℓ ^ c₀ * h := by positivity
      calc (1 - dw) * guessWeight J j.val *
            rawCharge (oneGuess D L ht1 hB σ lo hi E hlh hhi hE (2 ^ j.val * baseCard hB σ lo hi))
              (fun o _ => svloadNE L hi o) w
          ≤ (1 - dw) * guessWeight J j.val * (K * allowanceCost D.θ B (baseCard hB σ lo hi)
              (2 ^ j.val * (baseCard hB σ lo hi : ℝ)) * ℓ ^ c₀ * h) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith) hgw)
        _ ≤ 1 * guessWeight J j.val * (K * allowanceCost D.θ B (baseCard hB σ lo hi)
              (2 ^ j.val * (baseCard hB σ lo hi : ℝ)) * ℓ ^ c₀ * h) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hgw) hK'
        _ = _ := by ring
    calc _ ≤ ∑ j : Fin J, (K * ℓ ^ c₀ * h) * (guessWeight J j.val *
          allowanceCost D.θ B (baseCard hB σ lo hi) (2 ^ j.val * (baseCard hB σ lo hi : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (K * ℓ ^ c₀ * h) * ∑ j ∈ Finset.range J, guessWeight J j *
          allowanceCost D.θ B (baseCard hB σ lo hi) (2 ^ j * (baseCard hB σ lo hi : ℝ)) := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => guessWeight J j *
            allowanceCost D.θ B (baseCard hB σ lo hi) (2 ^ j * (baseCard hB σ lo hi : ℝ))) J]
      _ ≤ (K * ℓ ^ c₀ * h) * (2 ^ (1 / 4 : ℝ) * J * (B : ℝ) ^ beta D.θ *
          Real.sqrt (baseCard hB σ lo hi : ℝ)) :=
          mul_le_mul_of_nonneg_left (guess_cost_le D.θ hBpos.le hκ0 J) (by positivity)
      _ ≤ (K * ℓ ^ c₀ * h) * (2 ^ (1 / 4 : ℝ) * ((T + 6) * ℓ) * (B : ℝ) ^ beta D.θ *
          Real.sqrt (baseCard hB σ lo hi : ℝ)) := by
          have := ssb_guessCount_le (t := t) hB
          gcongr
      _ = K * 2 ^ (1 / 4 : ℝ) * (T + 6) * (B : ℝ) ^ beta D.θ *
          Real.sqrt (baseCard hB σ lo hi : ℝ) * (ℓ ^ c₀ * ℓ * h) := by ring
      _ ≤ _ := by
          rw [← pow_succ]
  have hL1 : 1 ≤ baseCard Nat.one_pos (oneMask N) lo hi :=
    Finset.card_pos.mpr (hne.mono (pieceBase_subset_one hB σ hhi))
  have hbc : baseCard Nat.one_pos (oneMask N) lo hi = hi - lo := by
    change (pieceBase Nat.one_pos (oneMask N) lo hi).card = hi - lo
    rw [pieceBase_one hhi, Nat.card_Ico]
  have hd1 := hload N 1 Nat.one_pos (oneMask N) lo hi E hlh hhi
    (hE.trans (pieceBase_subset_one hB σ hhi)) (denseAllow t (hi - lo)) w hL1
  rw [hbc] at hd1
  have hlen : ((hi - lo : ℕ) : ℝ) ≤ 3 * B * (baseCard hB σ lo hi : ℝ) := by
    have h1 : hi - lo < B * (baseCard hB σ lo hi + 2) := length_lt_pieceBase hB σ hhi
    have h2 : B * (baseCard hB σ lo hi + 2) ≤ 3 * B * baseCard hB σ lo hi := by nlinarith
    exact_mod_cast h1.le.trans h2
  have hdb := dense_branch_le D.θ hBpos hκ0 (by positivity) hlen
  have hdense : dw * rawCharge (oneGuess D L ht1 Nat.one_pos (oneMask N) lo hi E hlh hhi
      (hE.trans (pieceBase_subset_one hB σ hhi)) (denseAllow t (hi - lo)))
        (fun o _ => svloadNE L hi o) w ≤
      K * Real.sqrt (m + 2) * Real.sqrt 3 * (B : ℝ) ^ beta D.θ *
        Real.sqrt (baseCard hB σ lo hi : ℝ) * (ℓ ^ (c₀ + 1) * h) := by
    have hA := ssb_denseCost_le (t := t) D.θ (hi - lo)
    have hell : ellog ((1 : ℕ) : ℝ) ^ c₀ ≤ ℓ ^ c₀ :=
      pow_le_pow_left₀ (zero_le_one.trans (one_le_ellog (by norm_num)))
        (ellog_mono (by norm_num) (by simpa only [Nat.cast_one, Nat.one_le_cast] using hB1)) c₀
    have hd2 : rawCharge (oneGuess D L ht1 Nat.one_pos (oneMask N) lo hi E hlh hhi
        (hE.trans (pieceBase_subset_one hB σ hhi)) (denseAllow t (hi - lo)))
          (fun o _ => svloadNE L hi o) w ≤
        K * (Real.sqrt (m + 2) * Real.sqrt ((hi - lo : ℕ) : ℝ)) * ℓ ^ c₀ * h := by
      refine hd1.trans ?_
      change K * allowanceCost D.θ ((1 : ℕ) : ℝ) ((hi - lo : ℕ) : ℝ)
          ((denseAllow t (hi - lo) : ℕ) : ℝ) * ellog ((1 : ℕ) : ℝ) ^ c₀ * h ≤ _
      have hell0 : 0 ≤ ellog ((1 : ℕ) : ℝ) ^ c₀ :=
        pow_nonneg (zero_le_one.trans (one_le_ellog (by norm_num))) _
      have := mul_le_mul hA hell hell0 (by positivity)
      have := mul_le_mul_of_nonneg_left this hK
      have := mul_le_mul_of_nonneg_right this hh0
      calc _ = K * (allowanceCost D.θ ((1 : ℕ) : ℝ) ((hi - lo : ℕ) : ℝ)
            ((denseAllow t (hi - lo) : ℕ) : ℝ) * ellog ((1 : ℕ) : ℝ) ^ c₀) * h := by ring
        _ ≤ K * (Real.sqrt (m + 2) * Real.sqrt ((hi - lo : ℕ) : ℝ) * ℓ ^ c₀) * h := this
        _ = _ := by ring
    have hsq0 : 0 ≤ Real.sqrt (m + 2) := Real.sqrt_nonneg _
    calc dw * rawCharge (oneGuess D L ht1 Nat.one_pos (oneMask N) lo hi E hlh hhi
          (hE.trans (pieceBase_subset_one hB σ hhi)) (denseAllow t (hi - lo)))
            (fun o _ => svloadNE L hi o) w
        ≤ dw * (K * (Real.sqrt (m + 2) * Real.sqrt ((hi - lo : ℕ) : ℝ)) * ℓ ^ c₀ * h) :=
          mul_le_mul_of_nonneg_left hd2 hdw0
      _ = (K * Real.sqrt (m + 2) * ℓ ^ c₀ * h / 2) *
          ((B : ℝ) ^ (-alpha D.θ) * Real.sqrt ((hi - lo : ℕ) : ℝ)) := by
          rw [hdw]; unfold denseWeight; ring
      _ ≤ (K * Real.sqrt (m + 2) * ℓ ^ c₀ * h / 2) *
          (Real.sqrt 3 * (B : ℝ) ^ beta D.θ * Real.sqrt (baseCard hB σ lo hi : ℝ)) :=
          mul_le_mul_of_nonneg_left hdb (by positivity)
      _ ≤ (K * Real.sqrt (m + 2) * ℓ ^ (c₀ + 1) * h) *
          (Real.sqrt 3 * (B : ℝ) ^ beta D.θ * Real.sqrt (baseCard hB σ lo hi : ℝ)) := by
          have h0 : 0 ≤ K * Real.sqrt (m + 2) * h := by positivity
          have h1 : K * Real.sqrt (m + 2) * ℓ ^ c₀ * h / 2 ≤
              K * Real.sqrt (m + 2) * ℓ ^ (c₀ + 1) * h := by
            nlinarith [mul_le_mul_of_nonneg_left hℓc h0, mul_nonneg h0 hℓc0]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  rw [ssb_sampler_rawCharge]
  calc _ ≤ K * Real.sqrt (m + 2) * Real.sqrt 3 * (B : ℝ) ^ beta D.θ *
        Real.sqrt (baseCard hB σ lo hi : ℝ) * (ℓ ^ (c₀ + 1) * h) +
      K * 2 ^ (1 / 4 : ℝ) * (T + 6) * (B : ℝ) ^ beta D.θ *
        Real.sqrt (baseCard hB σ lo hi : ℝ) * (ℓ ^ (c₀ + 1) * h) := add_le_add hdense hsparse
    _ = _ := by ring

/-- With `s ≥ 1`, `1 / ((s + 1) s^δ) ≤ h(s)`. -/
private theorem ssb_inv_le_decay {θ δ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) (hδ : 0 < δ) (d : ℕ)
    {s : ℝ} (hs : 1 ≤ s) : 1 / ((s + 1) * s ^ δ) ≤ decay d (gamma θ δ) s := by
  have hγ0 : 0 < gamma θ δ := SamplerBudget.gamma_pos hθ hδ
  have hγ1 : gamma θ δ ≤ 1 :=
    (min_le_left _ _).trans ((alpha_le_quarter hθ0).trans (by norm_num))
  have h1 : (s + 1) ^ gamma θ δ ≤ s + 1 := Real.rpow_le_self_of_one_le (by linarith) hγ1
  have h2 : 1 ≤ s ^ δ := Real.one_le_rpow hs hδ.le
  have h3 : 1 ≤ ellog s ^ d := one_le_pow₀ (one_le_ellog (by linarith))
  have h4 : 0 < (s + 1) ^ gamma θ δ := Real.rpow_pos_of_pos (by linarith) _
  unfold decay
  calc 1 / ((s + 1) * s ^ δ) ≤ 1 / (s + 1) ^ gamma θ δ :=
        one_div_le_one_div_of_le h4 (by nlinarith)
    _ ≤ ellog s ^ d / (s + 1) ^ gamma θ δ := by gcongr

/-- **The EMPTY charge with an eligible source**: at most
`(3/2) C B^β √κ (1 + log(B + 2))^c h(s)`. -/
private theorem ssb_empty_charge_pos (ht1 : 1 ≤ t) {N B : ℕ} (hB : 0 < B)
    (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (w : Fin N → Option (Fin (k + 1))) (d : ℕ)
    (hs : 1 ≤ sourceCount t (subHost hB σ lo hi E) w) :
    (sampler D L ht1 hB σ lo hi E hlh hhi hE).prob w emptyLabel *
        (hostDual ht1 D hB σ lo hi E hlh hhi hE).load w ≤
      3 / 2 * D.C * (B : ℝ) ^ beta D.θ * Real.sqrt ((pieceBase hB σ lo hi).card : ℝ) *
        (ellog B ^ D.c * decay d (gamma D.θ D.δ) (sourceCount t (subHost hB σ lo hi E) w)) := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hκ0 : (0 : ℝ) ≤ ((pieceBase hB σ lo hi).card : ℝ) := by positivity
  have hsR : (1 : ℝ) ≤ (sourceCount t (subHost hB σ lo hi E) w : ℝ) := by exact_mod_cast hs
  set dw := denseWeight D.θ B with hdw
  have hdw0 : 0 ≤ dw := ssb_denseWeight_nonneg _ _
  have hdw1 : dw ≤ 1 / 2 := ssb_denseWeight_le_half D.θ_lt hB
  set J := guessCount t B with hJ
  have hp : (sampler D L ht1 hB σ lo hi E hlh hhi hE).prob w emptyLabel ≤
      (dw + 1 / B) / ((sourceCount t (subHost hB σ lo hi E) w : ℝ) + 1) := by
    rw [ssb_sampler_prob]
    have hd : (oneGuess D L ht1 Nat.one_pos (oneMask N) lo hi E hlh hhi
        (hE.trans (pieceBase_subset_one hB σ hhi)) (denseAllow t (hi - lo))).prob w emptyLabel ≤
        1 / (((1 : ℕ) : ℝ) * ((sourceCount t (subHost hB σ lo hi E) w : ℝ) + 1)) :=
      oneGuess_empty_le ht1 D L Nat.one_pos (oneMask N) lo hi E hlh hhi
        (hE.trans (pieceBase_subset_one hB σ hhi)) (denseAllow t (hi - lo)) w hs
    rw [Nat.cast_one, one_mul] at hd
    have hq0 : (0 : ℝ) ≤ 1 / ((B : ℝ) * ((sourceCount t (subHost hB σ lo hi E) w : ℝ) + 1)) := by
      positivity
    have hsum : ∑ j : Fin J, (1 - dw) * guessWeight J j.val *
        (oneGuess D L ht1 hB σ lo hi E hlh hhi hE (2 ^ j.val * baseCard hB σ lo hi)).prob w
          emptyLabel ≤ 1 / ((B : ℝ) * ((sourceCount t (subHost hB σ lo hi E) w : ℝ) + 1)) := by
      calc _ ≤ ∑ j : Fin J, guessWeight J j.val *
            (1 / ((B : ℝ) * ((sourceCount t (subHost hB σ lo hi E) w : ℝ) + 1))) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h1 := oneGuess_empty_le ht1 D L hB σ lo hi E hlh hhi hE
              (2 ^ j.val * baseCard hB σ lo hi) w hs
            have hgw := guessWeight_nonneg J j.val
            calc (1 - dw) * guessWeight J j.val *
                  (oneGuess D L ht1 hB σ lo hi E hlh hhi hE (2 ^ j.val * baseCard hB σ lo hi)).prob
                    w emptyLabel
                ≤ (1 - dw) * guessWeight J j.val *
                  (1 / ((B : ℝ) * ((sourceCount t (subHost hB σ lo hi E) w : ℝ) + 1))) :=
                  mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith) hgw)
              _ ≤ 1 * guessWeight J j.val *
                  (1 / ((B : ℝ) * ((sourceCount t (subHost hB σ lo hi E) w : ℝ) + 1))) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hgw) hq0
              _ = _ := by ring
        _ = (∑ j ∈ Finset.range J, guessWeight J j) *
            (1 / ((B : ℝ) * ((sourceCount t (subHost hB σ lo hi E) w : ℝ) + 1))) := by
            rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => guessWeight J j) J]
        _ = _ := by rw [sum_guessWeight (guessCount_pos t B), one_mul]
    calc _ ≤ dw * (1 / ((sourceCount t (subHost hB σ lo hi E) w : ℝ) + 1)) +
          1 / ((B : ℝ) * ((sourceCount t (subHost hB σ lo hi E) w : ℝ) + 1)) :=
          add_le_add (mul_le_mul_of_nonneg_left hd hdw0) hsum
      _ = _ := by field_simp
  have hH := D.pos t ht1 le_rfl N B hB σ lo hi E hlh hhi hE w (by omega)
  have hℓ : 0 ≤ ellog B ^ D.c := pow_nonneg (zero_le_one.trans (one_le_ellog hBpos.le)) _
  have hHb0 : 0 ≤ D.C * ellog B ^ D.c * Real.sqrt (B * (pieceBase hB σ lo hi).card) /
      (sourceCount t (subHost hB σ lo hi E) w : ℝ) ^ D.δ := by
    have := D.C_pos.le
    positivity
  have hp0 := (sampler D L ht1 hB σ lo hi E hlh hhi hE).prob_nonneg w emptyLabel
  have hkey : (dw + 1 / B) * Real.sqrt (B * (pieceBase hB σ lo hi).card) ≤
      3 / 2 * ((B : ℝ) ^ beta D.θ * Real.sqrt ((pieceBase hB σ lo hi).card : ℝ)) := by
    have h1 := dense_empty_eq D.θ hBpos hκ0
    have h2 := empty_charge_le D.θ hB1 hκ0
      (show alpha D.θ ≤ 1 from (alpha_le_quarter D.θ_nonneg).trans (by norm_num))
    rw [Real.rpow_neg_one] at h2
    have h3 : 0 ≤ (B : ℝ) ^ beta D.θ * Real.sqrt ((pieceBase hB σ lo hi).card : ℝ) := by
      positivity
    rw [hdw]
    unfold denseWeight
    have e : ((B : ℝ) ^ (-alpha D.θ) / 2 + 1 / B) * Real.sqrt (B * (pieceBase hB σ lo hi).card)
        = ((B : ℝ) ^ (-alpha D.θ) * Real.sqrt (B * (pieceBase hB σ lo hi).card)) / 2 +
          (B : ℝ)⁻¹ * Real.sqrt (B * (pieceBase hB σ lo hi).card) := by ring
    rw [e, h1]
    linarith
  have hdec := ssb_inv_le_decay D.θ_nonneg D.θ_lt D.δ_pos d hsR
  calc _ ≤ (sampler D L ht1 hB σ lo hi E hlh hhi hE).prob w emptyLabel *
        (D.C * ellog B ^ D.c * Real.sqrt (B * (pieceBase hB σ lo hi).card) /
          (sourceCount t (subHost hB σ lo hi E) w : ℝ) ^ D.δ) :=
        mul_le_mul_of_nonneg_left hH hp0
    _ ≤ (dw + 1 / B) / ((sourceCount t (subHost hB σ lo hi E) w : ℝ) + 1) *
        (D.C * ellog B ^ D.c * Real.sqrt (B * (pieceBase hB σ lo hi).card) /
          (sourceCount t (subHost hB σ lo hi E) w : ℝ) ^ D.δ) :=
        mul_le_mul_of_nonneg_right hp hHb0
    _ = (D.C * ellog B ^ D.c) * ((dw + 1 / B) * Real.sqrt (B * (pieceBase hB σ lo hi).card)) *
        (1 / ((sourceCount t (subHost hB σ lo hi E) w : ℝ) + 1) *
          (1 / (sourceCount t (subHost hB σ lo hi E) w : ℝ) ^ D.δ)) := by ring
    _ ≤ (D.C * ellog B ^ D.c) *
        (3 / 2 * ((B : ℝ) ^ beta D.θ * Real.sqrt ((pieceBase hB σ lo hi).card : ℝ))) *
        decay d (gamma D.θ D.δ) (sourceCount t (subHost hB σ lo hi E) w) := by
        have := D.C_pos.le
        rw [one_div_mul_one_div]
        gcongr
    _ = _ := by ring

/-- **The EMPTY charge without an eligible source** is paid by the useful mass. -/
private theorem ssb_empty_charge_zero (ht1 : 1 ≤ t) {N B : ℕ} (hB : 0 < B)
    (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (w : Fin N → Option (Fin (k + 1))) (d : ℕ)
    (hs : sourceCount t (subHost hB σ lo hi E) w = 0) :
    (sampler D L ht1 hB σ lo hi E hlh hhi hE).prob w emptyLabel *
        (hostDual ht1 D hB σ lo hi E hlh hhi hE).load w ≤
      eventMass (sampler D L ht1 hB σ lo hi E hlh hhi hE)
          (ssbUsefulEv D L ht1 hB σ lo hi E hlh hhi hE) w *
        (D.C * ((B : ℝ) ^ beta D.θ * ellog B ^ D.c * Real.sqrt ((pieceBase hB σ lo hi).card +
          sourceVolume (t + 1) (subHost hB σ lo hi E) w)) *
        decay d (gamma D.θ D.δ) (sourceCount t (subHost hB σ lo hi E) w)) := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hp0 := (sampler D L ht1 hB σ lo hi E hlh hhi hE).prob_nonneg w emptyLabel
  have hpg := DenseSampler.prob_le_eventMass (sampler D L ht1 hB σ lo hi E hlh hhi hE)
    (ssbUsefulEv D L ht1 hB σ lo hi E hlh hhi hE) w emptyLabel
    (ssb_useful_empty D L ht1 hB σ lo hi E hlh hhi hE w hs)
  have hH := D.neg t ht1 le_rfl N B hB σ lo hi E hlh hhi hE w hs
  have hU := sourceVolume_le_succ w t (subHost hB σ lo hi E)
  have hdec : 1 ≤ decay d (gamma D.θ D.δ) (sourceCount t (subHost hB σ lo hi E) w : ℝ) := by
    rw [hs]
    unfold decay
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, div_one]
    exact one_le_pow₀ (one_le_ellog le_rfl)
  have hθβ : (B : ℝ) ^ D.θ ≤ (B : ℝ) ^ beta D.θ :=
    Real.rpow_le_rpow_of_exponent_le hB1 (le_beta D.θ_lt.le)
  have hℓ : 0 ≤ ellog B ^ D.c := pow_nonneg (zero_le_one.trans (one_le_ellog hBpos.le)) _
  have hU0 : 0 ≤ sourceVolume t (subHost hB σ lo hi E) w := by
    unfold sourceVolume; positivity
  have hHb : (hostDual ht1 D hB σ lo hi E hlh hhi hE).load w ≤
      D.C * ((B : ℝ) ^ beta D.θ * ellog B ^ D.c * Real.sqrt ((pieceBase hB σ lo hi).card +
        sourceVolume (t + 1) (subHost hB σ lo hi E) w)) := by
    refine hH.trans ?_
    have hsq : Real.sqrt ((pieceBase hB σ lo hi).card + sourceVolume t (subHost hB σ lo hi E) w)
        ≤ Real.sqrt ((pieceBase hB σ lo hi).card +
          sourceVolume (t + 1) (subHost hB σ lo hi E) w) :=
      Real.sqrt_le_sqrt (by linarith)
    have hC := D.C_pos.le
    calc D.C * (B : ℝ) ^ D.θ * ellog B ^ D.c * Real.sqrt ((pieceBase hB σ lo hi).card +
          sourceVolume t (subHost hB σ lo hi E) w)
        = D.C * ((B : ℝ) ^ D.θ * ellog B ^ D.c * Real.sqrt ((pieceBase hB σ lo hi).card +
          sourceVolume t (subHost hB σ lo hi E) w)) := by ring
      _ ≤ _ := by gcongr
  have hHb0 : 0 ≤ D.C * ((B : ℝ) ^ beta D.θ * ellog B ^ D.c *
      Real.sqrt ((pieceBase hB σ lo hi).card + sourceVolume (t + 1) (subHost hB σ lo hi E) w)) :=
    mul_nonneg D.C_pos.le (by positivity)
  calc _ ≤ (sampler D L ht1 hB σ lo hi E hlh hhi hE).prob w emptyLabel *
        (D.C * ((B : ℝ) ^ beta D.θ * ellog B ^ D.c * Real.sqrt ((pieceBase hB σ lo hi).card +
          sourceVolume (t + 1) (subHost hB σ lo hi E) w))) :=
        mul_le_mul_of_nonneg_left hHb hp0
    _ ≤ eventMass (sampler D L ht1 hB σ lo hi E hlh hhi hE)
          (ssbUsefulEv D L ht1 hB σ lo hi E hlh hhi hE) w *
        (D.C * ((B : ℝ) ^ beta D.θ * ellog B ^ D.c * Real.sqrt ((pieceBase hB σ lo hi).card +
          sourceVolume (t + 1) (subHost hB σ lo hi E) w))) :=
        mul_le_mul_of_nonneg_right hpg hHb0
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (eventMass_nonneg _ _ _)
        nlinarith

/-- The arithmetic of the final constant. -/
private theorem ssb_ledger_le {X Y C₀ ca cb Φ V : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hC₀ : 0 ≤ C₀)
    (hca : 0 < ca) (hcb : 0 < cb) (hΦ : 0 ≤ Φ) (hV : V ≤ X / ca * Φ + (Y / ca + C₀) * Φ ∨
      V ≤ (X + Y) / cb * Φ) :
    V ≤ (X / ca + Y / ca + C₀ + (X + Y) / cb) * Φ := by
  have h1 : 0 ≤ X / ca * Φ := by positivity
  have h2 : 0 ≤ Y / ca * Φ := by positivity
  have h3 : 0 ≤ (X + Y) / cb * Φ := by positivity
  have h4 : 0 ≤ C₀ * Φ := by positivity
  rcases hV with hV | hV <;> nlinarith

/-- **The raw ledger of the sampler**: positive useful mass and the two bounds of
`js:sampler` on every host with a nonempty base. -/
private theorem ssb_exists_raw_bounds (ht1 : 1 ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c d : ℕ, ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B)
      (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
      (hE : E ⊆ pieceBase hB σ lo hi), (pieceBase hB σ lo hi).Nonempty →
      ∀ w : Fin N → Option (Fin (k + 1)),
      0 < eventMass (sampler D L ht1 hB σ lo hi E hlh hhi hE)
        (ssbUsefulEv D L ht1 hB σ lo hi E hlh hhi hE) w ∧
      rawCharge (sampler D L ht1 hB σ lo hi E hlh hhi hE)
          (svload ht1 D L hB σ lo hi E hlh hhi hE) w ≤
        C * eventMass (sampler D L ht1 hB σ lo hi E hlh hhi hE)
            (ssbUsefulEv D L ht1 hB σ lo hi E hlh hhi hE) w *
          ((B : ℝ) ^ beta D.θ * ellog B ^ c * Real.sqrt ((pieceBase hB σ lo hi).card +
            sourceVolume (t + 1) (subHost hB σ lo hi E) w)) *
          decay d (gamma D.θ D.δ) (sourceCount t (subHost hB σ lo hi E) w) ∧
      (1 ≤ sourceCount t (subHost hB σ lo hi E) w →
        rawCharge (sampler D L ht1 hB σ lo hi E hlh hhi hE)
            (svload ht1 D L hB σ lo hi E hlh hhi hE) w ≤
          C * eventMass (sampler D L ht1 hB σ lo hi E hlh hhi hE)
              (ssbUsefulEv D L ht1 hB σ lo hi E hlh hhi hE) w *
            (ellog B ^ c * Real.sqrt (B * (pieceBase hB σ lo hi).card)) *
            decay d (gamma D.θ D.δ) (sourceCount t (subHost hB σ lo hi E) w)) := by
  obtain ⟨X, hX, c₀, d₀, hNE⟩ := ssb_exists_load_nonEmpty D L ht1
  obtain ⟨ca, hca, hma⟩ := ssb_exists_mass_first D L ht1
  obtain ⟨cb, hcb, hmb⟩ := ssb_exists_mass_second D L ht1
  have hC0 := D.C_pos.le
  have hY0 : 0 ≤ 3 / 2 * D.C := by positivity
  refine ⟨X / ca + 3 / 2 * D.C / ca + D.C + (X + 3 / 2 * D.C) / cb, by positivity, c₀ + D.c,
    d₀, ?_⟩
  intro N B hB σ lo hi E hlh hhi hE hne w
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hκ : (0 : ℝ) < (pieceBase hB σ lo hi).card := by exact_mod_cast Finset.card_pos.mpr hne
  have hU0 : 0 ≤ sourceVolume (t + 1) (subHost hB σ lo hi E) w := by
    unfold sourceVolume; positivity
  have hga := hma N B hB σ lo hi E hlh hhi hE hne w
  have hgb := hmb N B hB σ lo hi E hlh hhi hE w
  have hNEw := hNE N B hB σ lo hi E hlh hhi hE hne w
  have hsplit := ssb_rawCharge_svload D L ht1 hB σ lo hi E hlh hhi hE
    (sampler D L ht1 hB σ lo hi E hlh hhi hE) w
  have hEpos := fun hs => ssb_empty_charge_pos D L ht1 hB σ lo hi E hlh hhi hE w d₀ hs
  have hEzero := fun hs => ssb_empty_charge_zero D L ht1 hB σ lo hi E hlh hhi hE w d₀ hs
  have hh0 : 0 ≤ decay d₀ (gamma D.θ D.δ) (sourceCount t (subHost hB σ lo hi E) w : ℝ) :=
    ssb_decay_nonneg _ _ (by positivity)
  have hℓ1 : 1 ≤ ellog (B : ℝ) := one_le_ellog hBpos.le
  rw [hsplit]
  generalize eventMass (sampler D L ht1 hB σ lo hi E hlh hhi hE)
    (ssbUsefulEv D L ht1 hB σ lo hi E hlh hhi hE) w = g at hga hgb hEzero ⊢
  generalize rawCharge (sampler D L ht1 hB σ lo hi E hlh hhi hE)
    (fun o _ => svloadNE L hi o) w = NE at hNEw ⊢
  generalize (sampler D L ht1 hB σ lo hi E hlh hhi hE).prob w emptyLabel *
    (hostDual ht1 D hB σ lo hi E hlh hhi hE).load w = pH at hEpos hEzero ⊢
  generalize decay d₀ (gamma D.θ D.δ) (sourceCount t (subHost hB σ lo hi E) w : ℝ) = h
    at hNEw hEpos hEzero hh0 ⊢
  generalize ellog (B : ℝ) = ℓ at hNEw hEpos hEzero hℓ1 ⊢
  generalize ((pieceBase hB σ lo hi).card : ℝ) = κ at hκ hga hgb hNEw hEpos hEzero ⊢
  generalize sourceVolume (t + 1) (subHost hB σ lo hi E) w = U at hU0 hga hEzero ⊢
  generalize sourceCount t (subHost hB σ lo hi E) w = s at hEpos hEzero ⊢
  clear hsplit hNE hma hmb
  have hq : 0 < (κ / (κ + U)) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (div_pos hκ (by linarith)) _
  have hgpos : 0 < g := (mul_pos hca hq).trans_le hga
  have hℓc : ℓ ^ c₀ ≤ ℓ ^ (c₀ + D.c) := pow_le_pow_right₀ hℓ1 (Nat.le_add_right _ _)
  have hℓd : ℓ ^ D.c ≤ ℓ ^ (c₀ + D.c) := pow_le_pow_right₀ hℓ1 (Nat.le_add_left _ _)
  have hℓ0 : 0 ≤ ℓ ^ (c₀ + D.c) := by positivity
  have hbb : 0 ≤ (B : ℝ) ^ beta D.θ := by positivity
  have hNE' : NE ≤ X * (B : ℝ) ^ beta D.θ * Real.sqrt κ * (ℓ ^ (c₀ + D.c) * h) :=
    hNEw.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hℓc hh0) (by positivity))
  have hpos : 1 ≤ s →
      pH ≤ 3 / 2 * D.C * (B : ℝ) ^ beta D.θ * Real.sqrt κ * (ℓ ^ (c₀ + D.c) * h) := fun hs =>
    (hEpos hs).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hℓd hh0)
      (by positivity))
  have hΦ0 : 0 ≤ g * ((B : ℝ) ^ beta D.θ * ℓ ^ (c₀ + D.c) * Real.sqrt (κ + U)) * h := by
    positivity
  have hrn : ∀ Z : ℝ, 0 ≤ Z → ∀ V : ℝ,
      V ≤ Z * (B : ℝ) ^ beta D.θ * Real.sqrt κ * (ℓ ^ (c₀ + D.c) * h) →
      V ≤ Z / ca * (g * ((B : ℝ) ^ beta D.θ * ℓ ^ (c₀ + D.c) * Real.sqrt (κ + U)) * h) := by
    intro Z hZ V hV
    have := ratio_negative D.θ hBpos hκ hU0 hca hZ (by positivity) hV hga
    rw [div_le_iff₀ hgpos] at this
    calc V ≤ Z / ca * (B : ℝ) ^ beta D.θ * Real.sqrt (κ + U) * (ℓ ^ (c₀ + D.c) * h) * g := this
      _ = _ := by ring
  have hE' : pH ≤ (3 / 2 * D.C / ca + D.C) *
      (g * ((B : ℝ) ^ beta D.θ * ℓ ^ (c₀ + D.c) * Real.sqrt (κ + U)) * h) := by
    rcases Nat.eq_zero_or_pos s with hs | hs
    · have h1 := hEzero hs
      have h2 : g * (D.C * ((B : ℝ) ^ beta D.θ * ℓ ^ D.c * Real.sqrt (κ + U)) * h) ≤
          D.C * (g * ((B : ℝ) ^ beta D.θ * ℓ ^ (c₀ + D.c) * Real.sqrt (κ + U)) * h) := by
        have : (B : ℝ) ^ beta D.θ * ℓ ^ D.c * Real.sqrt (κ + U) ≤
            (B : ℝ) ^ beta D.θ * ℓ ^ (c₀ + D.c) * Real.sqrt (κ + U) := by gcongr
        calc _ = D.C * (g * ((B : ℝ) ^ beta D.θ * ℓ ^ D.c * Real.sqrt (κ + U)) * h) := by ring
          _ ≤ _ := by gcongr
      have h3 : 0 ≤ 3 / 2 * D.C / ca *
          (g * ((B : ℝ) ^ beta D.θ * ℓ ^ (c₀ + D.c) * Real.sqrt (κ + U)) * h) := by positivity
      linarith
    · have h1 := hrn _ hY0 pH (hpos hs)
      have h3 : 0 ≤ D.C *
          (g * ((B : ℝ) ^ beta D.θ * ℓ ^ (c₀ + D.c) * Real.sqrt (κ + U)) * h) := by positivity
      linarith
  refine ⟨hgpos, ?_, ?_⟩
  · have := ssb_ledger_le hX hY0 hC0 hca hcb hΦ0 (V := NE + pH)
      (Or.inl (add_le_add (hrn X hX NE hNE') hE'))
    calc NE + pH ≤ _ := this
      _ = _ := by ring
  · intro hs
    have hD : NE + pH ≤
        (X + 3 / 2 * D.C) * (B : ℝ) ^ beta D.θ * Real.sqrt κ * (ℓ ^ (c₀ + D.c) * h) := by
      have := hpos hs
      linarith
    have h1 := ratio_positive D.θ hBpos hκ.le hcb (by positivity) (by positivity) hD hgb
    rw [div_le_iff₀ hgpos] at h1
    have hΨ0 : 0 ≤ g * (ℓ ^ (c₀ + D.c) * Real.sqrt (B * κ)) * h := by positivity
    have := ssb_ledger_le hX hY0 hC0 hca hcb hΨ0 (V := NE + pH)
      (Or.inr (h1.trans (le_of_eq (by ring))))
    calc NE + pH ≤ _ := this
      _ = _ := by ring

end Build

/-- **`js:sampler`**: the source sampler with two simultaneous bounds, from the level duals of
`𝓘_t` and the product families of `R_0, …, R_{t+1}`. -/
theorem sourceSampler_of_nodeDuals (ht1 : 1 ≤ t) (D : NodeDuals k t) (L : Ladder k (t + 1)) :
    Nonempty (SourceSampler k t D.θ D.δ) := by
  obtain ⟨C, hC, c, d, hraw⟩ := ssb_exists_raw_bounds D L ht1
  exact ⟨{ C := C
           c := c
           d := d
           ε := 1 / 8
           m₁ := 4
           C_nonneg := hC
           ε_pos := by norm_num
           prep := fun N B hB σ lo hi E hlh hhi hE _ => sourcePrep D L ht1 hB σ lo hi E hlh hhi hE
           useful_pos := fun N B hB σ lo hi E hlh hhi hE hne w =>
             (hraw N B hB σ lo hi E hlh hhi hE hne w).1
           first := fun N B hB σ lo hi E hlh hhi hE hne w =>
             (hraw N B hB σ lo hi E hlh hhi hE hne w).2.1
           second := fun N B hB σ lo hi E hlh hhi hE hne w =>
             (hraw N B hB σ lo hi E hlh hhi hE hne w).2.2 }⟩

/-- **The level duals at every level** whose successor rank is admissible, from `NodeDuals k 1`
and the ladder through `R_t` (a premise: `Nonempty (Ladder k t)`), by the paired induction of
`jt:jones`.  `nodeDuals_of_levelDual` removes the ladder premise. -/
theorem nodeDuals_of_levelOne
    (h1 : 2 * 2 + k % 2 ≤ k → Nonempty (Ladder k 1) → Nonempty (NodeDuals k 1)) :
    ∀ t : ℕ, 1 ≤ t → 2 * (t + 1) + k % 2 ≤ k → Nonempty (Ladder k t) →
      Nonempty (NodeDuals k t) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h1
  | succ t ht ih =>
    intro hk ⟨L⟩
    obtain ⟨D⟩ := ih (by omega) ⟨ladderRestrict L (Nat.le_succ t)⟩
    obtain ⟨Sm⟩ := sourceSampler_of_nodeDuals ht D L
    obtain ⟨D', -⟩ := nonempty_nodeDuals_succ ht D Sm
    exact ⟨D'⟩

/-- **The rank-loss input** from the level-`0` step and `NodeDuals k 1`. -/
theorem rankLossInput_of_levelOne
    (h0 : 2 + k % 2 ≤ k → Nonempty (Ladder k 0) →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, HasDual (levelLoss k 0 n) (A * Real.sqrt n))
    (h1 : 2 * 2 + k % 2 ≤ k → Nonempty (Ladder k 1) → Nonempty (NodeDuals k 1)) :
    RankLossInput k :=
  rankLossInput_of_nodeDuals h0 (nodeDuals_of_levelOne h1)

/-- **`JonesSqrtBound`** from the level-`0` step and `NodeDuals k 1` at every strand count. -/
theorem jonesSqrtBound_of_levelOne
    (h0 : ∀ k : ℕ, 2 + k % 2 ≤ k → Nonempty (Ladder k 0) →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, HasDual (levelLoss k 0 n) (A * Real.sqrt n))
    (h1 : ∀ k : ℕ, 2 * 2 + k % 2 ≤ k → Nonempty (Ladder k 1) → Nonempty (NodeDuals k 1)) :
    BlockTriangular.JonesSqrtBound :=
  jonesSqrtBound_of_jonesRankLoss fun k => rankLossInput_of_levelOne (h0 k) (h1 k)


/-! ### From an unconditional level-one dual -/

/-- On the dense host at scale one, level-`0` rank loss (`rank < p_0 = k`) is the existence of
a level-one source: ranks keep the parity of `k + 2`, so `rank < k` means `rank ≤ k - 2`, and a
window of rank at most `p_1 = k - 2` contains a level-one event. -/
theorem levelLoss_zero_eq (hk : 2 + k % 2 ≤ k) {n : ℕ} (w : Fin n → Option (Fin (k + 1))) :
    levelLoss k 0 n w = decide (0 < sourceCount 1 (denseNode n) w) := by
  have ht : 2 * 1 + k % 2 ≤ k := by omega
  have := levelFact ht
  have : Fact (k - 2 * 1 < k + 2) := ⟨by omega⟩
  rw [sourceCount_dense (by decide : 1 ≤ 1) ht, Bool.eq_iff_iff]
  simp only [levelLoss, RankLayers.rankLoss, Nat.mul_zero, Nat.sub_zero, decide_eq_true_eq]
  have hp := (MonoidProduct.wordProd (Diagram.hookLetter (k + 2)) w).rank_mod_two
  rw [wordProd_eq_winProd] at hp ⊢
  have hc := RankFinder.rank_le_iff_contains (p := k - 2 * 1) (Diagram.hookLetter (k + 2))
    w ⟨0, n⟩
  constructor
  · intro h
    have hlow : (win w 0 n).rank ≤ k - 2 * 1 := by
      change (MonoidProduct.winProd (Diagram.hookLetter (k + 2)) w 0 n).rank ≤ _
      omega
    obtain ⟨a, b, hm, _, hb⟩ := hc.mp hlow
    exact eventCount_pos ((RankFinder.minimal_iff_rankMinimal _ w a b).mpr hm) hb
  · intro h
    obtain ⟨p, hm⟩ := Finset.card_pos.mp h
    obtain ⟨_, hmin⟩ := QuotientSearch.mem_minimalSet.mp hm
    have hlow := hc.mpr ⟨p.1.val, p.2.val,
      (RankFinder.minimal_iff_rankMinimal _ w _ _).mp hmin, Nat.zero_le _,
      by have := p.2.isLt; change p.2.val ≤ n; omega⟩
    change (MonoidProduct.winProd (Diagram.hookLetter (k + 2)) w 0 n).rank ≤ k - 2 * 1 at hlow
    omega

/-- **The level-`0` step from a level-one dual** (`ja:initial-quotient`): the level-one dual of
the dense host at scale one decides level-`0` rank loss with load `O(√n)`. -/
theorem levelZero_of_levelDual (D : NodeDuals k 1) (hk : 2 + k % 2 ≤ k) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, HasDual (levelLoss k 0 n) (A * Real.sqrt n) := by
  have hd : 0 ≤ D.C * ellog 1 ^ D.c :=
    mul_nonneg D.C_pos.le (pow_nonneg (zero_le_one.trans (one_le_ellog zero_le_one)) _)
  refine ⟨2 * (D.C * ellog 1 ^ D.c), by positivity, ?_⟩
  intro n
  have hP : pieceBase Nat.one_pos (oneMask n) 0 (n - 1) = denseBase n := by
    ext z
    simp [pieceBase_one (N := n) le_rfl, denseBase]
  let x := subHost Nat.one_pos (oneMask n) 0 (n - 1) (denseBase n)
  have hx : x = denseNode n := by
    unfold x subHost denseNode
    rw [hP]
  let H := hostDual (by decide : 1 ≤ 1) D Nat.one_pos (oneMask n) 0 (n - 1) (denseBase n)
    (Nat.zero_le _) le_rfl hP.symm.subset
  let F : BoolDual (fun w : Fin n → Option (Fin (k + 1)) => decide (0 < sourceCount 1 x w)) :=
    { dim := H.dim, vec := H.vec
      feasible := fun u v hu hv => H.feasible u v (by simpa using hu) (by simpa using hv) }
  have hf : levelLoss k 0 n =
      fun w : Fin n → Option (Fin (k + 1)) => decide (0 < sourceCount 1 x w) := by
    funext w
    rw [hx]
    exact levelLoss_zero_eq hk w
  rw [hf]
  apply F.hasDual (by positivity)
  intro w
  change H.load w ≤ _
  have hκ : ((pieceBase Nat.one_pos (oneMask n) 0 (n - 1)).card : ℝ) = (n - 1 : ℕ) := by
    rw [hP, denseBase, card_range]
  have hn : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hu := denseVolume_le 1 w
  norm_num at hu
  have hu' : sourceVolume 1 x w ≤ (n : ℝ) := by rw [hx]; linarith
  by_cases hz : sourceCount 1 x w = 0
  · have h := D.neg 1 (by decide) le_rfl n 1 Nat.one_pos (oneMask n) 0 (n - 1) (denseBase n)
        (Nat.zero_le _) le_rfl hP.symm.subset w hz
    simp only [Nat.cast_one, Real.one_rpow, mul_one, hκ] at h
    have hnon : 0 ≤ sourceVolume 1 x w := Nat.cast_nonneg _
    have hsqrt : Real.sqrt (((n - 1 : ℕ) : ℝ) + sourceVolume 1 x w) ≤ 2 * Real.sqrt n := by
      have hs := Real.sq_sqrt (show 0 ≤ ((n - 1 : ℕ) : ℝ) + sourceVolume 1 x w by positivity)
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg (n : ℝ),
        Real.sqrt_nonneg (((n - 1 : ℕ) : ℝ) + sourceVolume 1 x w)]
    refine h.trans ?_
    calc _ ≤ (D.C * ellog 1 ^ D.c) * (2 * Real.sqrt n) := mul_le_mul_of_nonneg_left hsqrt hd
         _ = _ := by ring
  · have hs : 0 < sourceCount 1 x w := Nat.pos_of_ne_zero hz
    have h := D.pos 1 (by decide) le_rfl n 1 Nat.one_pos (oneMask n) 0 (n - 1) (denseBase n)
        (Nat.zero_le _) le_rfl hP.symm.subset w hs
    simp only [Nat.cast_one, one_mul, hκ] at h
    have hr : 1 ≤ (sourceCount 1 x w : ℝ) ^ D.δ :=
      Real.one_le_rpow (by exact_mod_cast hs) D.δ_pos.le
    refine h.trans ?_
    calc _ ≤ (D.C * ellog 1 ^ D.c) * Real.sqrt ((n - 1 : ℕ) : ℝ) :=
            div_le_self (by positivity) hr
         _ ≤ (D.C * ellog 1 ^ D.c) * Real.sqrt n :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn) hd
         _ ≤ _ := by nlinarith [mul_nonneg hd (Real.sqrt_nonneg (n : ℝ))]

/-- **The rank-loss input from the level-one duals alone**: an unconditional level-one dual
also gives the level-`0` step (`levelZero_of_levelDual`). -/
theorem rankLossInput_of_levelDual (h1 : 2 + k % 2 ≤ k → Nonempty (NodeDuals k 1)) :
    RankLossInput k := by
  refine rankLossInput_of_levelOne (fun hk _ => ?_) (fun hk _ => h1 (by omega))
  obtain ⟨D⟩ := h1 hk
  exact levelZero_of_levelDual D hk

/-- **The level duals at every level** whose successor rank is admissible, from an
unconditional level-one dual: the ladders come from the rank-loss input. -/
theorem nodeDuals_of_levelDual (D : NodeDuals k 1) :
    ∀ t : ℕ, 1 ≤ t → 2 * (t + 1) + k % 2 ≤ k → Nonempty (NodeDuals k t) := fun t ht hk =>
  nodeDuals_of_levelOne (fun _ _ => ⟨D⟩) t ht hk
    (nonempty_ladder (rankLossInput_of_levelDual fun _ => ⟨D⟩) (by omega))

/-- **`JonesSqrtBound` from the level-one duals alone**, at every strand count. -/
theorem jonesSqrtBound_of_levelDual
    (h1 : ∀ k : ℕ, 2 + k % 2 ≤ k → Nonempty (NodeDuals k 1)) :
    BlockTriangular.JonesSqrtBound :=
  jonesSqrtBound_of_jonesRankLoss fun k => rankLossInput_of_levelDual (h1 k)

end MonoidProduct.Jones.SourceSampling
