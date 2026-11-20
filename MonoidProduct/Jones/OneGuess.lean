/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.SubFinder
import MonoidProduct.Jones.SourceLabels
import MonoidProduct.Jones.Lifting

/-!
# The source sampler: construction

`square-root-products-and-optimization.tex`, Lemmas `js:one-guess` and `js:sampler`, on the hosts
of the level duals: a sub-host `[lo, hi]` (`hi ≤ N - 1`) of the dense host thinned at block size
`B` by `σ`, with base `P = pieceBase hB σ lo hi` of `κ` addresses and eligible starts `E ⊆ P`.
Fix the level duals of `𝓘_t` (`NodeDuals k t`, `t ≥ 1`) and the product families of
`R_0, …, R_{t+1}` (`Ladder k (t + 1)`).

**One public volume allowance `W`** (`oneGuess`, `js:one-guess`):

* *Count-scale estimation* (`scale`).  Stage `i < M = ⌊log₂ κ⌋ + 14` draws a fresh mask `τ` of
  the whole thinned base `P_B` at block size `2^i` (`CompositeThinning`: the thinned sub-host is
  the sub-host at block size `B 2^i`), answers NO without queries when the thinned sub-host has
  an empty base (`stageTrial`), and otherwise runs the descending cascade of native threshold
  detectors built from the level-`t` dual of the thinned sub-host, with negative allowance
  `W_i = C_F (κ + W) / 2^i` and errors `(1/2)^e / (R + 1)`, `(1/2)^e ≤ 2^{-6} / B`
  (`js:count-detector`).  The first NO stops.
* *EMPTY*: a NO at block size one.
* *Fresh isolation* after a stop at `2^i`, `0 < i < M` (`isolation`): a fresh mask at block size
  `B' = 128 · 2^i` and allowance `W' = C_F (κ + W) / B'`; if the thinned base is empty, or the
  thinned base of `[lo, hi]` has more than `W'` addresses, FAIL.  Otherwise run the capped
  eligible finder of the thinned sub-host (`subFinder`, error `1/4`).  A returned hull `[a, a']`
  inside the host with `a' - a ≤ m = ⌊W'⌋` is followed by the successor search
  (`succSearch`: the first minimal `I_{p_t}` window of `[a + 1, min(hi, a + m) + 1)`, the
  capped start-plus-one window).  A successor `[c, c']` gives the pair label with its bridge,
  decided by the first-window search of `R_{t+1}` on `[a, c' + 1)` (`bridgeTest`); no successor
  with `hi ≤ a + m` gives END `[a, a']`; anything else is FAIL.

**The sampler** (`sampler`, `js:sampler`): with probability `B^{-α} / 2` the one-allowance
sampler on the dense base of the physical gap addresses (`[lo, hi]` at scale one,
`oneMask`), with the same eligible subset and allowance `((t + 1)(t + 2) + 1) L`; otherwise the
one-allowance sampler with allowance `W_j = 2^j κ`,
`j < J = ⌊log₂ B⌋ + ⌊log₂ ((t + 1)(t + 2))⌋ + 4`, chosen with probability proportional to
`2^{-j/4}` (`SamplerBudget.guessWeight`).

`sourcePrep`: the sampler with the labels and validity duals of `SourceLabels`, a
`Lifting.SourcePrep` of the host.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.SourceSampling

open Finset QuantumQueryComplexity MonoidProduct.M2 MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.Infix.CappedQueryStopped
open Continuation SourceDetector ThresholdDetector SamplerBudget ScaleEstimation SourceIsolation
open DenseHost EligibleFinding RecordRecovery Lifting Transfer
open scoped BigOperators

variable {k t : ℕ}

/-! ### Constants -/

/-- The volume factor `C_F`. -/
noncomputable def volFactor : ℝ := 2 ^ 24

/-- The isolation block factor: isolation after a stop at `2^i` thins at `128 · 2^i`. -/
def isoFactor : ℕ := 128

/-- The isolation block size is positive. -/
theorem isoBlock_pos (i : ℕ) : 0 < isoFactor * 2 ^ i := by
  unfold isoFactor
  positivity

/-- The detector error exponent at scale `B`: `(1/2)^e ≤ 2^{-6} / B`. -/
def errExpAt (B : ℕ) : ℕ := Nat.log 2 B + 7

/-- The number of scale stages on a base of `κ` addresses. -/
def stagesAt (κ : ℕ) : ℕ := Nat.log 2 κ + 14

/-- The number of detector thresholds `2^h`, `h < ⌊log₂ κ⌋ + 1`. -/
def thresholdsAt (κ : ℕ) : ℕ := Nat.log 2 κ + 1

/-- `C_F (κ + W)`. -/
noncomputable def allowance (κ W : ℕ) : ℝ := volFactor * ((κ : ℝ) + W)

/-- The negative allowance `W_i = C_F (κ + W) / 2^i` of the detectors at stage `i`. -/
noncomputable def stageAllow (κ W i : ℕ) : ℝ := allowance κ W / 2 ^ i

/-- The isolation allowance `W' = C_F (κ + W) / (128 · 2^i)` after a stop at `2^i`. -/
noncomputable def isoAllow (κ W i : ℕ) : ℝ := allowance κ W / (isoFactor * 2 ^ i)

/-- The stage allowances are nonnegative. -/
theorem stageAllow_nonneg (κ W i : ℕ) : 0 ≤ stageAllow κ W i := by
  unfold stageAllow allowance volFactor
  positivity

/-- The detector errors at scale `B`: `(1/2)^e ≤ 1 / (64 B)`. -/
theorem errExpAt_le {B : ℕ} (hB : 0 < B) : (1 / 2 : ℝ) ^ errExpAt B ≤ 1 / (64 * B) := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) B
  have hB' : (B : ℝ) < 2 ^ (Nat.log 2 B + 1) := by exact_mod_cast h
  have hpos : (0 : ℝ) < B := by exact_mod_cast hB
  unfold errExpAt
  rw [show Nat.log 2 B + 7 = (Nat.log 2 B + 1) + 6 by ring, pow_add, one_div_pow, one_div_pow,
    ← one_div_mul_one_div, mul_comm]
  have h64 : (1 : ℝ) / 2 ^ 6 = 1 / 64 := by norm_num
  rw [h64]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact one_div_le_one_div_of_le hpos hB'.le

/-- The search depth of the successor and bridge searches. -/
def searchDepth : ℕ := 1

/-- The error of the isolated finder. -/
noncomputable def finderErr : ℝ := 1 / 4

/-- The size `κ` of the base of a sub-host. -/
noncomputable abbrev baseCard {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ) :
    ℕ :=
  (pieceBase hB σ lo hi).card

/-! ### The count-scale detectors -/

section Detectors

variable (D : NodeDuals k t)

/-- The base size, at least one. -/
noncomputable def kappa {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ) : ℝ :=
  max ((pieceBase hB σ lo hi).card : ℝ) 1

/-- The negative load factor `C' B^θ (1 + log (B + 2))^c`, `C' = max C 1`. -/
noncomputable def negFactor (B : ℕ) : ℝ := max D.C 1 * (B : ℝ) ^ D.θ * ellog B ^ D.c

/-- The positive load factor `C' (1 + log (B + 2))^c √(B κ)`. -/
noncomputable def posFactor {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ) : ℝ :=
  max D.C 1 * ellog B ^ D.c * Real.sqrt (B * kappa hB σ lo hi)

/-- The count saving used by the detectors, `min (δ, 1/2)`. -/
noncomputable def saving : ℝ := min D.δ (1 / 2)

/-- The level-`t` dual of a sub-host gives native dyadic detectors with the loads of
`js:invariant`. -/
theorem detectors_exist (ht1 : 1 ≤ t) {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (W' : ℝ) (hW' : 0 ≤ W') (e : ℕ) :
    Nonempty (DyadicDetectors (sourceCount (k := k) (N := N) t (subHost hB σ lo hi E))
      (sourceVolume t (subHost hB σ lo hi E)) (negFactor D B) (posFactor D hB σ lo hi)
      (kappa hB σ lo hi) (saving D) W' e 1) := by
  have hC1 : D.C ≤ max D.C 1 := le_max_left _ _
  have hC0 : 0 < max D.C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hκ1 : (1 : ℝ) ≤ kappa hB σ lo hi := le_max_right _ _
  have hκ : ((pieceBase hB σ lo hi).card : ℝ) ≤ kappa hB σ lo hi := le_max_left _ _
  have hell : 0 < ellog (B : ℝ) ^ D.c :=
    pow_pos (lt_of_lt_of_le one_pos (one_le_ellog (Nat.cast_nonneg B))) _
  refine exists_dyadicDetectors (D.dual t ht1 le_rfl N B hB σ lo hi E hlh hhi hE) _ ?_ ?_
    (by linarith) hW' (le_min D.δ_pos.le (by norm_num)) ?_ ?_ e 1
  · unfold negFactor
    have := Real.rpow_pos_of_pos hB0 D.θ
    positivity
  · unfold posFactor
    have : 0 < (B : ℝ) * kappa hB σ lo hi := by positivity
    have := Real.sqrt_pos.mpr this
    positivity
  · intro x hx
    refine (D.neg t ht1 le_rfl N B hB σ lo hi E hlh hhi hE x hx).trans ?_
    unfold negFactor
    have hU : (0 : ℝ) ≤ sourceVolume t (subHost hB σ lo hi E) x := by
      unfold sourceVolume
      positivity
    have hθ := Real.rpow_pos_of_pos hB0 D.θ
    gcongr
  · intro x hx
    refine (D.pos t ht1 le_rfl N B hB σ lo hi E hlh hhi hE x hx).trans ?_
    unfold posFactor
    have hr : (1 : ℝ) ≤ sourceCount t (subHost hB σ lo hi E) x := by exact_mod_cast hx
    have hp0 : 0 < (sourceCount t (subHost hB σ lo hi E) x : ℝ) ^ min D.δ (1 / 2) :=
      Real.rpow_pos_of_pos (by linarith) _
    calc D.C * ellog (B : ℝ) ^ D.c * Real.sqrt (B * (pieceBase hB σ lo hi).card) /
          (sourceCount t (subHost hB σ lo hi E) x : ℝ) ^ D.δ
        ≤ max D.C 1 * ellog (B : ℝ) ^ D.c * Real.sqrt (B * kappa hB σ lo hi) /
          (sourceCount t (subHost hB σ lo hi E) x : ℝ) ^ D.δ := by
          gcongr
      _ ≤ max D.C 1 * ellog (B : ℝ) ^ D.c * Real.sqrt (B * kappa hB σ lo hi) /
          (sourceCount t (subHost hB σ lo hi E) x : ℝ) ^ min D.δ (1 / 2) := by
          gcongr
          exact min_le_left _ _

/-- The native threshold detectors of stage `i` after the mask `τ`. -/
noncomputable def detectors (ht1 : 1 ≤ t) {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (W i : ℕ) (τ : Mask (fullBase N hB σ) (2 ^ i)) :
    DyadicDetectors
      (sourceCount (k := k) (N := N) t (thinHost hB σ lo hi E (Nat.two_pow_pos i) τ))
      (sourceVolume t (thinHost hB σ lo hi E (Nat.two_pow_pos i) τ)) (negFactor D (B * 2 ^ i))
      (posFactor D (Nat.mul_pos hB (Nat.two_pow_pos i)) (compMask hB σ (Nat.two_pow_pos i) τ)
        lo hi)
      (kappa (Nat.mul_pos hB (Nat.two_pow_pos i)) (compMask hB σ (Nat.two_pow_pos i) τ) lo hi)
      (saving D) (stageAllow (baseCard hB σ lo hi) W i) (errExpAt B) 1 :=
  Classical.choice (detectors_exist D ht1 (Nat.mul_pos hB (Nat.two_pow_pos i))
    (compMask hB σ (Nat.two_pow_pos i) τ) lo hi _ hlh hhi
    (thinHost_eligible_subset hB σ (Nat.two_pow_pos i) τ hE) _ (stageAllow_nonneg _ _ _) _)

/-- The source count of the thinned sub-host is the number of selected sources. -/
theorem sourceCount_thinHost {N B B₀ : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ)
    (E : Finset ℕ) (hB₀ : 0 < B₀) (τ : Mask (fullBase N hB σ) B₀)
    (w : Fin N → Option (Fin (k + 1))) :
    sourceCount t (thinHost hB σ lo hi E hB₀ τ) w =
      (selectedSources ((subHost hB σ lo hi E).sources w t) hB₀ τ).card := by
  unfold sourceCount
  rw [thinHost_sources]

/-- **The detector of stage `i`** at threshold `2^h` after the mask `τ`: NO without queries
when the thinned sub-host has an empty base, otherwise the native detector. -/
noncomputable def stageTrial (ht1 : 1 ≤ t) {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (W i : ℕ) (τ : Mask (fullBase N hB σ) (2 ^ i)) (h : ℕ) :
    Preparation (Fin N) (Option (Fin (k + 1))) (Option Unit) :=
  if (pieceBase (Nat.mul_pos hB (Nat.two_pow_pos i)) (compMask hB σ (Nat.two_pow_pos i) τ)
      lo hi).Nonempty then
    Preparation.ofTrial ((detectors D ht1 hB σ lo hi E hlh hhi hE W i τ).trial h)
  else Preparation.pure none

/-- The stage detector costs at most the query budget of the native detector. -/
theorem stageTrial_cost_le (ht1 : 1 ≤ t) {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (W i : ℕ) (τ : Mask (fullBase N hB σ) (2 ^ i)) (h : ℕ)
    (w : Fin N → Option (Fin (k + 1))) :
    (stageTrial D ht1 hB σ lo hi E hlh hhi hE W i τ h).cost w ≤
      (((detectors D ht1 hB σ lo hi E hlh hhi hE W i τ).trial h).q : ℝ) := by
  unfold stageTrial
  split_ifs
  · exact le_rfl
  · exact Nat.cast_nonneg _

/-- False NO of the stage detectors: with at least `2^h` selected sources, the detector at
threshold `2^h` says NO with probability at most `(1/2)^e / (2^h + 1)`. -/
theorem detectors_false_no (ht1 : 1 ≤ t) {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (W i : ℕ) (τ : Mask (fullBase N hB σ) (2 ^ i))
    (w : Fin N → Option (Fin (k + 1))) (h : ℕ)
    (hh : 2 ^ h ≤ (selectedSources ((subHost hB σ lo hi E).sources w t)
      (Nat.two_pow_pos i) τ).card) :
    (stageTrial D ht1 hB σ lo hi E hlh hhi hE W i τ h).prob w
        none ≤ (1 / 2 : ℝ) ^ errExpAt B / ((2 : ℝ) ^ h + 1) ^ 1 := by
  have hne : (pieceBase (Nat.mul_pos hB (Nat.two_pow_pos i))
      (compMask hB σ (Nat.two_pow_pos i) τ) lo hi).Nonempty := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.two_pow_pos h) hh)
    rw [← thinHost_sources] at he
    exact ⟨e.start, thinHost_eligible_subset hB σ (Nat.two_pow_pos i) τ hE
      (Finset.mem_filter.mp he).2⟩
  unfold stageTrial
  rw [ite_eq_left_iff.mpr (fun h => absurd hne h), Preparation.ofTrial_prob]
  have := (detectors D ht1 hB σ lo hi E hlh hhi hE W i τ).positive h w
    (by rw [sourceCount_thinHost]; exact hh)
  simpa [eligibleTargetError] using this

/-- False YES of the stage detectors: with no selected source and thinned volume at most `W_i`,
every detector says YES with probability at most `(1/2)^e / (2^h + 1)`. -/
theorem detectors_false_yes (ht1 : 1 ≤ t) {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (W i : ℕ) (τ : Mask (fullBase N hB σ) (2 ^ i))
    (w : Fin N → Option (Fin (k + 1))) (h : ℕ)
    (h0 : (selectedSources ((subHost hB σ lo hi E).sources w t)
      (Nat.two_pow_pos i) τ).card = 0)
    (hU : sourceVolume t (thinHost hB σ lo hi E (Nat.two_pow_pos i) τ) w ≤
      stageAllow (baseCard hB σ lo hi) W i) :
    (stageTrial D ht1 hB σ lo hi E hlh hhi hE W i τ h).prob w
        (some ()) ≤ (1 / 2 : ℝ) ^ errExpAt B / ((2 : ℝ) ^ h + 1) ^ 1 := by
  unfold stageTrial
  split_ifs
  · rw [Preparation.ofTrial_prob]
    have := (detectors D ht1 hB σ lo hi E hlh hhi hE W i τ).negative h w
      (by rw [sourceCount_thinHost]; exact h0) hU
    simpa [eligibleTargetError] using this
  · rw [Preparation.pure_prob]
    simp only [reduceCtorEq, ↓reduceIte]
    positivity

/-- **Count-scale estimation** (`js:early-stop`): stages at block sizes `2^i`, `i < M`. -/
noncomputable def scale (ht1 : 1 ≤ t) {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (W : ℕ) :
    Preparation (Fin N) (Option (Fin (k + 1))) (Fin (stagesAt (baseCard hB σ lo hi) + 1)) :=
  scaleEstimator (fullBase N hB σ) (stagesAt (baseCard hB σ lo hi))
    (thresholdsAt (baseCard hB σ lo hi))
    (fun i τ h => stageTrial D ht1 hB σ lo hi E hlh hhi hE W i.val τ h)

end Detectors

/-! ### Fresh isolation and the labels -/

section Isolation

variable (D : NodeDuals k t) (L : Ladder k (t + 1))

/-- **The successor search**: the first minimal `I_{p_t}` window of the capped start-plus-one
window `[a + 1, min (hi, a + m) + 1)`, as a position pair. -/
noncomputable def succSearch {N : ℕ} (hi a m : ℕ) :
    Preparation (Fin N) (Option (Fin (k + 1))) (Option (Fin N × Fin N)) :=
  haveI := levelFact (k := k) (t := t) (by have := L.levelOK; omega)
  if h : hi < N then
    (QuotientSearch.findFirst (L.blocks t (Nat.le_succ t)) ⟨a + 1, min (hi + 1) (a + m + 1)⟩
      (by change min (hi + 1) (a + m + 1) ≤ N; omega) searchDepth).relabel
      fun o => o.bind fun p => hullPair N ⟨p.1.val, p.2.val - 1⟩
  else Preparation.pure none

/-- **The bridge test**: whether the window `[a, c' + 1)` contains a minimal `I_{p_{t+1}}`
window, i.e. has rank at most `p_{t+1}`. -/
noncomputable def bridgeTest {N : ℕ} (a : ℕ) (f : Fin N × Fin N) :
    Preparation (Fin N) (Option (Fin (k + 1))) Bool :=
  haveI := levelFact (k := k) (t := t + 1) L.levelOK
  (QuotientSearch.findFirst (L.blocks (t + 1) le_rfl) ⟨a, f.2.val + 1⟩
    (by change f.2.val + 1 ≤ N; omega) searchDepth).relabel Option.isSome

/-- **The label of a found source** `[a, a']` on `[lo, hi]` with span cap `m`: the pair with its
successor and bridge, or END, or FAIL. -/
noncomputable def labelOf {N : ℕ} (lo hi m : ℕ) :
    Option (Fin N × Fin N) → Preparation (Fin N) (Option (Fin (k + 1))) (SLabel N)
  | none => Preparation.pure none
  | some e =>
    if lo ≤ e.1.val ∧ e.1.val ≤ e.2.val ∧ e.2.val ≤ hi ∧ e.2.val - e.1.val ≤ m then
      (succSearch L hi e.1.val m).bind fun o => match o with
        | some f => (bridgeTest L e.1.val f).relabel fun b => some (Sum.inr (Sum.inl (b, e, f)))
        | none =>
          if hi ≤ e.1.val + m then Preparation.pure (some (Sum.inr (Sum.inr e)))
          else Preparation.pure none
    else Preparation.pure none

/-- **Isolation after the mask `τ`** at block size `128 · 2^i`. -/
noncomputable def isoBranch {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ)
    (E : Finset ℕ) (W i : ℕ) (τ : Mask (fullBase N hB σ) (isoFactor * 2 ^ i)) :
    Preparation (Fin N) (Option (Fin (k + 1))) (SLabel N) :=
  if 1 ≤ (pieceBase (Nat.mul_pos hB (isoBlock_pos i)) (compMask hB σ (isoBlock_pos i) τ)
        lo hi).card ∧
      ((pieceBase (Nat.mul_pos hB (isoBlock_pos i)) (compMask hB σ (isoBlock_pos i) τ)
        lo (hi + 1)).card : ℝ) ≤ isoAllow (baseCard hB σ lo hi) W i then
    (subFinder D (ladderRestrict L (Nat.le_succ t)) finderErr (Nat.mul_pos hB (isoBlock_pos i))
        (compMask hB σ (isoBlock_pos i) τ) (isoAllow (baseCard hB σ lo hi) W i) lo hi
        (E ∩ selectedCarrier (fullBase N hB σ) (isoBlock_pos i) τ)).bind
      (labelOf L lo hi ⌊isoAllow (baseCard hB σ lo hi) W i⌋₊)
  else Preparation.pure none

/-- **Fresh isolation** after a stop at scale `2^i`. -/
noncomputable def isolation {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ)
    (E : Finset ℕ) (W i : ℕ) : Preparation (Fin N) (Option (Fin (k + 1))) (SLabel N) :=
  afterMask (fullBase N hB σ) (isoBlock_pos i) (isoBranch D L hB σ lo hi E W i)

/-- The branch after the scale label: EMPTY, isolation, or FAIL. -/
noncomputable def branch {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ)
    (E : Finset ℕ) (W : ℕ) (i : Fin (stagesAt (baseCard hB σ lo hi) + 1)) :
    Preparation (Fin N) (Option (Fin (k + 1))) (SLabel N) :=
  if i.val = 0 then Preparation.pure emptyLabel
  else if i.val < stagesAt (baseCard hB σ lo hi) then isolation D L hB σ lo hi E W i.val
  else Preparation.pure none

/-- **The one-allowance sampler** (`js:one-guess`) at allowance `W`. -/
noncomputable def oneGuess (ht1 : 1 ≤ t) {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (W : ℕ) :
    Preparation (Fin N) (Option (Fin (k + 1))) (SLabel N) :=
  (scale D ht1 hB σ lo hi E hlh hhi hE W).bind (branch D L hB σ lo hi E W)

end Isolation

/-! ### The mixture over allowances -/

/-- The number of allowance guesses `J`: `2^{J-1} κ` exceeds every `U_{t+1}`. -/
def guessCount (t B : ℕ) : ℕ := Nat.log 2 B + Nat.log 2 ((t + 1) * (t + 2)) + 4

/-- There is at least one guess. -/
theorem guessCount_pos (t B : ℕ) : 0 < guessCount t B := by
  unfold guessCount
  omega

/-- The allowance of the dense branch, `((t + 1)(t + 2) + 1) L`: at least `L` and every
`U_{t+1}`. -/
def denseAllow (t L : ℕ) : ℕ := ((t + 1) * (t + 2) + 1) * L

/-- The probability `B^{-α} / 2` of the dense branch. -/
noncomputable def denseWeight (θ : ℝ) (B : ℕ) : ℝ := (B : ℝ) ^ (-alpha θ) / 2

/-- The branch probabilities: `none` is the dense branch, `some j` the allowance `2^j κ`. -/
noncomputable def branchWeight (θ : ℝ) (B J : ℕ) : Option (Fin J) → ℝ
  | none => denseWeight θ B
  | some j => (1 - denseWeight θ B) * guessWeight J j.val

/-- The branch probabilities are nonnegative. -/
theorem branchWeight_nonneg {θ : ℝ} (hθ : θ < 1 / 2) {B : ℕ} (hB : 0 < B) (J : ℕ)
    (o : Option (Fin J)) : 0 ≤ branchWeight θ B J o := by
  have hle : denseWeight θ B ≤ 1 := by
    have h1 : (B : ℝ) ^ (-alpha θ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hB)
        (by linarith [alpha_pos hθ])
    unfold denseWeight
    linarith
  rcases o with _ | j
  · change 0 ≤ (B : ℝ) ^ (-alpha θ) / 2
    positivity
  · exact mul_nonneg (by linarith) (guessWeight_nonneg J j.val)

/-- The branch probabilities sum to one. -/
theorem branchWeight_sum (θ : ℝ) (B : ℕ) {J : ℕ} (hJ : 0 < J) :
    ∑ o, branchWeight θ B J o = 1 := by
  rw [Fintype.sum_option]
  change denseWeight θ B + ∑ j : Fin J, (1 - denseWeight θ B) * guessWeight J j.val = 1
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => guessWeight J j) J,
    sum_guessWeight hJ]
  ring

/-- The zero-query choice of the branch. -/
noncomputable def branchSeed {N : ℕ} {θ : ℝ} (hθ : θ < 1 / 2) {B : ℕ} (hB : 0 < B) (J : ℕ)
    (hJ : 0 < J) : Preparation (Fin N) (Option (Fin (k + 1))) (Option (Fin J)) :=
  Preparation.classicalSeed (branchWeight θ B J) (branchWeight_nonneg hθ hB J)
    (branchWeight_sum θ B hJ)

section Sampler

variable (D : NodeDuals k t) (L : Ladder k (t + 1))

/-- **The source sampler** (`js:sampler`) on the host. -/
noncomputable def sampler (ht1 : 1 ≤ t) {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) : Preparation (Fin N) (Option (Fin (k + 1))) (SLabel N) :=
  (branchSeed (k := k) D.θ_lt hB (guessCount t B) (guessCount_pos t B)).bind fun j =>
    match j with
    | none => oneGuess D L ht1 Nat.one_pos (oneMask N) lo hi E hlh hhi
        (hE.trans (pieceBase_subset_one hB σ hhi)) (denseAllow t (hi - lo))
    | some j => oneGuess D L ht1 hB σ lo hi E hlh hhi hE (2 ^ j.val * baseCard hB σ lo hi)

/-- **The source sampler with its labels and validity duals.** -/
noncomputable def sourcePrep (ht1 : 1 ≤ t) {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) : SourcePrep k t N (subHost hB σ lo hi E) where
  O := SLabel N
  P := sampler D L ht1 hB σ lo hi E hlh hhi hE
  valid := svalid t (subHost hB σ lo hi E)
  kind := slabelKind
  vload := svload ht1 D L hB σ lo hi E hlh hhi hE
  validDual := svalidDual ht1 D L hB σ lo hi E hlh hhi hE
  validDual_load := svalidDual_load ht1 D L hB σ lo hi E hlh hhi hE
  sound o w h := svalid_sound L.levelOK _ o w h

end Sampler

end MonoidProduct.Jones.SourceSampling
