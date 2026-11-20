/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.OneGuess

/-!
# Count-scale estimation of the source sampler: the good stopping window and EMPTY

`square-root-products-and-optimization.tex`, proof of `js:one-guess` ("For correctness of the
estimated scale, now suppose `U ≤ W`", and EMPTY), on a sub-host of a thinned dense host with
`s` eligible level-`t` sources and outgoing volume `U_{t+1} ≤ W`.

* `goodScale s = ⌊log₂ (s / 64)⌋ + 1`: for stops at `i ∈ [r, r + 12)`, `r = goodScale s`, the
  isolation block size `128 · 2^i` lies between `2 s` and `2^19 s` (`goodScale_lt`,
  `goodScale_le`), and `r + 12 ≤ M` (`goodScale_add_le`, as `s ≤ κ`).
* `scale_window_ge`: on an input with `s ≥ 1` and `U_{t+1} ≤ W`, the stopping scale lies in
  `[r, r + 12)` with probability at least `1/2`.  Early NO answers are bounded by
  `js:early-stop` (at block size one every source is selected); at a late stage the
  probability of YES is at most `s / 2^i + U_t / (C_F (κ + W)) + 2 (1/2)^e`, by Markov's
  inequality on the thinned volume (`ScaleEstimation.scaleEstimator_late_le`), and `U_t ≤ W`.
* `scale_zero_ge`, `oneGuess_empty_mass`: on an input with no eligible source and `U_{t+1} ≤ W`,
  the first stage says NO, hence the sampler returns EMPTY, with probability at least `1/2`: its
  detectors are promised (`U_t ≤ W ≤ C_F (κ + W)`).
-/

set_option linter.unusedSectionVars false

namespace MonoidProduct.Jones.SourceSampling

open Finset QuantumQueryComplexity MonoidProduct.M2 MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.Infix.CappedQueryStopped
open Continuation SourceDetector ThresholdDetector SamplerBudget ScaleEstimation SourceIsolation
open DenseHost EligibleFinding RecordRecovery Lifting Transfer
open scoped BigOperators

variable {k t : ℕ}

/-- The start `r = ⌊log₂ (s / 64)⌋ + 1` of the good stopping window. -/
def goodScale (s : ℕ) : ℕ := Nat.log 2 (s / 64) + 1

/-- `s < 64 · 2^r`. -/
theorem goodScale_lt (s : ℕ) : s < 64 * 2 ^ goodScale s := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (s / 64)
  rw [Nat.succ_eq_add_one] at h
  unfold goodScale
  omega

/-- `32 · 2^r ≤ s + 64`. -/
theorem goodScale_le (s : ℕ) : 32 * 2 ^ goodScale s ≤ s + 64 := by
  unfold goodScale
  rcases Nat.eq_zero_or_pos (s / 64) with h | h
  · rw [h]
    simp
  · have := Nat.pow_log_le_self 2 h.ne'
    rw [pow_succ]
    omega

/-- The good window fits below the last stage. -/
theorem goodScale_add_le {s κ : ℕ} (h : s ≤ κ) : goodScale s + 12 ≤ stagesAt κ := by
  unfold goodScale stagesAt
  have := Nat.log_mono_right (b := 2) (show s / 64 ≤ κ by omega)
  omega

/-! ### Generic estimates -/

section Generic

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

/-- At block size one every source is selected, so on an input with `s ≥ 1` sources a stage
says NO with probability at most `2^a η / (s + 1)^a`. -/
private theorem og_stage_one_prob_none_le (P : Finset ℕ) (M : ℕ)
    (D : Mask P (2 ^ 0) → ℕ → Preparation I S (Option Unit)) (x : I → S)
    (R : Finset Hull) (hRP : ∀ e ∈ R, e.start ∈ P)
    (hR : 1 ≤ R.card) (hM : R.card < 2 ^ M) {η : ℝ} (hη : 0 ≤ η) (a : ℕ)
    (herr : ∀ σ, ∀ h < M, 2 ^ h ≤ (selectedSources R (Nat.two_pow_pos 0) σ).card →
      (D σ h).prob x none ≤ η / ((2 : ℝ) ^ h + 1) ^ a) :
    (stage P (Nat.two_pow_pos 0) M D).prob x none ≤ 2 ^ a * η / ((R.card : ℝ) + 1) ^ a := by
  rw [stage, afterMask_prob]
  calc
    _ ≤ stratifiedAverage (fun _ : Mask P (2 ^ 0) => 2 ^ a * η / ((R.card : ℝ) + 1) ^ a) :=
      stratifiedAverage_mono (fun σ => by
        have hsel : selectedSources R (Nat.two_pow_pos 0) σ = R := selectedSources_one P R hRP σ
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
        have hne : selectedCarrier P (Nat.two_pow_pos 0) σ ≠ ∅ := by
          have hm : e ∈ selectedSources R (Nat.two_pow_pos 0) σ := by rw [hsel]; exact he
          exact Finset.nonempty_iff_ne_empty.mp ⟨e.start, (Finset.mem_filter.mp hm).2⟩
        rw [guardedFinder, ite_eq_right hne]
        exact ThresholdCascade.cascade_false_no M (D σ) x hR hM hη a
          (fun h hh h2 => herr σ h hh (by rw [hsel]; exact h2)))
    _ = _ := stratifiedAverage_const (Nat.two_pow_pos 0) _

/-- The premature bound of a stage with `μ = s / 2^j` and error `η ≤ 1/64` is at most
`9 · 2^j / s`. -/
private theorem og_premature_le (m : ℕ) (hm : 1 ≤ m) (j : ℕ) {η : ℝ} (hη : η ≤ 1 / 64) :
    Real.exp (-(((m : ℝ) / 2 ^ j) / 8)) + 4 ^ 1 * η / ((m : ℝ) / 2 ^ j) ^ 1 ≤
      9 * 2 ^ j / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hy : (0 : ℝ) < (m : ℝ) / 2 ^ j := by positivity
  have h1 : Real.exp (-(((m : ℝ) / 2 ^ j) / 8)) ≤ 8 / ((m : ℝ) / 2 ^ j) := by
    simpa using exp_neg_div_eight_le hy 1
  have h2 : (8 : ℝ) / ((m : ℝ) / 2 ^ j) = 8 * 2 ^ j / m := by
    field_simp
  have h3 : 4 ^ 1 * η / ((m : ℝ) / 2 ^ j) ^ 1 = 4 * η * 2 ^ j / m := by
    field_simp
  have h4 : 4 * η * 2 ^ j / m ≤ 2 ^ j / m := by
    apply div_le_div_of_nonneg_right _ hm'.le
    have : (0 : ℝ) < 2 ^ j := by positivity
    nlinarith
  have h5 : (9 : ℝ) * 2 ^ j / m = 8 * 2 ^ j / m + 2 ^ j / m := by ring
  rw [h3, h5]
  rw [h2] at h1
  linarith

/-- The early-stop bounds summed over `j < r`. -/
private theorem og_early_sum_le {m : ℕ} (r : ℕ) (hr : 1 ≤ r) :
    ∑ j ∈ Finset.range r, (if j = 0 then (1 / 32 : ℝ) else 9 * 2 ^ j / m) ≤
      1 / 32 + 9 * (2 ^ r - 2) / m := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_range_succ, ite_eq_right (by omega)]
    have he : (1 / 32 : ℝ) + 9 * (2 ^ (n + 1) - 2) / m =
        1 / 32 + 9 * (2 ^ n - 2) / m + 9 * 2 ^ n / m := by
      rw [pow_succ]
      ring
    rw [he]
    linarith

end Generic

/-! ### The host -/

/-- The sources of the sub-host start in its eligible set. -/
private theorem og_start_mem {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ)
    (E : Finset ℕ) (w : Fin N → Option (Fin (k + 1))) :
    ∀ e ∈ (subHost hB σ lo hi E).sources w t, e.start ∈ E :=
  fun _ he => (Finset.mem_filter.mp he).2

/-- The sources of the sub-host start in the thinned base. -/
private theorem og_start_mem_full {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (lo hi : ℕ) (E : Finset ℕ) (hE : E ⊆ pieceBase hB σ lo hi)
    (w : Fin N → Option (Fin (k + 1))) :
    ∀ e ∈ (subHost hB σ lo hi E).sources w t, e.start ∈ fullBase N hB σ :=
  fun e he => pieceBase_subset hB σ lo hi (hE (og_start_mem hB σ lo hi E w e he))

/-- There are at most `κ` eligible sources: their starts are distinct addresses of the base. -/
private theorem og_count_le {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ)
    (E : Finset ℕ) (hE : E ⊆ pieceBase hB σ lo hi) (w : Fin N → Option (Fin (k + 1))) :
    sourceCount t (subHost hB σ lo hi E) w ≤ baseCard hB σ lo hi := by
  unfold sourceCount baseCard
  refine Finset.card_le_card_of_injOn (fun e => e.start)
    (fun e he => hE (og_start_mem hB σ lo hi E w e he)) ?_
  intro e he f hf h
  exact sources_start_inj w t _ e he f hf h

/-- The detector errors are at most `1/64`. -/
private theorem og_err_le {B : ℕ} (hB : 0 < B) : (1 / 2 : ℝ) ^ errExpAt B ≤ 1 / 64 := by
  refine (errExpAt_le hB).trans ?_
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The stages of the count-scale estimation. -/
private theorem og_scale_eq (ht1 : 1 ≤ t) (D : NodeDuals k t) {N B : ℕ} (hB : 0 < B)
    (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (W : ℕ) :
    scale D ht1 hB σ lo hi E hlh hhi hE W =
      scaleEstimator (fullBase N hB σ) (stagesAt (baseCard hB σ lo hi))
        (thresholdsAt (baseCard hB σ lo hi))
        (fun i τ h => Preparation.ofTrial
          ((detectors D ht1 hB σ lo hi E hlh hhi hE W i.val τ).trial h)) := rfl

/-- **The stopping scale lies in the good window** with probability at least `1/2`. -/
theorem scale_window_ge (ht1 : 1 ≤ t) (D : NodeDuals k t) {N B : ℕ} (hB : 0 < B)
    (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (W : ℕ) (w : Fin N → Option (Fin (k + 1)))
    (hU : sourceVolume (t + 1) (subHost hB σ lo hi E) w ≤ W)
    (hs : 1 ≤ sourceCount t (subHost hB σ lo hi E) w) :
    1 / 2 ≤ prepEventMass (scale D ht1 hB σ lo hi E hlh hhi hE W) w
      (fun i => goodScale (sourceCount t (subHost hB σ lo hi E) w) ≤ i.val ∧
        i.val < goodScale (sourceCount t (subHost hB σ lo hi E) w) + 12) := by
  have hsκ := og_count_le (t := t) hB σ lo hi E hE w
  have hRP := og_start_mem_full (t := t) hB σ lo hi E hE w
  have hinj := sources_start_inj w t (subHost hB σ lo hi E)
  have hEfull : E ⊆ fullBase N hB σ := hE.trans (pieceBase_subset hB σ lo hi)
  set R := (subHost hB σ lo hi E).sources w t with hRdef
  set m := sourceCount t (subHost hB σ lo hi E) w with hmdef
  have hmR : R.card = m := rfl
  set r := goodScale m with hr
  set κ := baseCard hB σ lo hi with hκ
  set η : ℝ := (1 / 2 : ℝ) ^ errExpAt B with hηdef
  have hthr : R.card < 2 ^ thresholdsAt κ := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) κ
    rw [Nat.succ_eq_add_one] at this
    unfold thresholdsAt
    omega
  have hrM : r + 12 ≤ stagesAt κ := goodScale_add_le hsκ
  have hη : η ≤ 1 / 64 := og_err_le hB
  have hη0 : 0 ≤ η := by positivity
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hs
  set V := sourceVolume t (subHost hB σ lo hi E) w with hVdef
  have hVW : V ≤ W := (sourceVolume_le_succ w t _).trans hU
  have hκ1 : (1 : ℝ) ≤ κ := by exact_mod_cast hs.trans hsκ
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have hA : 0 < allowance κ W := by
    unfold allowance volFactor
    positivity
  -- early stops
  set f : ℕ → ℝ := fun j => if j = 0 then 1 / 32 else 9 * 2 ^ j / m with hf
  have hstage : ∀ i : Fin (stagesAt κ),
      (stage (fullBase N hB σ) (Nat.two_pow_pos i.val) (thresholdsAt κ)
        (fun τ h => Preparation.ofTrial
          ((detectors D ht1 hB σ lo hi E hlh hhi hE W i.val τ).trial h))).prob w none ≤
        f i.val := by
    rintro ⟨j, hj⟩
    rcases j with _ | j
    · have h0 := og_stage_one_prob_none_le (fullBase N hB σ) (thresholdsAt κ)
        (fun τ h => Preparation.ofTrial
          ((detectors D ht1 hB σ lo hi E hlh hhi hE W 0 τ).trial h)) w R hRP (by omega) hthr
        hη0 1 (fun τ h _ hh => detectors_false_no D ht1 hB σ lo hi E hlh hhi hE W 0 τ w h hh)
      refine h0.trans ?_
      simp only [hf, ite_true]
      rw [div_le_iff₀ (by positivity)]
      rw [hmR]
      nlinarith
    · have h1 := stage_prob_none_le (fullBase N hB σ) (Nat.two_pow_pos (j + 1)) (thresholdsAt κ)
        (fun τ h => Preparation.ofTrial
          ((detectors D ht1 hB σ lo hi E hlh hhi hE W (j + 1) τ).trial h)) w R hRP hinj
        (by omega) hthr hη0 1
        (fun τ h _ hh => detectors_false_no D ht1 hB σ lo hi E hlh hhi hE W (j + 1) τ w h hh)
      rw [Nat.cast_pow, Nat.cast_ofNat, hmR] at h1
      refine h1.trans ?_
      simp only [hf]
      rw [ite_eq_right (by omega)]
      exact og_premature_le m hs (j + 1) hη
  have hearly : (∑ i : Fin (stagesAt κ), if i.val < r then
      (stage (fullBase N hB σ) (Nat.two_pow_pos i.val) (thresholdsAt κ)
        (fun τ h => Preparation.ofTrial
          ((detectors D ht1 hB σ lo hi E hlh hhi hE W i.val τ).trial h))).prob w none
      else 0) ≤ 10 / 32 := by
    calc _ ≤ ∑ i : Fin (stagesAt κ), if i.val < r then f i.val else 0 := by
          apply Finset.sum_le_sum
          intro i _
          split_ifs
          · exact hstage i
          · exact le_rfl
      _ = ∑ j ∈ Finset.range r, f j := by
          rw [Fin.sum_univ_eq_sum_range (fun j => if j < r then f j else 0) (stagesAt κ),
            ← Finset.sum_filter]
          congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
      _ ≤ 1 / 32 + 9 * (2 ^ r - 2) / m := og_early_sum_le r (Nat.le_add_left 1 _)
      _ ≤ 10 / 32 := by
          have hw : (32 : ℝ) * 2 ^ r ≤ m + 64 := by exact_mod_cast goodScale_le m
          have : 9 * ((2 : ℝ) ^ r - 2) / m ≤ 9 / 32 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          linarith
  -- late survival
  have hlate := scaleEstimator_late_le (fullBase N hB σ) (stagesAt κ) (thresholdsAt κ)
    (fun i τ h => Preparation.ofTrial
      ((detectors D ht1 hB σ lo hi E hlh hhi hE W i.val τ).trial h)) w R hRP
    (fun i τ => sourceVolume t (thinHost hB σ lo hi E (Nat.two_pow_pos i.val) τ) w)
    (fun i => stageAllow κ W i.val) (V := V) (φ := 1 / 2 ^ 24) (η := η)
    (fun i τ => by
      unfold sourceVolume
      positivity)
    (fun i => by
      rw [thinHost_volume_average hB σ (Nat.two_pow_pos i.val) lo hi hEfull w t]
      push_cast
      exact le_rfl)
    (fun i => by
      unfold stageAllow
      positivity)
    (fun i => by
      unfold stageAllow
      rw [mul_div_cancel₀ _ (by positivity), div_le_div_iff₀ hA (by positivity)]
      unfold allowance volFactor
      nlinarith)
    hη0 (le_refl 1)
    (fun i τ h0 hv h _ => detectors_false_yes D ht1 hB σ lo hi E hlh hhi hE W i.val τ w h h0 hv)
    (r + 9) 3 (by omega)
  rw [show r + 9 + 3 = r + 12 by omega, hmR] at hlate
  have hlate' : ((m : ℝ) / 2 ^ (r + 9) + 1 / 2 ^ 24 + 2 * η) ^ 3 ≤ 1 / 64 := by
    have hw : (m : ℝ) < 64 * 2 ^ r := by exact_mod_cast goodScale_lt m
    have h8 : (m : ℝ) / 2 ^ (r + 9) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity), pow_add]
      nlinarith
    have h0 : 0 ≤ (m : ℝ) / 2 ^ (r + 9) + 1 / 2 ^ 24 + 2 * η := by positivity
    have h4 : (m : ℝ) / 2 ^ (r + 9) + 1 / 2 ^ 24 + 2 * η ≤ 1 / 4 := by
      linarith
    calc _ ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ h0 h4 3
      _ = 1 / 64 := by norm_num
  have hgood := scaleEstimator_good_range (fullBase N hB σ) (stagesAt κ) (thresholdsAt κ)
    (fun i τ h => Preparation.ofTrial
      ((detectors D ht1 hB σ lo hi E hlh hhi hE W i.val τ).trial h)) w r (r + 12)
    (by omega) hrM
  rw [og_scale_eq]
  linarith

/-- **With no eligible source**, the first stage says NO with probability at least `1/2`. -/
theorem scale_zero_ge (ht1 : 1 ≤ t) (D : NodeDuals k t) {N B : ℕ} (hB : 0 < B)
    (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (W : ℕ) (w : Fin N → Option (Fin (k + 1)))
    (hU : sourceVolume (t + 1) (subHost hB σ lo hi E) w ≤ W)
    (hs : sourceCount t (subHost hB σ lo hi E) w = 0) :
    1 / 2 ≤ (scale D ht1 hB σ lo hi E hlh hhi hE W).prob w 0 := by
  have hRP := og_start_mem_full (t := t) hB σ lo hi E hE w
  have hR0 : ((subHost hB σ lo hi E).sources w t).card = 0 := hs
  set κ := baseCard hB σ lo hi with hκ
  set η : ℝ := (1 / 2 : ℝ) ^ errExpAt B with hηdef
  have hη : η ≤ 1 / 64 := og_err_le hB
  have hη0 : 0 ≤ η := by positivity
  -- at block size one every mask meets the volume promise
  have hvol : ∀ τ : Mask (fullBase N hB σ) (2 ^ 0),
      sourceVolume t (thinHost hB σ lo hi E (Nat.two_pow_pos 0) τ) w ≤ stageAllow κ W 0 := by
    intro τ
    have h1 : sourceVolume t (thinHost hB σ lo hi E (Nat.two_pow_pos 0) τ) w ≤
        sourceVolume t (subHost hB σ lo hi E) w :=
      sourceVolume_subHost_le hB σ w t le_rfl le_rfl Finset.inter_subset_left
    have h2 := (sourceVolume_le_succ w t _).trans hU
    have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
    have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have hA : stageAllow κ W 0 = allowance κ W := by
      unfold stageAllow
      simp
    rw [hA]
    unfold allowance volFactor
    nlinarith
  have h0 : (scale D ht1 hB σ lo hi E hlh hhi hE W).prob w 0 =
      (stage (fullBase N hB σ) (Nat.two_pow_pos 0) (thresholdsAt κ)
        (fun τ h => Preparation.ofTrial
          ((detectors D ht1 hB σ lo hi E hlh hhi hE W 0 τ).trial h))).prob w none := by
    rw [og_scale_eq]
    exact firstNoPreparation_prob_zero _ w
  rw [h0]
  have hsome := stage_prob_some_le (fullBase N hB σ) (Nat.two_pow_pos 0) (thresholdsAt κ)
    (fun τ h => Preparation.ofTrial
      ((detectors D ht1 hB σ lo hi E hlh hhi hE W 0 τ).trial h)) w
    ((subHost hB σ lo hi E).sources w t) hRP (fun _ => (0 : ℝ)) (V := 0) (W := 1) (η := η)
    (fun _ => le_rfl) (by rw [stratifiedAverage_const (Nat.two_pow_pos 0)]; simp) one_pos hη0
    (le_refl 1)
    (fun τ h0 _ h _ => detectors_false_yes D ht1 hB σ lo hi E hlh hhi hE W 0 τ w h h0 (hvol τ))
  have hsum := Preparation.sum_prob (stage (fullBase N hB σ) (Nat.two_pow_pos 0) (thresholdsAt κ)
    (fun τ h => Preparation.ofTrial
      ((detectors D ht1 hB σ lo hi E hlh hhi hE W 0 τ).trial h))) w
  rw [Fintype.sum_option, Fintype.sum_unique] at hsum
  rw [hR0] at hsome
  simp only [Nat.cast_zero, zero_div, zero_add] at hsome
  linarith

/-- **EMPTY with no eligible source**: probability at least `1/2` when `U_{t+1} ≤ W`. -/
theorem oneGuess_empty_mass (ht1 : 1 ≤ t) (D : NodeDuals k t) (L : Ladder k (t + 1)) {N B : ℕ}
    (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi)
    (hhi : hi ≤ N - 1) (hE : E ⊆ pieceBase hB σ lo hi) (W : ℕ)
    (w : Fin N → Option (Fin (k + 1)))
    (hU : sourceVolume (t + 1) (subHost hB σ lo hi E) w ≤ W)
    (hs : sourceCount t (subHost hB σ lo hi E) w = 0) :
    1 / 2 ≤ (oneGuess D L ht1 hB σ lo hi E hlh hhi hE W).prob w emptyLabel := by
  have hscale := scale_zero_ge ht1 D hB σ lo hi E hlh hhi hE W w hU hs
  unfold oneGuess
  rw [Preparation.bind_prob]
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => mul_nonneg
    (Preparation.prob_nonneg _ w i) (Preparation.prob_nonneg _ w _)) (Finset.mem_univ 0))
  rw [branch, ite_eq_left (Fin.val_zero _), Preparation.pure_prob, ite_eq_left rfl, mul_one]
  exact hscale

end MonoidProduct.Jones.SourceSampling
