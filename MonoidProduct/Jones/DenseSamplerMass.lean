/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.DenseSampler

/-!
# The valid and useful masses of the dense transfer sampler

`square-root-products-and-optimization.tex`, proofs of `js:one-guess` ("Fresh isolation and paid
physical access", EMPTY) and `jt:sampler-transfer` on the dense host: the transfer sampler
`densePrep` has constant raw mass of valid labels on every word, of valid central pivots on words
with at least four events, and of valid pivots on words with at least one event.

Write `R` for the sources of the dense host, `m = |R|` (the event count).

* Count-scale estimation: on a word with `m ≥ 1` the stopping scale lies in the window
  `[r, r + 12)`, `r = ⌊log₂ (m / 64)⌋ + 1`, with probability at least `1/2`. Early NO answers cost
  at most `1/32` at block size one, where every source is selected, and `9 · 2^i / m` at stage
  `i ≥ 1` (`js:early-stop`); surviving the three stages from `r + 9` costs at most
  `(1/8 + 2^-22 + 1/32)^3`, since `U_t ≤ C_F (k + W) / 2^22`.
* Fresh isolation: after a stop in the window the block size `B = 128 · 2^i` satisfies
  `2m ≤ B ≤ 2^19 m`, so a designated set `C ⊆ R` with `m ≤ 2 |C|` is uniquely isolated within
  the volume allowance `W'` with probability at least `2^-22` (unique isolation minus Markov on
  the thinned volume). On such a mask the public check and the span guard pass, the finder
  returns the isolated source with probability at least `3/4`, and its actual product is
  recovered with probability at least `63/64`. Hence a pivot of `C` with its actual product has
  raw mass at least `2^-1 · 2^-22 · (3/4) · (63/64)`.
* EMPTY: on a word with no event, stage zero says NO with probability at least `1/2` and the
  complete product, nonzero since no minimal interval exists, is returned as a valid terminal
  with probability at least `63/64`.
* Centrality: at least half of `m ≥ 4` sources have rank in `[m/8, 7m/8]`, and the event rank of
  a source's start is its rank among the sources.

Main results: `valid_mass_bound`, `central_mass_bound`, `pivot_mass_bound`.
-/

set_option linter.unusedSectionVars false

namespace MonoidProduct.Jones.DenseSampler

open Finset QuantumQueryComplexity MonoidProduct.M2 MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.Infix.CappedQueryStopped
open Continuation SourceDetector ThresholdDetector SamplerBudget QuotientSearch Transfer
open ScaleEstimation SourceIsolation RecordRecovery DenseHost RankFinder SamplerPurification
open ThresholdCascade
open scoped BigOperators

/-! ### Generic estimates -/

section Generic

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

/-- At block size one every source is selected, so on an input with `s ≥ 1` sources a stage
says NO with probability at most `2^a η / (s + 1)^a`. -/
private theorem stage_one_prob_none_le (P : Finset ℕ) (N : ℕ)
    (D : Mask P (2 ^ 0) → ℕ → Preparation I S (Option Unit)) (x : I → S)
    (R : Finset Hull) (hRP : ∀ e ∈ R, e.start ∈ P)
    (hR : 1 ≤ R.card) (hN : R.card < 2 ^ N) {η : ℝ} (hη : 0 ≤ η) (a : ℕ)
    (herr : ∀ σ, ∀ h < N, 2 ^ h ≤ (selectedSources R (Nat.two_pow_pos 0) σ).card →
      (D σ h).prob x none ≤ η / ((2 : ℝ) ^ h + 1) ^ a) :
    (stage P (Nat.two_pow_pos 0) N D).prob x none ≤ 2 ^ a * η / ((R.card : ℝ) + 1) ^ a := by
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
        exact cascade_false_no N (D σ) x hR hN hη a
          (fun h hh h2 => herr σ h hh (by rw [hsel]; exact h2)))
    _ = _ := stratifiedAverage_const (Nat.two_pow_pos 0) _

/-- A stage on an empty public base says NO surely. -/
private theorem stage_empty_prob_none (P : Finset ℕ) (hP : P = ∅) {B : ℕ} (hB : 0 < B) (N : ℕ)
    (D : Mask P B → ℕ → Preparation I S (Option Unit)) (x : I → S) :
    (stage P hB N D).prob x none = 1 := by
  rw [stage, afterMask_prob]
  have h : ∀ σ : Mask P B,
      (guardedFinder P hB none (fun σ => cascade N (D σ)) σ).prob x none = 1 := by
    intro σ
    have he : selectedCarrier P hB σ = ∅ :=
      Finset.subset_empty.mp (hP ▸ selectedCarrier_subset P hB σ)
    rw [guardedFinder, ite_eq_left he, Preparation.pure_prob]
    simp
  simp_rw [h]
  exact stratifiedAverage_const hB 1

/-- An average over masks is at least `c` times the probability of a uniquely isolated source of
`C` with volume at most `W`, whenever the averaged quantity is nonnegative and at least `c` on
such masks; the probability is bounded as in `goodMask_probability_lower`, with the volume of the
mask in place of a source weight. -/
private theorem average_ge_of_good {P : Finset ℕ} {B : ℕ} (R C : Finset Hull) (hB : 0 < B)
    (vol f : Mask P B → ℝ) {V W c : ℝ}
    (hRP : ∀ e ∈ R, e.start ∈ P) (hCR : C ⊆ R)
    (hinj : ∀ e ∈ R, ∀ f ∈ R, e.start = f.start → e = f)
    (hvol0 : ∀ σ, 0 ≤ vol σ) (hvol : stratifiedAverage vol ≤ V / B) (hW : 0 < W) (hc : 0 ≤ c)
    (hf0 : ∀ σ, 0 ≤ f σ)
    (hf : ∀ σ, ∀ e ∈ C, selectedSources R hB σ = {e} → vol σ ≤ W → c ≤ f σ) :
    c * (((C.card : ℝ) / B) * (1 - (R.card : ℝ) / B) - V / B / W) ≤ stratifiedAverage f := by
  classical
  have hstarts : starts R ⊆ P := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    exact hRP e he
  have hi := isolation_probability_lower (R := starts R) (C := starts C) hB hstarts
    (Finset.image_subset_image hCR)
  rw [starts_card hinj, starts_card (fun e he f hf => hinj e (hCR he) f (hCR hf))] at hi
  have hp := stratifiedAverage_mono (fun σ : Mask P B => show
      c * ((if IsolatesIn hB σ (starts R) (starts C) then (1 : ℝ) else 0) -
        (1 / W) * vol σ) ≤ f σ from by
    have hv0 : 0 ≤ (1 / W) * vol σ := mul_nonneg (by positivity) (hvol0 σ)
    have hf0σ := hf0 σ
    by_cases hiso : IsolatesIn hB σ (starts R) (starts C)
    · rw [ite_eq_left hiso]
      obtain ⟨e, he, hsel⟩ := (selectedSources_singleton_iff R C hB σ hCR hinj).mpr hiso
      by_cases hv : vol σ ≤ W
      · have hcf := hf σ e he hsel hv
        nlinarith
      · have hd : 1 ≤ (1 / W) * vol σ := by
          rw [one_div_mul_eq_div]
          exact (one_le_div hW).mpr (le_of_not_ge hv)
        nlinarith
    · rw [ite_eq_right hiso]
      nlinarith)
  rw [stratifiedAverage_mul, stratifiedAverage_sub, stratifiedAverage_mul] at hp
  have h1 : (1 / W) * stratifiedAverage vol ≤ V / B / W := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hvol hW.le
  have h2 : ((C.card : ℝ) / B) * (1 - (R.card : ℝ) / B) - V / B / W ≤
      stratifiedAverage (fun σ : Mask P B =>
        if IsolatesIn hB σ (starts R) (starts C) then (1 : ℝ) else 0) -
        (1 / W) * stratifiedAverage vol := by linarith
  exact (mul_le_mul_of_nonneg_left h2 hc).trans hp

/-- The rank of a hull in a family: the number of members starting at or before it. -/
private def srank (R : Finset Hull) (e : Hull) : ℕ := (R.filter fun f => f.start ≤ e.start).card

/-- Ranks of members with distinct starts are distinct. -/
private theorem srank_injOn (R : Finset Hull)
    (hinj : ∀ e ∈ R, ∀ f ∈ R, e.start = f.start → e = f) : Set.InjOn (srank R) R := by
  have hlt : ∀ e ∈ R, ∀ f ∈ R, e.start < f.start → srank R e < srank R f := by
    intro e _ f hf hef
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨f, Finset.mem_filter.mpr ⟨hf, le_rfl⟩,
        fun h => absurd (Finset.mem_filter.mp h).2 (by omega)⟩
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      exact ⟨hg.1, by omega⟩
  intro e he f hf h
  rcases lt_trichotomy e.start f.start with hef | hef | hef
  · exact absurd h (hlt e he f hf hef).ne
  · exact hinj e he f hf hef
  · exact absurd h (hlt f hf e he hef).ne'

/-- **Central ranks**: among `m ≥ 4` members with distinct starts, at least half have rank in
`[m/8, 7m/8]`. -/
private theorem central_card (R : Finset Hull)
    (hinj : ∀ e ∈ R, ∀ f ∈ R, e.start = f.start → e = f) (hm : 4 ≤ R.card) :
    R.card ≤ 2 * (R.filter fun e => R.card ≤ 8 * srank R e ∧ 8 * srank R e ≤ 7 * R.card).card := by
  set m := R.card with hmdef
  have hinjR := srank_injOn R hinj
  have himage : R.image (srank R) = Finset.Icc 1 m := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_Icc]
      constructor
      · exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, le_rfl⟩⟩
      · exact Finset.card_le_card (Finset.filter_subset _ _)
    · rw [Nat.card_Icc, Finset.card_image_of_injOn hinjR]
      omega
  have hcard : (R.filter fun e => m ≤ 8 * srank R e ∧ 8 * srank R e ≤ 7 * m).card =
      ((Finset.Icc 1 m).filter fun j => m ≤ 8 * j ∧ 8 * j ≤ 7 * m).card := by
    rw [← himage, Finset.filter_image, Finset.card_image_of_injOn
      (hinjR.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  rw [hcard]
  have hsub : Finset.Icc ((m + 7) / 8) (7 * m / 8) ⊆
      (Finset.Icc 1 m).filter fun j => m ≤ 8 * j ∧ 8 * j ≤ 7 * m := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    omega
  have := Finset.card_le_card hsub
  rw [Nat.card_Icc] at this
  omega

/-- The premature bound of a stage with `μ = m / 2^j` is at most `9 · 2^j / m`. -/
private theorem premature_le (m : ℕ) (hm : 1 ≤ m) (j : ℕ) :
    Real.exp (-(((m : ℝ) / 2 ^ j) / 8)) + 4 ^ 1 * (1 / 2 : ℝ) ^ errExp / ((m : ℝ) / 2 ^ j) ^ 1 ≤
      9 * 2 ^ j / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hy : (0 : ℝ) < (m : ℝ) / 2 ^ j := by positivity
  have h1 : Real.exp (-(((m : ℝ) / 2 ^ j) / 8)) ≤ 8 / ((m : ℝ) / 2 ^ j) := by
    simpa using exp_neg_div_eight_le hy 1
  have h2 : (8 : ℝ) / ((m : ℝ) / 2 ^ j) = 8 * 2 ^ j / m := by
    field_simp
  have h3 : 4 ^ 1 * (1 / 2 : ℝ) ^ errExp / ((m : ℝ) / 2 ^ j) ^ 1 = 2 ^ j / m / 16 := by
    unfold errExp
    field_simp
    ring
  have h4 : (0 : ℝ) ≤ 2 ^ j / m := by positivity
  rw [h3]
  rw [h2] at h1
  have h5 : (9 : ℝ) * 2 ^ j / m = 8 * 2 ^ j / m + 2 ^ j / m := by ring
  rw [h5]
  linarith

/-- The early-stop bounds summed over `j < r`. -/
private theorem early_sum_le {m : ℕ} (r : ℕ) (hr : 1 ≤ r) :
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

/-! ### The good stopping window -/

/-- The first scale `⌊log₂ (m / 64)⌋ + 1` of the good stopping window `[r, r + 12)`. -/
private def window (m : ℕ) : ℕ := Nat.log 2 (m / 64) + 1

private theorem window_lt (m : ℕ) : m < 64 * 2 ^ window m := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m / 64)
  rw [Nat.succ_eq_add_one] at h
  unfold window
  omega

private theorem window_le (m : ℕ) : 32 * 2 ^ window m ≤ m + 64 := by
  unfold window
  rcases Nat.eq_zero_or_pos (m / 64) with h | h
  · rw [h]
    simp
  · have := Nat.pow_log_le_self 2 h.ne'
    rw [pow_succ]
    omega

private theorem window_le_two_mul {m : ℕ} (hm : 1 ≤ m) : 2 ^ window m ≤ 2 * m := by
  unfold window
  rcases Nat.eq_zero_or_pos (m / 64) with h | h
  · rw [h]
    simp
    omega
  · have := Nat.pow_log_le_self 2 h.ne'
    rw [pow_succ]
    omega

private theorem window_add_le {m N : ℕ} (hmN : m ≤ N - 1) : window m + 12 ≤ stages N := by
  unfold window stages
  have := Nat.log_mono_right (b := 2) (show m / 64 ≤ N by omega)
  omega

/-! ### The dense host -/

variable {k : ℕ}

/-- `U_t ≤ C_F (k + W) / 2^22` on the dense host. -/
private theorem volume_le_allowance (t : ℕ) {N : ℕ} (x : Fin N → Option (Fin (k + 1))) :
    sourceVolume t (denseNode N) x * 2 ^ 22 ≤ allowance t N := by
  have h := denseVolume_le (k := k) t x
  have hU : 0 ≤ sourceVolume t (denseNode N) x := by
    unfold sourceVolume
    positivity
  have hn : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold allowance volFactor volConst
  push_cast at h ⊢
  nlinarith

/-- The allowance is positive on a host with at least two letters. -/
private theorem allowance_pos (t : ℕ) {N : ℕ} (hN : 2 ≤ N) : 0 < allowance t N := by
  have hn : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  unfold allowance volFactor volConst
  positivity

/-- The thinned volume averages to `U_t / B`. -/
private theorem thin_volume_average (t : ℕ) {N B : ℕ} (hB : 0 < B)
    (x : Fin N → Option (Fin (k + 1))) :
    stratifiedAverage (fun σ : Mask (denseBase N) B => sourceVolume t (denseThin N hB σ) x) =
      sourceVolume t (denseNode N) x / B :=
  thin_outVolume_average x t (denseNode N) (Finset.Subset.refl _) hB

variable {t : ℕ}

section Sampler

variable [Fact ((k + 2) % 2 ≤ k - 2 * t)] [Fact (k - 2 * t < k + 2)]

/-- The stages of the scale estimator of the dense sampler. -/
private theorem scale_eq (I : LevelDual k t) (N : ℕ) :
    scale I N = scaleEstimator (denseBase N) (stages N) (thresholds N)
      (fun i σ h => Preparation.ofTrial ((detectors I N i.val σ).trial h)) := rfl

/-- **The stopping scale lies in the good window** `[r, r + 12)` with probability at least `1/2`
on every input with `m ≥ 1` sources. -/
private theorem scale_window_ge (I : LevelDual k t) {N : ℕ} (x : Fin N → Option (Fin (k + 1)))
    (hm : 1 ≤ ((denseNode N).sources x t).card) :
    1 / 2 ≤ prepEventMass (scale I N) x
      (fun i => window ((denseNode N).sources x t).card ≤ i.val ∧
        i.val < window ((denseNode N).sources x t).card + 12) := by
  set R := (denseNode N).sources x t with hRdef
  set m := R.card with hmdef
  set r := window m with hr
  have hmN : m ≤ N - 1 := sourceCount_dense_le t x
  have hN2 : 2 ≤ N := by omega
  have hRP : ∀ e ∈ R, e.start ∈ denseBase N :=
    sources_start_mem x t (denseNode N) (denseNode_valid N)
  have hinj := sources_start_inj x t (denseNode N)
  have hthr : m < 2 ^ thresholds N := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
    rw [Nat.succ_eq_add_one] at this
    unfold thresholds
    omega
  have hrM : r + 12 ≤ stages N := window_add_le hmN
  have hη : (1 / 2 : ℝ) ^ errExp = 1 / 64 := by
    unfold errExp
    norm_num
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hA := allowance_pos t hN2
  have hU := volume_le_allowance t x
  -- early stops
  set f : ℕ → ℝ := fun j => if j = 0 then 1 / 32 else 9 * 2 ^ j / m with hf
  have hstage : ∀ i : Fin (stages N),
      (stage (denseBase N) (Nat.two_pow_pos i.val) (thresholds N)
        (fun σ h => Preparation.ofTrial ((detectors I N i.val σ).trial h))).prob x none ≤
        f i.val := by
    rintro ⟨j, hj⟩
    rcases j with _ | j
    · have h0 := stage_one_prob_none_le (denseBase N) (thresholds N)
        (fun σ h => Preparation.ofTrial ((detectors I N 0 σ).trial h)) x R hRP hm hthr
        (by positivity) 1 (fun σ h _ hh => detectors_false_no I N 0 σ x h hh)
      refine h0.trans ?_
      simp only [hf, ite_true]
      rw [hη]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    · have h1 := stage_prob_none_le (denseBase N) (Nat.two_pow_pos (j + 1)) (thresholds N)
        (fun σ h => Preparation.ofTrial ((detectors I N (j + 1) σ).trial h)) x R hRP hinj
        (by omega) hthr (by positivity) 1
        (fun σ h _ hh => detectors_false_no I N (j + 1) σ x h hh)
      rw [Nat.cast_pow, Nat.cast_ofNat] at h1
      refine h1.trans ?_
      simp only [hf]
      rw [ite_eq_right (by omega)]
      exact premature_le m hm (j + 1)
  have hearly : (∑ i : Fin (stages N), if i.val < r then
      (stage (denseBase N) (Nat.two_pow_pos i.val) (thresholds N)
        (fun σ h => Preparation.ofTrial ((detectors I N i.val σ).trial h))).prob x none
      else 0) ≤ 10 / 32 := by
    calc _ ≤ ∑ i : Fin (stages N), if i.val < r then f i.val else 0 := by
          apply Finset.sum_le_sum
          intro i _
          split_ifs
          · exact hstage i
          · exact le_rfl
      _ = ∑ j ∈ Finset.range r, f j := by
          rw [Fin.sum_univ_eq_sum_range (fun j => if j < r then f j else 0) (stages N),
            ← Finset.sum_filter]
          congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
      _ ≤ 1 / 32 + 9 * (2 ^ r - 2) / m := early_sum_le r (Nat.le_add_left 1 _)
      _ ≤ 10 / 32 := by
          have hw : (32 : ℝ) * 2 ^ r ≤ m + 64 := by exact_mod_cast window_le m
          have : 9 * ((2 : ℝ) ^ r - 2) / m ≤ 9 / 32 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          linarith
  -- late survival
  have hlate := scaleEstimator_late_le (denseBase N) (stages N) (thresholds N)
    (fun i σ h => Preparation.ofTrial ((detectors I N i.val σ).trial h)) x R hRP
    (fun i σ => sourceVolume t (denseThin N (Nat.two_pow_pos i.val) σ) x)
    (fun i => stageAllow t N i.val) (V := sourceVolume t (denseNode N) x) (φ := 1 / 2 ^ 22)
    (η := (1 / 2 : ℝ) ^ errExp)
    (fun i σ => by
      unfold sourceVolume
      positivity)
    (fun i => by
      rw [thin_volume_average t (Nat.two_pow_pos i.val) x]
      push_cast
      exact le_rfl)
    (fun i => by
      unfold stageAllow
      positivity)
    (fun i => by
      unfold stageAllow
      rw [mul_div_cancel₀ _ (by positivity), div_le_div_iff₀ hA (by positivity)]
      linarith)
    (by positivity) (le_refl 1)
    (fun i σ h0 hv h _ => detectors_false_yes I N i.val σ x h h0 hv)
    (r + 9) 3 (by omega)
  rw [show r + 9 + 3 = r + 12 by omega] at hlate
  have hlate' : ((m : ℝ) / 2 ^ (r + 9) + 1 / 2 ^ 22 + 2 * (1 / 2 : ℝ) ^ errExp) ^ 3 ≤ 1 / 64 := by
    have hw : (m : ℝ) < 64 * 2 ^ r := by exact_mod_cast window_lt m
    have h8 : (m : ℝ) / 2 ^ (r + 9) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity), pow_add]
      nlinarith
    have h0 : 0 ≤ (m : ℝ) / 2 ^ (r + 9) + 1 / 2 ^ 22 + 2 * (1 / 2 : ℝ) ^ errExp := by positivity
    have h4 : (m : ℝ) / 2 ^ (r + 9) + 1 / 2 ^ 22 + 2 * (1 / 2 : ℝ) ^ errExp ≤ 1 / 4 := by
      rw [hη]
      linarith
    calc _ ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ h0 h4 3
      _ = 1 / 64 := by norm_num
  have hgood := scaleEstimator_good_range (denseBase N) (stages N) (thresholds N)
    (fun i σ h => Preparation.ofTrial ((detectors I N i.val σ).trial h)) x r (r + 12)
    (by omega) hrM
  rw [scale_eq]
  linarith

/-- **Paid physical access on a good mask**: when the fresh isolation mask selects exactly one
source `e` and meets the volume allowance, the public check passes, the finder returns `e` with
probability `≥ 3/4`, the span guard holds, and the actual product of `e` is recovered with
probability `≥ 63/64`. -/
private theorem good_mask_mass (ht1 : 1 ≤ t) (ht : 2 * t + k % 2 ≤ k) (I : LevelDual k t)
    (L : Ladder k t) (F : EligibleFinder k t I.θ) {N i : ℕ} (x : Fin N → Option (Fin (k + 1)))
    (hBN : isoFactor * 2 ^ i ≤ 2 ^ 19 * (N - 1))
    (σ : Mask (denseBase N) (isoFactor * 2 ^ i)) (e : Hull)
    (hsel : selectedSources ((denseNode N).sources x t) (isoBlock_pos i) σ = {e})
    (hv : sourceVolume t (denseThin N (isoBlock_pos i) σ) x ≤ isoAllow t N i)
    (ev : Label k N → (Fin N → Option (Fin (k + 1))) → Bool)
    (hev : ∀ a b : Fin N, a.val = e.start → b.val = e.finish →
      ev (some (Sum.inl (a.castSucc, b.succ,
        MonoidProduct.winProd (letter k) x e.start (e.finish + 1)))) x = true) :
    3 / 4 * (63 / 64) ≤ eventMass (isoBranch I L F N i σ) ev x := by
  have hB := isoBlock_pos i
  have heSel : e ∈ selectedSources ((denseNode N).sources x t) hB σ := by
    rw [hsel]
    exact Finset.mem_singleton_self e
  have he : e ∈ (denseNode N).sources x t := (Finset.mem_filter.mp heSel).1
  have hstart : e.start ∈ (denseThin N hB σ).base := (Finset.mem_filter.mp heSel).2
  have hsrc : (denseThin N hB σ).sources x t = {e} :=
    (thin_sources x t (denseNode N) hB σ).trans hsel
  have hB1 : 1 ≤ isoFactor * 2 ^ i := hB
  have hN : 2 ≤ N := by omega
  have h1 : 1 ≤ (denseThin N hB σ).base.card := Finset.card_pos.mpr ⟨_, hstart⟩
  have h2 : ((denseThin N hB σ).base.card : ℝ) ≤ isoAllow t N i := by
    have hc : (denseThin N hB σ).base.card ≤ (N - 1) / (isoFactor * 2 ^ i) + 1 := by
      have := selectedCarrier_card_le (denseBase N) hB σ
      have hcard : (denseBase N).card = N - 1 := Finset.card_range _
      rw [hcard] at this
      exact this
    have hc' : ((denseThin N hB σ).base.card : ℝ) ≤
        ((N - 1 : ℕ) : ℝ) / ((isoFactor * 2 ^ i : ℕ) : ℝ) + 1 := by
      refine (Nat.cast_le.mpr hc).trans ?_
      rw [Nat.cast_add, Nat.cast_one]
      gcongr
      exact Nat.cast_div_le
    have hb : (0 : ℝ) < ((isoFactor * 2 ^ i : ℕ) : ℝ) := by exact_mod_cast hB
    have hbN : ((isoFactor * 2 ^ i : ℕ) : ℝ) ≤ 2 ^ 19 * ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast hBN
    have hiso : isoAllow t N i = allowance t N / ((isoFactor * 2 ^ i : ℕ) : ℝ) := by
      unfold isoAllow
      push_cast
      rfl
    rw [hiso]
    refine hc'.trans ?_
    rw [div_add_one hb.ne', div_le_div_iff_of_pos_right hb]
    have hC : (0 : ℝ) ≤ volConst t := by
      unfold volConst
      positivity
    have hn : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    unfold allowance volFactor
    nlinarith
  have hlt : e.start < e.finish := denseSource_start_lt_finish ht1 x he
  have hfin : e.finish < N := denseSource_finish_lt t x he
  have hsN : e.start < N := by omega
  have hlen : ((e.finish - e.start : ℕ) : ℝ) ≤ isoAllow t N i := by
    have hmem : e ∈ (denseThin N hB σ).sources x t := by
      rw [hsrc]
      exact Finset.mem_singleton_self e
    have := hull_length_le_volume ht1 (denseThin N hB σ) x hmem
    exact (Nat.cast_le.mpr this).trans hv
  have hfp : firstPair x t (denseThin N hB σ) = some (⟨e.start, hsN⟩, ⟨e.finish, hfin⟩) := by
    unfold firstPair
    rw [firstSource_of_sources_eq x t _ hsrc]
    simp [hullPair, hsN, hfin]
  rw [isoBranch, ite_eq_left ⟨h1, h2⟩, eventMass_bind]
  have hF := F.correct (1 / 4) N _ hB σ (isoAllow t N i) x (by norm_num) h1 h2 hv
  rw [hfp] at hF
  have hpiv : 63 / 64 ≤ eventMass (pivotOf L N (isoAllow t N i)
      (some (⟨e.start, hsN⟩, ⟨e.finish, hfin⟩))) ev x := by
    have hg : Guard (isoAllow t N i) ((⟨e.start, hsN⟩, ⟨e.finish, hfin⟩) : Fin N × Fin N) :=
      ⟨hlt, hlen⟩
    rw [pivotOf, ite_eq_left hg, eventMass_relabel]
    have hrec := recoverProduct_correct (letter k) (family L) (⟨e.start, hsN⟩ : Fin N).castSucc
      (⟨e.finish, hfin⟩ : Fin N).succ 1 x (denseSource_rankMinimal ht x he)
    have hevp := hev ⟨e.start, hsN⟩ ⟨e.finish, hfin⟩ rfl rfl
    refine le_trans (by norm_num) (hrec.trans ?_)
    refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun p _ => ?_) (Finset.mem_univ
      (MonoidProduct.winProd (letter k) x e.start (e.finish + 1))))
    · exact (ite_eq_left hevp).symm
    · split_ifs
      · exact Preparation.prob_nonneg _ x p
      · exact le_rfl
  refine le_trans ?_ (Finset.single_le_sum (fun o _ => mul_nonneg (Preparation.prob_nonneg _ x o)
    (eventMass_nonneg _ ev x)) (Finset.mem_univ (some (⟨e.start, hsN⟩, ⟨e.finish, hfin⟩))))
  exact mul_le_mul (by linarith) hpiv (by norm_num) (Preparation.prob_nonneg _ x _)

/-- **Fresh isolation after a good stop**: at block size `B` with `2m ≤ B ≤ 2^19 m`, for any
designated `C ⊆ R` with `m ≤ 2 |C|`, a pivot of `C` with its actual product is returned with
probability at least `2^-22 · (3/4) · (63/64)`. -/
private theorem isolation_mass_ge (ht1 : 1 ≤ t) (ht : 2 * t + k % 2 ≤ k) (I : LevelDual k t)
    (L : Ladder k t) (F : EligibleFinder k t I.θ) {N i : ℕ} (x : Fin N → Option (Fin (k + 1)))
    (C : Finset Hull) (hCR : C ⊆ (denseNode N).sources x t)
    (hC : ((denseNode N).sources x t).card ≤ 2 * C.card)
    (hlo : 2 * ((denseNode N).sources x t).card ≤ isoFactor * 2 ^ i)
    (hhi : isoFactor * 2 ^ i ≤ 2 ^ 19 * ((denseNode N).sources x t).card)
    (ev : Label k N → (Fin N → Option (Fin (k + 1))) → Bool)
    (hev : ∀ e ∈ C, ∀ a b : Fin N, a.val = e.start → b.val = e.finish →
      ev (some (Sum.inl (a.castSucc, b.succ,
        MonoidProduct.winProd (letter k) x e.start (e.finish + 1)))) x = true) :
    1 / 2 ^ 22 * (3 / 4 * (63 / 64)) ≤ eventMass (isolation I L F N i) ev x := by
  set R := (denseNode N).sources x t with hRdef
  set m := R.card with hmdef
  have hB := isoBlock_pos i
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hhi
      omega
    · exact h
  have hmN : m ≤ N - 1 := sourceCount_dense_le t x
  have hN2 : 2 ≤ N := by omega
  have hRP : ∀ e ∈ R, e.start ∈ denseBase N :=
    sources_start_mem x t (denseNode N) (denseNode_valid N)
  have hinj := sources_start_inj x t (denseNode N)
  have hA := allowance_pos t hN2
  have hU := volume_le_allowance t x
  have hb : (0 : ℝ) < ((isoFactor * 2 ^ i : ℕ) : ℝ) := by exact_mod_cast hB
  have hiso : isoAllow t N i = allowance t N / ((isoFactor * 2 ^ i : ℕ) : ℝ) := by
    unfold isoAllow
    push_cast
    rfl
  have hW : 0 < isoAllow t N i := by
    rw [hiso]
    positivity
  unfold isolation
  rw [afterMask_event]
  have key := average_ge_of_good R C hB (fun σ => sourceVolume t (denseThin N hB σ) x)
    (fun σ => eventMass (isoBranch I L F N i σ) ev x) (V := sourceVolume t (denseNode N) x)
    (W := isoAllow t N i) (c := 3 / 4 * (63 / 64)) hRP hCR hinj
    (fun σ => by
      unfold sourceVolume
      positivity)
    (thin_volume_average t hB x).le hW (by norm_num) (fun σ => eventMass_nonneg _ _ _)
    (fun σ e he hsel hv => good_mask_mass ht1 ht I L F x (by omega) σ e hsel hv ev
      (hev e he))
  refine le_trans ?_ key
  have hCb : ((isoFactor * 2 ^ i : ℕ) : ℝ) ≤ 2 ^ 20 * (C.card : ℝ) := by
    have : isoFactor * 2 ^ i ≤ 2 ^ 20 * C.card := by omega
    exact_mod_cast this
  have hmb : 2 * (R.card : ℝ) ≤ ((isoFactor * 2 ^ i : ℕ) : ℝ) := by exact_mod_cast hlo
  generalize ((isoFactor * 2 ^ i : ℕ) : ℝ) = b at hb hiso hCb hmb ⊢
  have hC' : 1 / 2 ^ 20 ≤ (C.card : ℝ) / b := by
    rw [div_le_div_iff₀ (by positivity) hb]
    linarith
  have hR' : 1 / 2 ≤ 1 - (R.card : ℝ) / b := by
    have h : (R.card : ℝ) / b ≤ 1 / 2 := by
      rw [div_le_iff₀ hb]
      linarith
    linarith
  have hV : sourceVolume t (denseNode N) x / b / isoAllow t N i ≤ 1 / 2 ^ 22 := by
    rw [hiso, div_div_div_cancel_right₀ hb.ne', div_le_div_iff₀ hA (by positivity)]
    linarith
  have hprod : 1 / 2 ^ 20 * (1 / 2) ≤ (C.card : ℝ) / b * (1 - (R.card : ℝ) / b) :=
    mul_le_mul hC' hR' (by norm_num) (by positivity)
  have hfin : (1 : ℝ) / 2 ^ 22 ≤
      (C.card : ℝ) / b * (1 - (R.card : ℝ) / b) - sourceVolume t (denseNode N) x / b /
        isoAllow t N i := by
    linarith
  rw [mul_comm (1 / 2 ^ 22 : ℝ)]
  exact mul_le_mul_of_nonneg_left hfin (by norm_num)

/-- The constant raw mass of the core estimate. -/
private noncomputable def coreMass : ℝ := 1 / 2 * (1 / 2 ^ 22 * (3 / 4 * (63 / 64)))

private theorem coreMass_pos : 0 < coreMass := by
  unfold coreMass
  norm_num

/-- **The core estimate of `js:one-guess`**: on every word with `m ≥ 1` sources and every
designated `C ⊆ R` with `m ≤ 2 |C|`, the dense sampler returns a pivot of `C` with its actual
product with probability at least `coreMass`. -/
private theorem core_mass (ht1 : 1 ≤ t) (ht : 2 * t + k % 2 ≤ k) (I : LevelDual k t)
    (L : Ladder k t) (F : EligibleFinder k t I.θ) {N : ℕ} (x : Fin N → Option (Fin (k + 1)))
    (C : Finset Hull) (hCR : C ⊆ (denseNode N).sources x t)
    (hm : 1 ≤ ((denseNode N).sources x t).card)
    (hC : ((denseNode N).sources x t).card ≤ 2 * C.card)
    (ev : Label k N → (Fin N → Option (Fin (k + 1))) → Bool)
    (hev : ∀ e ∈ C, ∀ a b : Fin N, a.val = e.start → b.val = e.finish →
      ev (some (Sum.inl (a.castSucc, b.succ,
        MonoidProduct.winProd (letter k) x e.start (e.finish + 1)))) x = true) :
    coreMass ≤ eventMass (sampler I L F N) ev x := by
  have hmN : ((denseNode N).sources x t).card ≤ N - 1 := sourceCount_dense_le t x
  have hrM := window_add_le hmN
  have hlt := window_lt ((denseNode N).sources x t).card
  have h2m := window_le_two_mul hm
  have hw := scale_window_ge I x hm
  have hr1 : 1 ≤ window ((denseNode N).sources x t).card := Nat.le_add_left 1 _
  unfold prepEventMass at hw
  unfold sampler
  rw [eventMass_bind]
  set G : ℝ := 1 / 2 ^ 22 * (3 / 4 * (63 / 64)) with hG
  calc coreMass = G * (1 / 2) := by
        rw [hG, coreMass]
        ring
    _ ≤ G * ∑ i, _ := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = ∑ i, G * _ := Finset.mul_sum _ _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with hi
      · rw [mul_comm G]
        apply mul_le_mul_of_nonneg_left _ (Preparation.prob_nonneg _ x i)
        rw [branch, ite_eq_right (by omega), ite_eq_left (by omega)]
        have hp1 := Nat.pow_le_pow_right (by norm_num : 0 < 2) hi.1
        have hp2 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : i.val ≤
          window ((denseNode N).sources x t).card + 11)
        rw [pow_add] at hp2
        refine isolation_mass_ge ht1 ht I L F x C hCR hC ?_ ?_ ev hev
        · unfold isoFactor
          omega
        · unfold isoFactor
          omega
      · rw [mul_zero]
        exact mul_nonneg (Preparation.prob_nonneg _ x i) (eventMass_nonneg _ ev x)

/-- With no event, the complete product is nonzero. -/
private theorem wordProd_ne_zero {N : ℕ} (x : Fin N → Option (Fin (k + 1)))
    (hm : eventCount (ψ k t ∘ letter k) x = 0) :
    MonoidProduct.wordProd (ψ k t ∘ letter k) x ≠ 0 := by
  intro hz
  have hz' : QuotientSearch.product (ψ k t ∘ letter k) x ⟨0, N⟩ = 0 := by
    rw [← hz]
    exact (wordProd_eq_winProd _ x).symm
  obtain ⟨a, b, hmin, -, hb⟩ := (zero_iff_contains_minimal _).mp hz'
  have hb' : b ≤ N := hb
  have hab := hmin.lt
  have hmem : ((⟨a, by omega⟩, ⟨b, by omega⟩) : BoundaryPair N) ∈
      minimalSet (ψ k t ∘ letter k) x 0 := mem_minimalSet.mpr ⟨Nat.zero_le _, hmin⟩
  have : 0 < eventCount (ψ k t ∘ letter k) x := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

/-- **EMPTY at zero count**: on a word with no event, scale estimation stops at block size one
with probability at least `1/2` and the complete-product terminal is then valid with probability
at least `63/64`. -/
private theorem empty_mass (ht1 : 1 ≤ t) (ht : 2 * t + k % 2 ≤ k) (I : LevelDual k t)
    (L : Ladder k t) (F : EligibleFinder k t I.θ) {N : ℕ} (x : Fin N → Option (Fin (k + 1)))
    (hm : eventCount (ψ k t ∘ letter k) x = 0) :
    1 / 2 * (63 / 64) ≤ eventMass (sampler I L F N) (valid (t := t)) x := by
  set R := (denseNode N).sources x t with hRdef
  have hR0 : R.card = 0 := by
    have h : R.card = eventCount (ψ k t ∘ letter k) x := sourceCount_dense ht1 ht x
    rw [h, hm]
  -- scale estimation stops at block size one
  have h0 : (scale I N).prob x 0 =
      (stage (denseBase N) (Nat.two_pow_pos 0) (thresholds N)
        (fun σ h => Preparation.ofTrial ((detectors I N 0 σ).trial h))).prob x none := by
    rw [scale_eq]
    exact firstNoPreparation_prob_zero _ x
  have hscale : 1 / 2 ≤ (scale I N).prob x 0 := by
    rw [h0]
    rcases Nat.lt_or_ge N 2 with hN | hN
    · rw [stage_empty_prob_none (denseBase N) (by simp [denseBase]; omega)]
      norm_num
    · have hRP : ∀ e ∈ R, e.start ∈ denseBase N :=
        sources_start_mem x t (denseNode N) (denseNode_valid N)
      have hA := allowance_pos t hN
      have hU := volume_le_allowance t x
      have hsome := stage_prob_some_le (denseBase N) (Nat.two_pow_pos 0) (thresholds N)
        (fun σ h => Preparation.ofTrial ((detectors I N 0 σ).trial h)) x R hRP
        (fun σ => sourceVolume t (denseThin N (Nat.two_pow_pos 0) σ) x)
        (V := sourceVolume t (denseNode N) x) (W := stageAllow t N 0)
        (η := (1 / 2 : ℝ) ^ errExp)
        (fun σ => by
          unfold sourceVolume
          positivity)
        (thin_volume_average t (Nat.two_pow_pos 0) x).le
        (by
          unfold stageAllow
          positivity)
        (by positivity) (le_refl 1)
        (fun σ h0 hv h _ => detectors_false_yes I N 0 σ x h h0 hv)
      have hsum := Preparation.sum_prob (stage (denseBase N) (Nat.two_pow_pos 0) (thresholds N)
        (fun σ h => Preparation.ofTrial ((detectors I N 0 σ).trial h))) x
      rw [Fintype.sum_option, Fintype.sum_unique] at hsum
      have hV : sourceVolume t (denseNode N) x / (((2 ^ 0 : ℕ) : ℝ) * stageAllow t N 0) ≤
          1 / 2 ^ 22 := by
        unfold stageAllow
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        norm_num
        linarith
      rw [hR0] at hsome
      have hη : (1 / 2 : ℝ) ^ errExp = 1 / 64 := by
        unfold errExp
        norm_num
      rw [hη] at hsome
      simp only [Nat.cast_zero, zero_div, zero_add] at hsome
      linarith
  -- the complete-product terminal is valid
  have hempty : 63 / 64 ≤ eventMass (emptyBranch L N) (valid (t := t)) x := by
    unfold emptyBranch
    rw [eventMass_relabel]
    set v0 := MonoidProduct.wordProd (ψ k t ∘ letter k) x with hv0def
    have hv0 : v0 ≠ 0 := wordProd_ne_zero x hm
    have hval : valid (t := t)
        (if v0 = 0 then none else some (Sum.inr (rankLift.lift v0)) : Label k N) x = true := by
      rw [ite_eq_right hv0]
      have h1 : v0 = ψ k t (MonoidProduct.wordProd (letter k) x) :=
        (MonoidProduct.map_wordProd (ψ k t) (letter k) x).symm
      have hpsi : ψ k t (rankLift.lift v0) = v0 := by
        rw [h1, rankLift.correct _ (h1 ▸ hv0)]
      simp only [valid, decide_eq_true_eq]
      exact ⟨by rw [hpsi]; exact hv0, hpsi.symm⟩
    have hc := (family L).correct N 1 x
    refine le_trans (by norm_num) (hc.trans ?_)
    refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun v _ => ?_) (Finset.mem_univ v0))
    · exact (ite_eq_left hval).symm
    · split_ifs <;> first | exact Preparation.prob_nonneg _ x v | exact le_rfl
  unfold sampler
  rw [eventMass_bind]
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => mul_nonneg (Preparation.prob_nonneg _ x i)
    (eventMass_nonneg _ _ x)) (Finset.mem_univ 0))
  rw [branch, ite_eq_left (Fin.val_zero _)]
  exact mul_le_mul hscale hempty (by norm_num) (Preparation.prob_nonneg _ x _)

/-- The pivot of a source with its actual product is valid. -/
private theorem pivot_label_valid (ht : 2 * t + k % 2 ≤ k) {N : ℕ}
    (x : Fin N → Option (Fin (k + 1))) (e : Hull) (he : e ∈ (denseNode N).sources x t)
    (a b : Fin N) (ha : a.val = e.start) (hb : b.val = e.finish) :
    valid (t := t) (some (Sum.inl (a.castSucc, b.succ,
      MonoidProduct.winProd (letter k) x e.start (e.finish + 1))) : Label k N) x = true := by
  simp only [valid]
  rw [productLabelValid_eq]
  simp only [decide_eq_true_eq, Fin.val_castSucc, Fin.val_succ, ha, hb]
  exact ⟨denseSource_rankMinimal ht x he, trivial⟩

/-- Valid pivots at positive counts. -/
private theorem pivot_core (ht1 : 1 ≤ t) (ht : 2 * t + k % 2 ≤ k) (I : LevelDual k t)
    (L : Ladder k t) (F : EligibleFinder k t I.θ) {N : ℕ} (x : Fin N → Option (Fin (k + 1)))
    (hpos : 0 < eventCount (ψ k t ∘ letter k) x) :
    coreMass ≤ eventMass (densePrep I L F N).P ((densePrep I L F N).pivotValid) x := by
  have hcount : ((denseNode N).sources x t).card = eventCount (ψ k t ∘ letter k) x :=
    sourceCount_dense ht1 ht x
  refine core_mass ht1 ht I L F x _ (Finset.Subset.refl _) (by omega) (by omega) _ ?_
  intro e he a b ha hb
  simp only [TransferPrep.pivotValid, densePrep, kind, Bool.and_true]
  exact pivot_label_valid ht x e he a b ha hb

end Sampler

/-! ### The masses -/

variable [Fact ((k + 2) % 2 ≤ k - 2 * t)] [Fact (k - 2 * t < k + 2)]

/-- Valid mass. -/
theorem valid_mass_bound (ht1 : 1 ≤ t) (ht : 2 * (t + 1) + k % 2 ≤ k) (I : LevelDual k t)
    (L : Ladder k t) (F : EligibleFinder k t I.θ) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (N : ℕ) (_ : 0 < N) (x : Fin N → Option (Fin (k + 1))),
      p₀ ≤ eventMass (densePrep I L F N).P (densePrep I L F N).valid x := by
  have ht' : 2 * t + k % 2 ≤ k := by omega
  refine ⟨coreMass, coreMass_pos, fun N _ x => ?_⟩
  rcases Nat.eq_zero_or_pos (eventCount (ψ k t ∘ letter k) x) with h0 | hpos
  · refine le_trans ?_ (empty_mass ht1 ht' I L F x h0)
    unfold coreMass
    norm_num
  · refine (pivot_core ht1 ht' I L F x hpos).trans (eventMass_mono _ x fun o h => ?_)
    simp only [TransferPrep.pivotValid, Bool.and_eq_true] at h
    exact h.1

/-- Central pivots at `m ≥ 4`. -/
theorem central_mass_bound (ht1 : 1 ≤ t) (ht : 2 * (t + 1) + k % 2 ≤ k) (I : LevelDual k t)
    (L : Ladder k t) (F : EligibleFinder k t I.θ) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ (N : ℕ) (_ : 0 < N) (x : Fin N → Option (Fin (k + 1))),
      4 ≤ eventCount (ψ k t ∘ letter k) x →
        g₀ ≤ eventMass (densePrep I L F N).P ((densePrep I L F N).central (1 / 8)) x := by
  have ht' : 2 * t + k % 2 ≤ k := by omega
  refine ⟨coreMass, coreMass_pos, fun N _ x hm => ?_⟩
  set R := (denseNode N).sources x t with hRdef
  have hcount : R.card = eventCount (ψ k t ∘ letter k) x := sourceCount_dense ht1 ht' x
  have hinj := sources_start_inj x t (denseNode N)
  refine core_mass ht1 ht' I L F x
    (R.filter fun e => R.card ≤ 8 * srank R e ∧ 8 * srank R e ≤ 7 * R.card)
    (Finset.filter_subset _ _) (show 1 ≤ R.card by omega) (central_card R hinj (by omega)) _ ?_
  intro e he a b ha hb
  have heR : e ∈ R := Finset.filter_subset _ _ he
  have hcent := (Finset.mem_filter.mp he).2
  have hrank : eventRank (ψ k t ∘ letter k) x e.start = srank R e :=
    eventRank_dense ht1 ht' x e
  simp only [TransferPrep.central, densePrep, kind, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨pivot_label_valid ht' x e heR a b ha hb, ?_⟩
  rw [Fin.val_castSucc, ha, hrank, ← hcount]
  have h1 : (R.card : ℝ) ≤ 8 * (srank R e : ℝ) := by exact_mod_cast hcent.1
  have h2 : 8 * (srank R e : ℝ) ≤ 7 * (R.card : ℝ) := by exact_mod_cast hcent.2
  constructor <;> linarith

/-- Pivots at `m ≥ 1`. -/
theorem pivot_mass_bound (ht1 : 1 ≤ t) (ht : 2 * (t + 1) + k % 2 ≤ k) (I : LevelDual k t)
    (L : Ladder k t) (F : EligibleFinder k t I.θ) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ (N : ℕ) (_ : 0 < N) (x : Fin N → Option (Fin (k + 1))),
      0 < eventCount (ψ k t ∘ letter k) x →
        g₀ ≤ eventMass (densePrep I L F N).P ((densePrep I L F N).pivotValid) x :=
  ⟨coreMass, coreMass_pos, fun N _ x hpos => pivot_core ht1 (by omega) I L F x hpos⟩

end MonoidProduct.Jones.DenseSampler
