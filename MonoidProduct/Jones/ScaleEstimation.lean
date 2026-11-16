/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.ThresholdCascade
import MonoidProduct.Jones.MaskChernoff

/-!
# Fresh-mask detector stages and the scale estimator

One stage of the scale estimator of `lem:sampler` ("Estimating the source-count scale") draws a
fresh public mask at block size `B`, answers NO without queries when the selected base is
empty, and otherwise runs a descending threshold cascade on the thinned instance. The
detectors are supplied per mask; their promise behaviour enters only through per-input
hypotheses, stated with the actual selected source count of each mask.

* `stage_cost_uniform`: a uniform bound on the expected work.
* `stage_prob_none_le`: `eq:premature`, `P[NO] ≤ exp (-μ / 8) + 4 ^ a η / μ ^ a`,
  `μ = s / B`, on every input, with no volume promise.
* `stage_prob_some_le`: a late stage says YES with probability at most
  `s / B + V / (B W) + 2 η` (union bound, Markov on the selected volume, false YES).
* `stage_cost_le`: expected work is the uniform bound times the Chernoff tail plus the cascade
  bound at a common threshold `2 ^ j ≤ μ / 2`.

These bound `Preparation.cost`, an expected load. For native detectors `T σ h`, actual capped
quantum algorithms, `nativeBranch` is the native procedure run after mask `σ`: a query-free NO
on an empty selected base, otherwise the native cascade. `nativeBranch_cap` bounds its budget
by `K / (1 - q) ^ 2` for every mask, which bounds every execution of the stage, since
sampling the mask makes no queries. The stage of the native detectors has, after each mask,
exactly the native outcome law (`stage_ofTrial_prob`), and its expected work is at most the
average native budget (`stage_ofTrial_cost_le`).

The scale estimator runs stages at `B = 2 ^ i`, `i < M`, with fresh masks and stops at the first
NO. Label `0` (a NO at `B = 1`, where every source is selected) is EMPTY; label `i` with
`0 < i < M` reports the stopping scale `2 ^ i`; label `M` (exhaustion) is FAIL.
-/

namespace MonoidProduct.Jones.ScaleEstimation

open Finset MonoidProduct.M2 MonoidProduct.FixedHeight.CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Jones.SourceIsolation MonoidProduct.Jones.ThresholdCascade
open MonoidProduct.Jones.MaskChernoff
open scoped BigOperators

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

/-- One stage: a fresh mask at block size `B`, an empty-base guard answering NO, then the
threshold cascade with the detectors supplied for that mask. -/
noncomputable def stage (P : Finset ℕ) {B : ℕ} (hB : 0 < B) (N : ℕ)
    (D : Mask P B → ℕ → Preparation I S (Option Unit)) : Preparation I S (Option Unit) :=
  afterMask P hB (guardedFinder P hB none (fun σ => cascade N (D σ)))

/-- At block size one every public address is selected, so every source is selected. -/
theorem selectedSources_one (P : Finset ℕ) (R : Finset Hull)
    (hRP : ∀ e ∈ R, e.start ∈ P) (σ : Mask P 1) :
    selectedSources R Nat.one_pos σ = R := by
  apply Finset.filter_true_of_mem
  intro e he
  rw [mem_selectedCarrier]
  exact ⟨hRP e he, Subsingleton.elim (α := Fin 1) _ _⟩

/-- A positive selected count forces a nonempty selected base. -/
private theorem selectedCarrier_ne_empty_of_pos {P : Finset ℕ} {B : ℕ} {hB : 0 < B}
    {R : Finset Hull} {σ : Mask P B} (h : 0 < (selectedSources R hB σ).card) :
    selectedCarrier P hB σ ≠ ∅ := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp h
  exact Finset.nonempty_iff_ne_empty.mp ⟨e.start, (Finset.mem_filter.mp he).2⟩

/-- On a nonempty selected base the guard runs the cascade. -/
private theorem guarded_eq_cascade (P : Finset ℕ) {B : ℕ} (hB : 0 < B) (N : ℕ)
    (D : Mask P B → ℕ → Preparation I S (Option Unit)) (σ : Mask P B)
    (he : selectedCarrier P hB σ ≠ ∅) :
    guardedFinder P hB none (fun σ => cascade N (D σ)) σ = cascade N (D σ) := by
  rw [guardedFinder, ite_eq_right he]

/-- Per mask, the guarded cascade obeys the uniform expected-work bound. -/
private theorem guarded_cost_le (P : Finset ℕ) {B : ℕ} (hB : 0 < B) (N : ℕ)
    (D : Mask P B → ℕ → Preparation I S (Option Unit)) (x : I → S) (σ : Mask P B)
    {K q : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q) (hq1 : q < 1)
    (hcap : ∀ h < N, (D σ h).cost x ≤ K * ((h : ℝ) + 1) * q ^ h) :
    (guardedFinder P hB none (fun σ => cascade N (D σ)) σ).cost x ≤ K / (1 - q) ^ 2 := by
  by_cases he : selectedCarrier P hB σ = ∅
  · rw [guardedFinder_empty_cost P hB none (fun σ => cascade N (D σ)) σ x he]
    have : 0 < 1 - q := by linarith
    positivity
  · rw [guarded_eq_cascade P hB N D σ he]
    exact cascade_cost_uniform N (D σ) x hK hq hq1 hcap

/-- Uniform expected-work bound for a stage: if every detector's expected cost at this input is
at most `K (h + 1) q ^ h`, the stage's expected work is at most `K / (1 - q) ^ 2`. This bounds
`Preparation.cost`; the deterministic cap of native detectors is `nativeBranch_cap`. -/
theorem stage_cost_uniform (P : Finset ℕ) {B : ℕ} (hB : 0 < B) (N : ℕ)
    (D : Mask P B → ℕ → Preparation I S (Option Unit)) (x : I → S)
    {K q : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q) (hq1 : q < 1)
    (hcap : ∀ σ, ∀ h < N, (D σ h).cost x ≤ K * ((h : ℝ) + 1) * q ^ h) :
    (stage P hB N D).cost x ≤ K / (1 - q) ^ 2 := by
  rw [stage, afterMask_cost]
  calc
    _ ≤ stratifiedAverage (fun _ : Mask P B => K / (1 - q) ^ 2) :=
      stratifiedAverage_mono (fun σ => guarded_cost_le P hB N D x σ hK hq hq1 (hcap σ))
    _ = _ := stratifiedAverage_const hB _

/-- `eq:premature` for one stage: on every input with `s ≥ 1` sources the stage answers NO
with probability at most `exp (-μ / 8) + 4 ^ a η / μ ^ a`, `μ = s / B`. -/
theorem stage_prob_none_le (P : Finset ℕ) {B : ℕ} (hB : 0 < B) (N : ℕ)
    (D : Mask P B → ℕ → Preparation I S (Option Unit)) (x : I → S)
    (R : Finset Hull) (hRP : ∀ e ∈ R, e.start ∈ P)
    (hinj : ∀ e ∈ R, ∀ f ∈ R, e.start = f.start → e = f) (hR : 0 < R.card)
    (hN : R.card < 2 ^ N) {η : ℝ} (hη : 0 ≤ η) (a : ℕ)
    (herr : ∀ σ, ∀ h < N, 2 ^ h ≤ (selectedSources R hB σ).card →
      (D σ h).prob x none ≤ η / ((2 : ℝ) ^ h + 1) ^ a) :
    (stage P hB N D).prob x none ≤
      Real.exp (-(((R.card : ℝ) / B) / 8)) + 4 ^ a * η / ((R.card : ℝ) / B) ^ a := by
  rw [stage, afterMask_prob]
  refine premature_no_le R hB hRP hinj hR _ hη a (fun σ => Preparation.prob_le_one _ x none) ?_
  intro σ hσ
  rw [guarded_eq_cascade P hB N D σ (selectedCarrier_ne_empty_of_pos hσ)]
  exact cascade_false_no N (D σ) x hσ ((Finset.card_filter_le R _).trans_lt hN) hη a (herr σ)

/-- A stage says YES with probability at most `s / B + V / (B W) + 2 η`, where `V / B` bounds
the average selected volume and the detectors are promised on masks selecting no source with
volume at most `W`. -/
theorem stage_prob_some_le (P : Finset ℕ) {B : ℕ} (hB : 0 < B) (N : ℕ)
    (D : Mask P B → ℕ → Preparation I S (Option Unit)) (x : I → S)
    (R : Finset Hull) (hRP : ∀ e ∈ R, e.start ∈ P)
    (vol : Mask P B → ℝ) {V W η : ℝ} (hvol0 : ∀ σ, 0 ≤ vol σ)
    (hvol : stratifiedAverage vol ≤ V / B) (hW : 0 < W) (hη : 0 ≤ η) {a : ℕ} (ha : 1 ≤ a)
    (herr : ∀ σ, (selectedSources R hB σ).card = 0 → vol σ ≤ W →
      ∀ h < N, (D σ h).prob x (some ()) ≤ η / ((2 : ℝ) ^ h + 1) ^ a) :
    (stage P hB N D).prob x (some ()) ≤ (R.card : ℝ) / B + V / (B * W) + 2 * η := by
  rw [stage, afterMask_prob]
  have hpt : ∀ σ : Mask P B,
      (guardedFinder P hB none (fun σ => cascade N (D σ)) σ).prob x (some ()) ≤
        ((if 0 < (selectedSources R hB σ).card then 1 else 0) +
          (if W < vol σ then 1 else 0)) + 2 * η := by
    intro σ
    have hi1 : (0 : ℝ) ≤ if 0 < (selectedSources R hB σ).card then 1 else 0 := by
      split_ifs <;> norm_num
    have hi2 : (0 : ℝ) ≤ if W < vol σ then 1 else 0 := by
      split_ifs <;> norm_num
    by_cases hgood : (selectedSources R hB σ).card = 0 ∧ vol σ ≤ W
    · have hyes : (guardedFinder P hB none (fun σ => cascade N (D σ)) σ).prob x (some ()) ≤
          2 * η := by
        by_cases he : selectedCarrier P hB σ = ∅
        · rw [guardedFinder, ite_eq_left he, Preparation.pure_prob]
          simp only [reduceCtorEq, ite_false]
          linarith
        · rw [guarded_eq_cascade P hB N D σ he]
          exact cascade_false_yes N (D σ) x hη ha (herr σ hgood.1 hgood.2)
      linarith
    · have h1 := Preparation.prob_le_one
        (guardedFinder P hB none (fun σ => cascade N (D σ)) σ) x (some ())
      have hind : (1 : ℝ) ≤ (if 0 < (selectedSources R hB σ).card then 1 else 0) +
          (if W < vol σ then 1 else 0) := by
        rcases not_and_or.mp hgood with h | h
        · rw [ite_eq_left (Nat.pos_of_ne_zero h)]
          linarith
        · rw [ite_eq_left (lt_of_not_ge h)]
          linarith
      linarith
  have hmk : stratifiedAverage vol / W ≤ V / (B * W) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hvol hW.le
  calc
    _ ≤ stratifiedAverage (fun σ : Mask P B =>
        ((if 0 < (selectedSources R hB σ).card then (1 : ℝ) else 0) +
          (if W < vol σ then 1 else 0)) + 2 * η) := stratifiedAverage_mono hpt
    _ = stratifiedAverage (fun σ : Mask P B =>
          if 0 < (selectedSources R hB σ).card then (1 : ℝ) else 0) +
        stratifiedAverage (fun σ => if W < vol σ then (1 : ℝ) else 0) + 2 * η := by
      rw [stratifiedAverage_add (fun σ : Mask P B =>
          (if 0 < (selectedSources R hB σ).card then (1 : ℝ) else 0) +
            (if W < vol σ then 1 else 0)) (fun _ => 2 * η),
        stratifiedAverage_add, stratifiedAverage_const hB]
    _ ≤ (R.card : ℝ) / B + stratifiedAverage vol / W + 2 * η :=
      add_le_add (add_le_add (selectedSources_positive_probability R hB hRP)
        (stratified_markov vol hvol0 W hW)) le_rfl
    _ ≤ _ := by linarith

/-- Expected stage work on an input with `μ = s / B ≥ 2 ^ (j + 1)`: masks selecting fewer than
`μ / 2` sources are charged the uniform bound, the others the cascade bound at threshold
`2 ^ j`. -/
theorem stage_cost_le (P : Finset ℕ) {B : ℕ} (hB : 0 < B) (N : ℕ)
    (D : Mask P B → ℕ → Preparation I S (Option Unit)) (x : I → S)
    (R : Finset Hull) (hRP : ∀ e ∈ R, e.start ∈ P)
    (hinj : ∀ e ∈ R, ∀ f ∈ R, e.start = f.start → e = f)
    {K q η : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q) (hq1 : q < 1) (hη : 0 ≤ η) (a : ℕ)
    (hcap : ∀ σ, ∀ h < N, (D σ h).cost x ≤ K * ((h : ℝ) + 1) * q ^ h)
    (herr : ∀ σ, ∀ h < N, 2 ^ h ≤ (selectedSources R hB σ).card →
      (D σ h).prob x none ≤ η / ((2 : ℝ) ^ h + 1) ^ a)
    {j : ℕ} (hj : j < N) (hjμ : (2 : ℝ) ^ j ≤ ((R.card : ℝ) / B) / 2) :
    (stage P hB N D).cost x ≤
      K / (1 - q) ^ 2 * Real.exp (-(((R.card : ℝ) / B) / 8)) +
        K * (((j : ℝ) + 1) * q ^ j + η / ((2 : ℝ) ^ j + 1) ^ a) / (1 - q) ^ 2 := by
  rw [stage, afterMask_cost]
  have hq0 : 0 < 1 - q := by linarith
  refine average_le_of_concentrated R hB hRP hinj _ (by positivity) (by positivity)
    (fun σ => guarded_cost_le P hB N D x σ hK hq hq1 (hcap σ)) ?_
  intro σ hσ
  have hjc : 2 ^ j ≤ (selectedSources R hB σ).card := by
    have hr : ((2 ^ j : ℕ) : ℝ) ≤ ((selectedSources R hB σ).card : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hr
  have hpos : 0 < (selectedSources R hB σ).card :=
    lt_of_lt_of_le (Nat.two_pow_pos j) hjc
  rw [guarded_eq_cascade P hB N D σ (selectedCarrier_ne_empty_of_pos hpos)]
  exact cascade_cost_geometric N (D σ) x hK hq hq1 (hcap σ) hj (herr σ j hj hjc)

/-- The scale estimator: stage `i < M` uses a fresh mask at block size `2 ^ i`; the procedure
stops at the first NO. Label `0` is EMPTY (NO at `B = 1`), label `i` with `0 < i < M` reports
the scale `2 ^ i`, and label `M` is FAIL (every stage said YES). -/
noncomputable def scaleEstimator (P : Finset ℕ) (M N : ℕ)
    (D : (i : Fin M) → Mask P (2 ^ i.val) → ℕ → Preparation I S (Option Unit)) :
    Preparation I S (Fin (M + 1)) :=
  firstNoPreparation M (fun i => stage P (Nat.two_pow_pos i.val) N (D i))

/-- The total expected work of scale estimation is at most the sum of the stage work. -/
theorem scaleEstimator_cost_le (P : Finset ℕ) (M N : ℕ)
    (D : (i : Fin M) → Mask P (2 ^ i.val) → ℕ → Preparation I S (Option Unit)) (x : I → S) :
    (scaleEstimator P M N D).cost x ≤
      ∑ i : Fin M, (stage P (Nat.two_pow_pos i.val) N (D i)).cost x :=
  firstNoPreparation_cost_le M _ x

/-- EMPTY is output only after a NO at `B = 1`, where every source is selected. On an input with
`s ≥ 1` sources its probability is at most `2 ^ a η / (s + 1) ^ a`. -/
theorem scaleEstimator_empty_le (P : Finset ℕ) (M N : ℕ) (hM : 0 < M)
    (D : (i : Fin M) → Mask P (2 ^ i.val) → ℕ → Preparation I S (Option Unit)) (x : I → S)
    (R : Finset Hull) (hRP : ∀ e ∈ R, e.start ∈ P)
    (hR : 1 ≤ R.card) (hN : R.card < 2 ^ N) {η : ℝ} (hη : 0 ≤ η) (a : ℕ)
    (herr : ∀ σ, ∀ h < N, 2 ^ h ≤ (selectedSources R (Nat.two_pow_pos 0) σ).card →
      (D ⟨0, hM⟩ σ h).prob x none ≤ η / ((2 : ℝ) ^ h + 1) ^ a) :
    (scaleEstimator P M N D).prob x 0 ≤ 2 ^ a * η / ((R.card : ℝ) + 1) ^ a := by
  have h0 : (0 : Fin (M + 1)) = (⟨0, hM⟩ : Fin M).castSucc := Fin.ext rfl
  rw [h0]
  refine (firstNoPreparation_stop_le M _ x ⟨0, hM⟩).trans ?_
  rw [stage, afterMask_prob]
  calc
    _ ≤ stratifiedAverage (fun _ : Mask P (2 ^ 0) => 2 ^ a * η / ((R.card : ℝ) + 1) ^ a) :=
      stratifiedAverage_mono (fun σ => by
        have hsel : selectedSources R (Nat.two_pow_pos 0) σ = R := selectedSources_one P R hRP σ
        have hne : selectedCarrier P (Nat.two_pow_pos 0) σ ≠ ∅ :=
          selectedCarrier_ne_empty_of_pos (R := R) (by rw [hsel]; omega)
        rw [guarded_eq_cascade P (Nat.two_pow_pos 0) N (D ⟨0, hM⟩) σ hne]
        exact cascade_false_no N (D ⟨0, hM⟩ σ) x hR hN hη a
          (fun h hh h2 => herr σ h hh (by rw [hsel]; exact h2)))
    _ = _ := stratifiedAverage_const (Nat.two_pow_pos 0) _

/-- Early stops: stopping before scale `2 ^ r` has probability at most the sum of the
premature bounds `exp (-μ_i / 8) + 4 ^ a η / μ_i ^ a`, `μ_i = s / 2 ^ i`, over `i < r`. -/
theorem scaleEstimator_early_le (P : Finset ℕ) (M N : ℕ)
    (D : (i : Fin M) → Mask P (2 ^ i.val) → ℕ → Preparation I S (Option Unit)) (x : I → S)
    (R : Finset Hull) (hRP : ∀ e ∈ R, e.start ∈ P)
    (hinj : ∀ e ∈ R, ∀ f ∈ R, e.start = f.start → e = f) (hR : 0 < R.card)
    (hN : R.card < 2 ^ N) {η : ℝ} (hη : 0 ≤ η) (a : ℕ)
    (herr : ∀ i : Fin M, ∀ σ, ∀ h < N,
      2 ^ h ≤ (selectedSources R (Nat.two_pow_pos i.val) σ).card →
        (D i σ h).prob x none ≤ η / ((2 : ℝ) ^ h + 1) ^ a)
    (r : ℕ) (hr : r ≤ M) :
    prepEventMass (scaleEstimator P M N D) x (fun i => i.val < r) ≤
      ∑ i ∈ Finset.range r, (Real.exp (-(((R.card : ℝ) / 2 ^ i) / 8)) +
        4 ^ a * η / ((R.card : ℝ) / 2 ^ i) ^ a) := by
  set f : ℕ → ℝ := fun i => Real.exp (-(((R.card : ℝ) / 2 ^ i) / 8)) +
    4 ^ a * η / ((R.card : ℝ) / 2 ^ i) ^ a with hf
  calc
    _ ≤ ∑ i : Fin M, if i.val < r then
          (stage P (Nat.two_pow_pos i.val) N (D i)).prob x none else 0 :=
      firstNoPreparation_early_le M r hr _ x
    _ ≤ ∑ i : Fin M, if i.val < r then f i.val else 0 := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · have hs := stage_prob_none_le P (Nat.two_pow_pos i.val) N (D i) x R hRP hinj hR hN hη a
          (herr i)
        rw [Nat.cast_pow, Nat.cast_ofNat] at hs
        exact hs
      · exact le_rfl
    _ = ∑ i ∈ Finset.range M, if i < r then f i else 0 :=
      Fin.sum_univ_eq_sum_range (fun i => if i < r then f i else 0) M
    _ = ∑ i ∈ Finset.range r, f i := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega

/-- Late survival: if from stage `r` on the volume allowances `W_i` satisfy
`V / (2 ^ i W_i) ≤ φ`, surviving the `m` stages `r, …, r + m - 1` has probability at most
`(s / 2 ^ r + φ + 2 η) ^ m`. -/
theorem scaleEstimator_late_le (P : Finset ℕ) (M N : ℕ)
    (D : (i : Fin M) → Mask P (2 ^ i.val) → ℕ → Preparation I S (Option Unit)) (x : I → S)
    (R : Finset Hull) (hRP : ∀ e ∈ R, e.start ∈ P)
    (vol : (i : Fin M) → Mask P (2 ^ i.val) → ℝ) (Wa : Fin M → ℝ) {V φ η : ℝ}
    (hvol0 : ∀ i σ, 0 ≤ vol i σ) (hvol : ∀ i, stratifiedAverage (vol i) ≤ V / 2 ^ i.val)
    (hWa : ∀ i, 0 < Wa i) (hφ : ∀ i, V / (2 ^ i.val * Wa i) ≤ φ) (hη : 0 ≤ η)
    {a : ℕ} (ha : 1 ≤ a)
    (herr : ∀ i : Fin M, ∀ σ, (selectedSources R (Nat.two_pow_pos i.val) σ).card = 0 →
      vol i σ ≤ Wa i → ∀ h < N, (D i σ h).prob x (some ()) ≤ η / ((2 : ℝ) ^ h + 1) ^ a)
    (r m : ℕ) (hrm : r + m ≤ M) :
    prepEventMass (scaleEstimator P M N D) x (fun i => r + m ≤ i.val) ≤
      ((R.card : ℝ) / 2 ^ r + φ + 2 * η) ^ m := by
  have hP : ∀ i : Fin m, (stage P (Nat.two_pow_pos ((Fin.natAdd r i).castLE hrm).val) N
      (D ((Fin.natAdd r i).castLE hrm))).prob x (some ()) ≤
        (R.card : ℝ) / 2 ^ r + φ + 2 * η := by
    intro i
    set k : Fin M := (Fin.natAdd r i).castLE hrm with hk
    have hkv : k.val = r + i.val := rfl
    have hvk : stratifiedAverage (vol k) ≤ V / ((2 ^ k.val : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact hvol k
    have hs := stage_prob_some_le P (Nat.two_pow_pos k.val) N (D k) x R hRP (vol k)
      (hvol0 k) hvk (hWa k) hη ha (herr k)
    rw [Nat.cast_pow, Nat.cast_ofNat] at hs
    have hr : (R.card : ℝ) / 2 ^ k.val ≤ (R.card : ℝ) / 2 ^ r :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    linarith [hφ k]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [pow_zero]
    exact (prepEventMass_bounds _ x _).2
  · have hρ : 0 ≤ (R.card : ℝ) / 2 ^ r + φ + 2 * η :=
      (Preparation.prob_nonneg _ x _).trans (hP ⟨0, hm⟩)
    exact firstNoPreparation_survive_suffix_le r m M hrm _ x hρ hP

/-- The stopping label lies in `[r, t)` except for the early stops before `r` and the survival
through `t`. -/
theorem scaleEstimator_good_range (P : Finset ℕ) (M N : ℕ)
    (D : (i : Fin M) → Mask P (2 ^ i.val) → ℕ → Preparation I S (Option Unit)) (x : I → S)
    (r t : ℕ) (hr : r ≤ t) (ht : t ≤ M) :
    1 - (∑ i : Fin M, if i.val < r then
        (stage P (Nat.two_pow_pos i.val) N (D i)).prob x none else 0) -
      prepEventMass (scaleEstimator P M N D) x (fun i => t ≤ i.val) ≤
    prepEventMass (scaleEstimator P M N D) x (fun i => r ≤ i.val ∧ i.val < t) :=
  firstNoPreparation_range_ge r t M hr ht _ x

/-! ### Native detectors and deterministic stage caps -/

/-- The native procedure after mask `σ`: a query-free NO on an empty selected base, otherwise
the native cascade of the detectors supplied for `σ`. -/
noncomputable def nativeBranch (P : Finset ℕ) {B : ℕ} (hB : 0 < B) (N : ℕ)
    (T : Mask P B → ℕ → OTrial I S Unit) (σ : Mask P B) : OTrial I S Unit :=
  if selectedCarrier P hB σ = ∅ then OTrial.never else nativeCascade N (T σ)

/-- Deterministic stage cap: with native detector budgets at most `K (h + 1) q ^ h`, every
execution after every mask makes at most `K / (1 - q) ^ 2` queries. Sampling the mask makes
none. -/
theorem nativeBranch_cap (P : Finset ℕ) {B : ℕ} (hB : 0 < B) (N : ℕ)
    (T : Mask P B → ℕ → OTrial I S Unit) {K q : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q) (hq1 : q < 1)
    (hT : ∀ σ, ∀ h < N, ((T σ h).q : ℝ) ≤ K * ((h : ℝ) + 1) * q ^ h) (σ : Mask P B) :
    ((nativeBranch P hB N T σ).q : ℝ) ≤ K / (1 - q) ^ 2 := by
  unfold nativeBranch
  split_ifs
  · change ((0 : ℕ) : ℝ) ≤ _
    have : 0 < 1 - q := by linarith
    push_cast
    positivity
  · exact nativeCascade_cap N (T σ) hK hq hq1 (hT σ)

/-- After each mask, the stage of the native detectors has exactly the native outcome law. -/
theorem stage_ofTrial_prob (P : Finset ℕ) {B : ℕ} (hB : 0 < B) (N : ℕ)
    (T : Mask P B → ℕ → OTrial I S Unit) (x : I → S) (o : Option Unit) :
    (stage P hB N (fun σ h => Preparation.ofTrial (T σ h))).prob x o =
      stratifiedAverage (fun σ => (nativeBranch P hB N T σ).pr x o) := by
  rw [stage, afterMask_prob]
  congr 1
  funext σ
  unfold guardedFinder nativeBranch
  split_ifs
  · rw [Preparation.pure_prob]
    rcases o with _ | ⟨⟨⟩⟩
    · simp [OTrial.pr_never_none]
    · simp [OTrial.pr_never_some]
  · exact cascade_ofTrial_prob N (T σ) x o

/-- The expected work of the stage of the native detectors is at most the average native
budget over the masks. -/
theorem stage_ofTrial_cost_le (P : Finset ℕ) {B : ℕ} (hB : 0 < B) (N : ℕ)
    (T : Mask P B → ℕ → OTrial I S Unit) (x : I → S) :
    (stage P hB N (fun σ h => Preparation.ofTrial (T σ h))).cost x ≤
      stratifiedAverage (fun σ => ((nativeBranch P hB N T σ).q : ℝ)) := by
  rw [stage, afterMask_cost]
  apply stratifiedAverage_mono
  intro σ
  unfold guardedFinder nativeBranch
  split_ifs
  · change (0 : ℝ) ≤ _
    positivity
  · exact cascade_ofTrial_cost_le N (T σ) x

end MonoidProduct.Jones.ScaleEstimation
