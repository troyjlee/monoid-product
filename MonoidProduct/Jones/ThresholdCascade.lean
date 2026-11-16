/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Dyck.M2.FirstNoPrefix
import MonoidProduct.Dyck.M2.ScalarThresholdSchedule

/-!
# Descending dyadic threshold cascades

The source sampler of the Jones manuscript runs promise detectors at descending dyadic
thresholds and accepts on the first YES (`lem:sampler`, paragraph "One volume allowance").
Here the detectors are arbitrary supplied retained-history preparations: `D h` tests threshold
`2 ^ h`, and its label `some ()` means YES, `none` means NO. The cascade `cascade N D` tests
`h = N - 1, …, 0` in that order, stops at the first YES, and otherwise answers NO. It is built
from the generic first-NO stopping procedure, so every history, including erroneous answers of
earlier detectors, is retained.

No promise is built into the statements. They hold at each input separately: a positive input
enters through a false-NO bound for one detector, a negative input through false-YES bounds for
all of them. The manuscript's positive inputs have selected count `u ≥ 1`; the first threshold
`2 ^ j ≤ u` is then promised whatever the volume, and

* the larger thresholds are paid at most once each and their caps form a geometric sum;
* every smaller threshold is reached only after a NO at `2 ^ j`, so its false-NO probability
  pays for all later work (`cascade_cost_split`, `cascade_cost_geometric`);
* the cascade answers NO with probability at most that of `D j` (`cascade_false_no`).

On a negative input the probability of YES is at most the sum of the detector errors
(`cascade_false_yes`).

`Preparation.cost` is an expected load, not a worst-case query count, so bounds on it
(`cascade_cost_le`, `cascade_cost_uniform`, `cascade_cost_geometric`) are expected-work
bounds. Deterministic caps are stated for native detectors, actual capped quantum algorithms
`T h : OTrial I S Unit` with fixed query budgets. `nativeCascade N T` is the native
first-success circuit. Its budget is the sum of the detector budgets (`nativeCascade_queries`)
and is at most `K / (1 - q) ^ 2` for detector budgets `K (h + 1) q ^ h` (`nativeCascade_cap`).
This bounds every execution on every input. The retained-history cascade of the native
detectors has exactly the native outcome law (`cascade_ofTrial_prob`), and its expected work
is at most that budget (`cascade_ofTrial_cost_le`).
-/

namespace MonoidProduct.Jones.ThresholdCascade

open QuantumQueryComplexity MonoidProduct.Infix.CappedQueryStopped MonoidProduct.M2
open scoped BigOperators

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

/-- Exchange YES and NO. A detector's YES becomes the stopping label `none` of
`firstNoPreparation`. -/
def swapAnswer : Option Unit → Option Unit
  | none => some ()
  | some _ => none

/-- Stage `i` of a cascade with `N` stages tests threshold `2 ^ (N - 1 - i)`. -/
def stageExponent (N : ℕ) (i : Fin N) : ℕ := N - 1 - i.val

/-- The descending threshold cascade: test `D (N - 1), …, D 0`, stop at the first YES and
answer YES; answer NO when every detector said NO. -/
noncomputable def cascade (N : ℕ) (D : ℕ → Preparation I S (Option Unit)) :
    Preparation I S (Option Unit) :=
  (firstNoPreparation N (fun i => (D (stageExponent N i)).relabel swapAnswer)).relabel
    (fun i => if (i : ℕ) < N then some () else none)

omit [DecidableEq I] [Fintype S] in
/-- The tail of the stage family of `N + 1` stages is the stage family of `N` stages. -/
private theorem stage_tail (N : ℕ) (D : ℕ → Preparation I S (Option Unit)) :
    (fun j : Fin N => (D (stageExponent (N + 1) j.succ)).relabel swapAnswer) =
      fun j => (D (stageExponent N j)).relabel swapAnswer := by
  funext j
  congr 2
  simp only [stageExponent, Fin.val_succ]
  omega

/-- Relabelling keeps the cost of the stopping procedure. -/
private theorem cascade_cost_def (N : ℕ) (D : ℕ → Preparation I S (Option Unit)) (x : I → S) :
    (cascade N D).cost x =
      (firstNoPreparation N fun i => (D (stageExponent N i)).relabel swapAnswer).cost x :=
  rfl

/-- The cascade's expected work obeys the stopped recurrence at its top threshold. -/
private theorem cascade_cost_succ (N : ℕ) (D : ℕ → Preparation I S (Option Unit))
    (x : I → S) :
    (cascade (N + 1) D).cost x =
      (D N).cost x + (D N).prob x none * (cascade N D).cost x := by
  rw [cascade_cost_def, cascade_cost_def, firstNoPreparation_cost_succ, stage_tail,
    Preparation.relabel_prob, Fintype.sum_option]
  have h0 : stageExponent (N + 1) 0 = N := by simp [stageExponent]
  simp only [h0, swapAnswer, ite_true, reduceCtorEq, ite_false, Finset.sum_const_zero,
    add_zero]
  rfl

/-- The expected work in reach form: threshold `2 ^ h` is paid after NO at every larger one. -/
private theorem cascade_cost_eq (N : ℕ) (D : ℕ → Preparation I S (Option Unit)) (x : I → S) :
    (cascade N D).cost x = ∑ h ∈ Finset.range N,
      (∏ k ∈ Finset.Ico (h + 1) N, (D k).prob x none) * (D h).cost x := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    rfl
  | succ N ih =>
    rw [cascade_cost_succ, ih, Finset.sum_range_succ, Finset.mul_sum]
    simp only [Finset.Ico_self, Finset.prod_empty, one_mul]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro h hh
    rw [Finset.prod_Ico_succ_top (by simpa using hh)]
    ring

/-- A product of numbers in `[0, 1]` is at most any one factor. -/
private theorem prod_le_factor (p : ℕ → ℝ) (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1)
    (s : Finset ℕ) {j : ℕ} (hj : j ∈ s) :
    ∏ k ∈ s, p k ≤ p j := by
  rw [← Finset.mul_prod_erase _ _ hj]
  exact mul_le_of_le_one_right (h0 j) (Finset.prod_le_one₀ (fun k _ => h0 k) (fun k _ => h1 k))

/-- Union bound for complements of numbers in `[0, 1]`. -/
private theorem one_sub_prod_le (a : ℕ → ℝ) (h0 : ∀ h, 0 ≤ a h) (h1 : ∀ h, a h ≤ 1) (N : ℕ) :
    1 - ∏ h ∈ Finset.range N, a h ≤ ∑ h ∈ Finset.range N, (1 - a h) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hP1 : ∏ h ∈ Finset.range N, a h ≤ 1 :=
      Finset.prod_le_one₀ (fun h _ => h0 h) (fun h _ => h1 h)
    have hm := mul_nonneg (sub_nonneg.2 hP1) (sub_nonneg.2 (h1 N))
    nlinarith

/-- The cascade answers NO exactly when every detector does: its NO probability is the
product of theirs. -/
theorem cascade_prob_none (N : ℕ) (D : ℕ → Preparation I S (Option Unit)) (x : I → S) :
    (cascade N D).prob x none = ∏ h ∈ Finset.range N, (D h).prob x none := by
  rw [cascade, Preparation.relabel_prob, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.is_lt, ite_true, reduceCtorEq, ite_false,
    Finset.sum_const_zero, Fin.val_last, lt_self_iff_false, zero_add]
  rw [firstNoPreparation_exhausted]
  simp only [Preparation.relabel_prob, Fintype.sum_option, swapAnswer, ite_true, reduceCtorEq,
    ite_false, Finset.sum_const_zero, add_zero, stageExponent]
  rw [Fin.prod_univ_eq_prod_range (fun k => (D (N - 1 - k)).prob x none) N]
  exact Finset.prod_range_reflect (fun h => (D h).prob x none) N

/-- Any one detector bounds the cascade's NO probability. -/
theorem cascade_prob_none_le (N : ℕ) (D : ℕ → Preparation I S (Option Unit)) (x : I → S)
    {j : ℕ} (hj : j < N) :
    (cascade N D).prob x none ≤ (D j).prob x none := by
  rw [cascade_prob_none]
  exact prod_le_factor (fun h => (D h).prob x none) (fun h => (D h).prob_nonneg x none)
    (fun h => (D h).prob_le_one x none) _ (Finset.mem_range.2 hj)

/-- The cascade answers YES with probability at most the sum of the detectors' YES
probabilities. -/
theorem cascade_prob_some_le (N : ℕ) (D : ℕ → Preparation I S (Option Unit)) (x : I → S) :
    (cascade N D).prob x (some ()) ≤ ∑ h ∈ Finset.range N, (D h).prob x (some ()) := by
  have hc (P : Preparation I S (Option Unit)) : P.prob x (some ()) = 1 - P.prob x none := by
    have h := P.sum_prob x
    rw [Fintype.sum_option] at h
    simp only [Finset.univ_unique, Finset.sum_singleton] at h
    linarith
  rw [hc, cascade_prob_none]
  simp only [hc (D _)]
  exact one_sub_prod_le (fun h => (D h).prob x none) (fun h => (D h).prob_nonneg x none)
    (fun h => (D h).prob_le_one x none) N

/-- Stopping never costs more than running every detector. -/
theorem cascade_cost_le (N : ℕ) (D : ℕ → Preparation I S (Option Unit)) (x : I → S) :
    (cascade N D).cost x ≤ ∑ h ∈ Finset.range N, (D h).cost x := by
  rw [cascade_cost_eq]
  apply Finset.sum_le_sum
  intro h _
  exact mul_le_of_le_one_left ((D h).cost_nonneg x)
    (Finset.prod_le_one₀ (fun k _ => (D k).prob_nonneg x none)
      (fun k _ => (D k).prob_le_one x none))

/-- The thresholds `2 ^ h` with `h ≥ j` are paid at most once each. Every smaller threshold
is reached only after a NO at `2 ^ j`, so its work is weighted by that probability. No
independence beyond the retained-history composition is used. -/
theorem cascade_cost_split (N : ℕ) (D : ℕ → Preparation I S (Option Unit)) (x : I → S)
    {j : ℕ} (hj : j < N) :
    (cascade N D).cost x ≤ ∑ h ∈ Finset.Ico j N, (D h).cost x +
      (D j).prob x none * ∑ h ∈ Finset.range j, (D h).cost x := by
  rw [cascade_cost_eq, ← Finset.sum_range_add_sum_Ico _ hj.le, add_comm, Finset.mul_sum]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro h _
    exact mul_le_of_le_one_left ((D h).cost_nonneg x)
      (Finset.prod_le_one₀ (fun k _ => (D k).prob_nonneg x none)
        (fun k _ => (D k).prob_le_one x none))
  · apply Finset.sum_le_sum
    intro h hh
    have hjm : j ∈ Finset.Ico (h + 1) N := by
      simp only [Finset.mem_Ico]
      exact ⟨Finset.mem_range.1 hh, hj⟩
    exact mul_le_mul_of_nonneg_right
      (prod_le_factor (fun k => (D k).prob x none) (fun k => (D k).prob_nonneg x none)
        (fun k => (D k).prob_le_one x none) _ hjm) ((D h).cost_nonneg x)

/-- Uniform expected-work bound: if the detectors' expected costs at this input are at most
`K (h + 1) q ^ h`, the cascade's expected work is at most `K / (1 - q) ^ 2`, whatever the
number of thresholds. This bounds `Preparation.cost`, not every execution; the deterministic
cap of native detectors is `nativeCascade_cap`. -/
theorem cascade_cost_uniform (N : ℕ) (D : ℕ → Preparation I S (Option Unit)) (x : I → S)
    {K q : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q) (hq1 : q < 1)
    (hcap : ∀ h < N, (D h).cost x ≤ K * ((h : ℝ) + 1) * q ^ h) :
    (cascade N D).cost x ≤ K / (1 - q) ^ 2 := by
  calc (cascade N D).cost x ≤ ∑ h ∈ Finset.range N, (D h).cost x := cascade_cost_le N D x
    _ ≤ ∑ h ∈ Finset.range N, K * (((h : ℝ) + 1) * q ^ h) := by
      apply Finset.sum_le_sum
      intro h hh
      rw [← mul_assoc]
      exact hcap h (Finset.mem_range.1 hh)
    _ = K * ∑ h ∈ Finset.range N, ((h : ℝ) + 1) * q ^ h := by rw [Finset.mul_sum]
    _ ≤ K * (1 / (1 - q) ^ 2) :=
      mul_le_mul_of_nonneg_left (threshold_arithmetic_geometric_sum_le q hq hq1 N) hK
    _ = K / (1 - q) ^ 2 := by ring

/-- Expected work on a positive input: if the detector at threshold `2 ^ j` has false NO at
most `ε`, the work is at most `K ((j + 1) q ^ j + ε) / (1 - q) ^ 2`. -/
theorem cascade_cost_geometric (N : ℕ) (D : ℕ → Preparation I S (Option Unit)) (x : I → S)
    {K q ε : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q) (hq1 : q < 1)
    (hcap : ∀ h < N, (D h).cost x ≤ K * ((h : ℝ) + 1) * q ^ h)
    {j : ℕ} (hj : j < N) (hε : (D j).prob x none ≤ ε) :
    (cascade N D).cost x ≤ K * (((j : ℝ) + 1) * q ^ j + ε) / (1 - q) ^ 2 := by
  have hε0 : 0 ≤ ε := ((D j).prob_nonneg x none).trans hε
  obtain ⟨M, rfl⟩ : ∃ M, N = j + M := ⟨N - j, by omega⟩
  rw [cascade_cost_eq]
  refine le_trans (Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left
    (hcap h (Finset.mem_range.1 hh))
    (Finset.prod_nonneg fun k _ => (D k).prob_nonneg x none)) ?_
  apply threshold_expected_cap_le q K ε j M _ hq hq1 hK hε0
  · intro h
    exact Finset.prod_le_one₀ (fun k _ => (D k).prob_nonneg x none)
      (fun k _ => (D k).prob_le_one x none)
  · intro h hh
    have hjm : j ∈ Finset.Ico (h + 1) (j + M) := by
      simp only [Finset.mem_Ico]
      exact ⟨hh, hj⟩
    exact (prod_le_factor (fun k => (D k).prob x none) (fun k => (D k).prob_nonneg x none)
      (fun k => (D k).prob_le_one x none) _ hjm).trans hε

/-- The largest dyadic threshold `2 ^ j ≤ u` has error `η / (2 ^ j + 1) ^ a`, which is at
most `2 ^ a η / (u + 1) ^ a`. -/
theorem dyadic_error_le {u : ℕ} (hu : 1 ≤ u) {η : ℝ} (hη : 0 ≤ η) (a : ℕ) :
    η / ((2 : ℝ) ^ Nat.log 2 u + 1) ^ a ≤ 2 ^ a * η / ((u : ℝ) + 1) ^ a := by
  have hu0 : u ≠ 0 := by omega
  set m : ℕ := Nat.log 2 u with hm
  have hmu : 2 ^ m ≤ u := Nat.pow_log_le_self 2 hu0
  have hum : u < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) u
  have hle : (u : ℝ) + 1 ≤ 2 * ((2 : ℝ) ^ m + 1) := by
    have h1 : u + 1 ≤ 2 * 2 ^ m := by rw [pow_succ] at hum; omega
    have h2 : ((u + 1 : ℕ) : ℝ) ≤ ((2 * 2 ^ m : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m + 1 := by positivity
  calc η / ((2 : ℝ) ^ m + 1) ^ a = 2 ^ a * η / (2 * ((2 : ℝ) ^ m + 1)) ^ a := by
        rw [mul_pow]
        field_simp
    _ ≤ 2 ^ a * η / ((u : ℝ) + 1) ^ a := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact pow_le_pow_left₀ (by positivity) hle a

/-- False NO on a positive input with selected count `1 ≤ u < 2 ^ N`, when every threshold
`2 ^ h ≤ u` is promised with error `η / (2 ^ h + 1) ^ a`. -/
theorem cascade_false_no (N : ℕ) (D : ℕ → Preparation I S (Option Unit)) (x : I → S)
    {u : ℕ} (hu : 1 ≤ u) (huN : u < 2 ^ N) {η : ℝ} (hη : 0 ≤ η) (a : ℕ)
    (herr : ∀ h < N, 2 ^ h ≤ u → (D h).prob x none ≤ η / ((2 : ℝ) ^ h + 1) ^ a) :
    (cascade N D).prob x none ≤ 2 ^ a * η / ((u : ℝ) + 1) ^ a := by
  have hu0 : u ≠ 0 := by omega
  have hj : Nat.log 2 u < N := Nat.log_lt_of_lt_pow hu0 huN
  calc (cascade N D).prob x none ≤ (D (Nat.log 2 u)).prob x none := cascade_prob_none_le N D x hj
    _ ≤ η / ((2 : ℝ) ^ Nat.log 2 u + 1) ^ a := herr _ hj (Nat.pow_log_le_self 2 hu0)
    _ ≤ 2 ^ a * η / ((u : ℝ) + 1) ^ a := dyadic_error_le hu hη a

/-- False YES on a negative input, when every detector has YES probability at most
`η / (2 ^ h + 1) ^ a` with `a ≥ 1`: the errors sum to at most `2 η`. -/
theorem cascade_false_yes (N : ℕ) (D : ℕ → Preparation I S (Option Unit)) (x : I → S)
    {η : ℝ} (hη : 0 ≤ η) {a : ℕ} (ha : 1 ≤ a)
    (herr : ∀ h < N, (D h).prob x (some ()) ≤ η / ((2 : ℝ) ^ h + 1) ^ a) :
    (cascade N D).prob x (some ()) ≤ 2 * η := by
  calc (cascade N D).prob x (some ()) ≤ ∑ h ∈ Finset.range N, (D h).prob x (some ()) :=
        cascade_prob_some_le N D x
    _ ≤ ∑ h ∈ Finset.range N, η * (1 / 2) ^ h := by
      apply Finset.sum_le_sum
      intro h hh
      refine (herr h (Finset.mem_range.1 hh)).trans ?_
      have hp : (2 : ℝ) ^ h ≤ ((2 : ℝ) ^ h + 1) ^ a :=
        (le_add_of_nonneg_right zero_le_one).trans
          (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) (by omega))
      calc η / ((2 : ℝ) ^ h + 1) ^ a ≤ η / (2 : ℝ) ^ h :=
            div_le_div_of_nonneg_left hη (by positivity) hp
        _ = η * (1 / 2) ^ h := by rw [one_div_pow, mul_one_div]
    _ = η * ∑ h ∈ Finset.range N, ((1 : ℝ) / 2) ^ h := by rw [Finset.mul_sum]
    _ ≤ η * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le N) hη
    _ = 2 * η := by ring

/-! ### Native detectors and deterministic caps -/

/-- Native detector trials in the cascade's order: `T (N - 1), …, T 0`. -/
noncomputable def cascadeTrials (T : ℕ → OTrial I S Unit) : ℕ → List (OTrial I S Unit)
  | 0 => []
  | N + 1 => T N :: cascadeTrials T N

/-- The native cascade: an actual capped quantum algorithm that runs the native detectors at
descending thresholds and stops at the first YES (`some ()`). -/
noncomputable def nativeCascade (N : ℕ) (T : ℕ → OTrial I S Unit) : OTrial I S Unit :=
  OTrial.firstOf (cascadeTrials T N)

/-- The native cascade's query budget, which bounds every execution, is the sum of the
detector budgets. -/
theorem nativeCascade_queries (N : ℕ) (T : ℕ → OTrial I S Unit) :
    (nativeCascade N T).q = ∑ h ∈ Finset.range N, (T h).q := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change (T N).q + (nativeCascade N T).q = _
    rw [ih, Finset.sum_range_succ]
    omega

/-- Deterministic cap: with detector budgets at most `K (h + 1) q ^ h`, every execution of the
native cascade on every input makes at most `K / (1 - q) ^ 2` queries. -/
theorem nativeCascade_cap (N : ℕ) (T : ℕ → OTrial I S Unit) {K q : ℝ} (hK : 0 ≤ K)
    (hq : 0 ≤ q) (hq1 : q < 1) (hT : ∀ h < N, ((T h).q : ℝ) ≤ K * ((h : ℝ) + 1) * q ^ h) :
    ((nativeCascade N T).q : ℝ) ≤ K / (1 - q) ^ 2 := by
  rw [nativeCascade_queries]
  push_cast
  calc ∑ h ∈ Finset.range N, ((T h).q : ℝ)
      ≤ ∑ h ∈ Finset.range N, K * (((h : ℝ) + 1) * q ^ h) := by
        apply Finset.sum_le_sum
        intro h hh
        rw [← mul_assoc]
        exact hT h (Finset.mem_range.1 hh)
    _ = K * ∑ h ∈ Finset.range N, ((h : ℝ) + 1) * q ^ h := by rw [Finset.mul_sum]
    _ ≤ K * (1 / (1 - q) ^ 2) :=
      mul_le_mul_of_nonneg_left (threshold_arithmetic_geometric_sum_le q hq hq1 N) hK
    _ = K / (1 - q) ^ 2 := by ring

/-- The native cascade answers NO exactly when every native detector does. -/
private theorem nativeCascade_pr_none (N : ℕ) (T : ℕ → OTrial I S Unit) (x : I → S) :
    (nativeCascade N T).pr x none = ∏ h ∈ Finset.range N, (T h).pr x none := by
  induction N with
  | zero => exact OTrial.pr_never_none x
  | succ N ih =>
    change ((T N).orElse (nativeCascade N T)).pr x none = _
    rw [OTrial.pr_orElse_none, ih, Finset.prod_range_succ, mul_comm]

/-- The retained-history cascade of the native detectors has exactly the native cascade's
outcome law. -/
theorem cascade_ofTrial_prob (N : ℕ) (T : ℕ → OTrial I S Unit) (x : I → S) (o : Option Unit) :
    (cascade N (fun h => Preparation.ofTrial (T h))).prob x o = (nativeCascade N T).pr x o := by
  have hnone : (cascade N (fun h => Preparation.ofTrial (T h))).prob x none =
      (nativeCascade N T).pr x none := by
    rw [cascade_prob_none, nativeCascade_pr_none]
    exact Finset.prod_congr rfl (fun h _ => Preparation.ofTrial_prob (T h) x none)
  rcases o with _ | ⟨⟨⟩⟩
  · exact hnone
  · have h1 := (cascade N (fun h => Preparation.ofTrial (T h))).sum_prob x
    have h2 := (nativeCascade N T).sum_pr x
    rw [Fintype.sum_option] at h1 h2
    simp only [Finset.univ_unique, Finset.sum_singleton] at h1 h2
    change _ + _ = (1 : ℝ) at h1 h2
    linarith

/-- The expected work of the retained-history cascade never exceeds the native budget. -/
theorem cascade_ofTrial_cost_le (N : ℕ) (T : ℕ → OTrial I S Unit) (x : I → S) :
    (cascade N (fun h => Preparation.ofTrial (T h))).cost x ≤ (nativeCascade N T).q := by
  calc (cascade N (fun h => Preparation.ofTrial (T h))).cost x
      ≤ ∑ h ∈ Finset.range N, (Preparation.ofTrial (T h)).cost x := cascade_cost_le N _ x
    _ = ∑ h ∈ Finset.range N, ((T h).q : ℝ) := rfl
    _ = (nativeCascade N T).q := by rw [nativeCascade_queries]; push_cast; rfl

end MonoidProduct.Jones.ThresholdCascade
