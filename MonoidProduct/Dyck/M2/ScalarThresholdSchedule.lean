import MonoidProduct.Dyck.M2.ProfileRoot
import Mathlib.Analysis.SpecificLimits.Basic

set_option linter.style.header false

/-!
# Finite descending threshold schedules

At threshold `2^h`, an amplified promise detector has cap proportional to
`(h+1) q^h`, with `q=2^(-1/4)`. The schedule runs larger thresholds first.
Once one threshold is promised positive, all smaller-threshold costs are
weighted by that detector's false-negative probability. The statements use
finite sums, so the implemented detector retains a finite deterministic cap.
-/

namespace MonoidProduct.M2
open scoped BigOperators

/-- The amplified geometric cap profile has a finite total, independent of
the number of thresholds. -/
theorem threshold_arithmetic_geometric_hasSum (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun h : ℕ => ((h : ℝ) + 1) * q ^ h) (1 / (1 - q) ^ 2) := by
  have hn : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hq] using hq1
  have hs := (hasSum_coe_mul_geometric_of_norm_lt_one hn).add
    (hasSum_geometric_of_lt_one hq hq1)
  convert hs using 1
  · ext h
    ring
  · field_simp
    ring

/-- Every finite amplified geometric schedule has a uniform deterministic cap. -/
theorem threshold_arithmetic_geometric_sum_le (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1)
    (N : ℕ) :
    (∑ h ∈ Finset.range N, ((h : ℝ) + 1) * q ^ h) ≤ 1 / (1 - q) ^ 2 := by
  have hs := threshold_arithmetic_geometric_hasSum q hq hq1
  rw [← hs.tsum_eq]
  exact hs.summable.sum_le_tsum _ (fun h _ => by positivity)

/-- The large-threshold prefix is controlled by the cap at its smallest
threshold, up to the same fixed geometric constant. -/
theorem threshold_arithmetic_geometric_tail_le (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1)
    (j N : ℕ) :
    (∑ h ∈ Finset.range N, ((j + h : ℕ) + 1 : ℝ) * q ^ (j + h)) ≤
      ((j : ℝ) + 1) * q ^ j / (1 - q) ^ 2 := by
  have hp : 0 ≤ ((j : ℝ) + 1) * q ^ j := by positivity
  calc
    _ ≤ ∑ h ∈ Finset.range N, (((j : ℝ) + 1) * q ^ j) * (((h : ℝ) + 1) * q ^ h) := by
      apply Finset.sum_le_sum
      intro h _
      rw [pow_add]
      push_cast
      have hm : 0 ≤ (j : ℝ) * h := by positivity
      have ht : 0 ≤ q ^ j * q ^ h := by positivity
      have := mul_nonneg hm ht
      nlinarith
    _ = (((j : ℝ) + 1) * q ^ j) *
        (∑ h ∈ Finset.range N, ((h : ℝ) + 1) * q ^ h) := by rw [Finset.mul_sum]
    _ ≤ (((j : ℝ) + 1) * q ^ j) * (1 / (1 - q) ^ 2) :=
      mul_le_mul_of_nonneg_left (threshold_arithmetic_geometric_sum_le q hq hq1 N) hp
    _ = _ := by ring

/-- A finite descending threshold schedule with a false-negative bound `δ`
at threshold `j` has the advertised input-sensitive expected cap. Reaching a
smaller threshold is the only event charged by `δ`; no independence is assumed. -/
theorem threshold_expected_cap_le (q A δ : ℝ) (j N : ℕ) (reach : ℕ → ℝ)
    (hq : 0 ≤ q) (hq1 : q < 1) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hreach : ∀ h, reach h ≤ 1) (hlater : ∀ h, h < j → reach h ≤ δ) :
    (∑ h ∈ Finset.range (j + N), reach h * (A * ((h : ℝ) + 1) * q ^ h)) ≤
      A * (((j : ℝ) + 1) * q ^ j + δ) / (1 - q) ^ 2 := by
  rw [Finset.sum_range_add]
  have hsmall : (∑ h ∈ Finset.range j, reach h * (A * ((h : ℝ) + 1) * q ^ h)) ≤
      A * δ / (1 - q) ^ 2 := by
    calc
      _ ≤ ∑ h ∈ Finset.range j, δ * (A * ((h : ℝ) + 1) * q ^ h) := by
        apply Finset.sum_le_sum
        intro h hh
        exact mul_le_mul_of_nonneg_right (hlater h (Finset.mem_range.1 hh)) (by positivity)
      _ = A * δ * (∑ h ∈ Finset.range j, ((h : ℝ) + 1) * q ^ h) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        ring
      _ ≤ A * δ * (1 / (1 - q) ^ 2) :=
        mul_le_mul_of_nonneg_left (threshold_arithmetic_geometric_sum_le q hq hq1 j)
          (mul_nonneg hA hδ)
      _ = _ := by ring
  have hlarge : (∑ h ∈ Finset.range N,
      reach (j + h) * (A * ((j + h : ℕ) + 1 : ℝ) * q ^ (j + h))) ≤
        A * (((j : ℝ) + 1) * q ^ j) / (1 - q) ^ 2 := by
    calc
      _ ≤ ∑ h ∈ Finset.range N, A * ((j + h : ℕ) + 1 : ℝ) * q ^ (j + h) := by
        apply Finset.sum_le_sum
        intro h _
        have hp := mul_le_mul_of_nonneg_right (hreach (j + h))
          (show 0 ≤ A * ((j + h : ℕ) + 1 : ℝ) * q ^ (j + h) by positivity)
        simpa only [one_mul] using hp
      _ = A * (∑ h ∈ Finset.range N, ((j + h : ℕ) + 1 : ℝ) * q ^ (j + h)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        ring
      _ ≤ A * (((j : ℝ) + 1) * q ^ j / (1 - q) ^ 2) :=
        mul_le_mul_of_nonneg_left (threshold_arithmetic_geometric_tail_le q hq hq1 j N) hA
      _ = _ := by ring
  convert add_le_add hsmall hlarge using 1
  ring

/-- A threshold is reached when every larger tested threshold has answered NO. -/
def thresholdReached (N h : ℕ) (answer : ℕ → Bool) : Prop :=
  ∀ t, t < N → h < t → answer t = false

instance (N h : ℕ) (answer : ℕ → Bool) : Decidable (thresholdReached N h answer) :=
  inferInstanceAs (Decidable (∀ t, t < N → h < t → answer t = false))

/-- Every reached smaller threshold forces a NO at the useful threshold. -/
theorem thresholdReached_implies_false {N h j : ℕ} (answer : ℕ → Bool)
    (hj : j < N) (hh : h < j) (hr : thresholdReached N h answer) : answer j = false :=
  hr j hj hh

/-- For arbitrary nonnegative finite outcome weights, the probability of
reaching a smaller threshold is bounded by the useful test's false-negative
probability. The outcome space may retain every random and measured history. -/
theorem threshold_reach_mass_le {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (answer : Ω → ℕ → Bool)
    (N h j : ℕ) (hj : j < N) (hh : h < j) :
    (∑ ω, if thresholdReached N h (answer ω) then w ω else 0) ≤
      ∑ ω, if answer ω j = false then w ω else 0 := by
  classical
  apply Finset.sum_le_sum
  intro ω _
  by_cases hr : thresholdReached N h (answer ω)
  · have hf := thresholdReached_implies_false (answer ω) hj hh hr
    simp only [hr, hf, ite_true, le_refl]
  · simp only [hr, ite_false]
    split_ifs <;> simp_all

/-- The quarter-power decrease of dyadic promise-detector caps. -/
noncomputable def thresholdRatio : ℝ := (2 : ℝ) ^ (-1 / 4 : ℝ)

/-- The dyadic quarter-power cap ratio is strictly between zero and one. -/
theorem thresholdRatio_mem : 0 < thresholdRatio ∧ thresholdRatio < 1 := by
  constructor
  · exact Real.rpow_pos_of_pos (by norm_num) _
  · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-- At scale `2^h`, the quarter-power cap is exactly geometric. -/
theorem thresholdRatio_pow (h : ℕ) : thresholdRatio ^ h = ((2 : ℝ) ^ h) ^ (-1 / 4 : ℝ) :=
  Real.rpow_pow_comm (by norm_num) _ _

/-- Every finite polynomially decreasing dyadic tail is uniformly bounded. -/
theorem finite_dyadic_power_tail (A p : ℝ) (hA : 0 < A) (hp : 0 < p) (N : ℕ) :
    (∑ h ∈ Finset.range N, (A * (2 : ℝ) ^ h) ^ (-p)) ≤
      A ^ (-p) / (1 - (2 : ℝ) ^ (-p)) := by
  have hq0 : 0 ≤ (2 : ℝ) ^ (-p) := by positivity
  have hq1 : (2 : ℝ) ^ (-p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hs := hasSum_geometric_of_lt_one hq0 hq1
  have hfinite : (∑ h ∈ Finset.range N, ((2 : ℝ) ^ (-p)) ^ h) ≤
      (1 - (2 : ℝ) ^ (-p))⁻¹ := by
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun h _ => by positivity)
  calc
    _ = A ^ (-p) * (∑ h ∈ Finset.range N, ((2 : ℝ) ^ (-p)) ^ h) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_pow_comm (by norm_num)]
    _ ≤ A ^ (-p) * (1 - (2 : ℝ) ^ (-p))⁻¹ :=
      mul_le_mul_of_nonneg_left hfinite (by positivity)
    _ = _ := by ring

/-- In particular the Chebyshev early-stop bound `4/μ` is summable over
geometric density scales, with total at most `8/A` above density `A`. -/
theorem finite_dyadic_chebyshev_tail (A : ℝ) (hA : 0 < A) (N : ℕ) :
    (∑ h ∈ Finset.range N, 4 / (A * (2 : ℝ) ^ h)) ≤ 8 / A := by
  have h := mul_le_mul_of_nonneg_left (finite_dyadic_power_tail A 1 hA (by norm_num) N)
    (by norm_num : (0 : ℝ) ≤ 4)
  simp only [Real.rpow_neg_one, inv_eq_one_div, Finset.mul_sum, mul_one_div] at h
  convert h using 1
  ring

end MonoidProduct.M2
