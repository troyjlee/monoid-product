import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Finite sampling and tail estimates for adaptive separators

These are unconditional inequalities used in the separator proof of Section 3.5.
They do not assert that a quantum sampling or search procedure exists.
-/

namespace MonoidProduct.Infix

open scoped BigOperators

/-- Cauchy--Schwarz bounds the sum of square-root distances by cardinality and
sum of distances. The index type represents the marked positions. -/
theorem sum_sqrt_distance_le {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i) :
    ∑ i, Real.sqrt (d i) ≤
      Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (∑ i, d i) := by
  simpa using Real.sum_sqrt_mul_sqrt_le Finset.univ
    (f := fun _ : ι => (1 : ℝ)) (g := d) (fun _ => zero_le_one) hd

/-- The average square-root distance is at most the square root of the average
of the distances. Nonemptiness makes the normalization meaningful. -/
theorem average_sqrt_distance_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) {D : ℝ} (hD : ∑ i, d i ≤ D) :
    (∑ i, Real.sqrt (d i)) / Fintype.card ι ≤
      Real.sqrt (D / Fintype.card ι) := by
  have hm : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hD0 : 0 ≤ D := (Finset.sum_nonneg fun i _ => hd i).trans hD
  have hs := sum_sqrt_distance_le d hd
  have hs' : ∑ i, Real.sqrt (d i) ≤
      Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt D :=
    hs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD) (Real.sqrt_nonneg _))
  apply (div_le_iff₀ hm).mpr
  convert hs' using 1
  rw [Real.sqrt_div hD0]
  have hsm : Real.sqrt (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm)
  field_simp
  rw [Real.sq_sqrt hm.le]

/-- If the probability at each marked position is at most `t/m`, its expected
square-root distance is at most `t * sqrt (D/m)` whenever distances sum to `D`
or less. This also applies to subprobability weights; their total is not needed. -/
theorem dominated_sqrt_distance_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (p d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) {t D : ℝ} (ht : 0 ≤ t)
    (hp : ∀ i, p i ≤ t / Fintype.card ι) (hD : ∑ i, d i ≤ D) :
    ∑ i, p i * Real.sqrt (d i) ≤ t * Real.sqrt (D / Fintype.card ι) := by
  calc
    ∑ i, p i * Real.sqrt (d i) ≤
        ∑ i, (t / Fintype.card ι) * Real.sqrt (d i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp i) (Real.sqrt_nonneg _)
    _ = t * ((∑ i, Real.sqrt (d i)) / Fintype.card ι) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ t * Real.sqrt (D / Fintype.card ι) :=
      mul_le_mul_of_nonneg_left (average_sqrt_distance_le d hd hD) ht

/-- A valid progress event has at least its original mass after conditioning on
validity. Here `s` is the valid-output mass and `a` the progress-event mass. -/
theorem progress_mass_le_conditioned {a s : ℝ} (ha : 0 ≤ a)
    (hs : 0 < s) (hs1 : s ≤ 1) : a ≤ a / s := by
  apply (le_div_iff₀ hs).mpr
  simpa using mul_le_mul_of_nonneg_left hs1 ha

/-- Finite event version: conditioning on a positive-mass valid set cannot
decrease the mass of a progress subset. Weights form a subprobability measure. -/
theorem valid_progress_mass_le_conditioned {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (htotal : ∑ i, p i ≤ 1)
    (valid progress : Finset ι) (hsub : progress ⊆ valid)
    (hs : 0 < ∑ i ∈ valid, p i) :
    (∑ i ∈ progress, p i) ≤
      (∑ i ∈ progress, p i) / (∑ i ∈ valid, p i) ∧
    (∑ i ∈ progress, p i) / (∑ i ∈ valid, p i) ≤ 1 := by
  have hvalid : ∑ i ∈ valid, p i ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg hp).trans htotal
  have hprogress : 0 ≤ ∑ i ∈ progress, p i := Finset.sum_nonneg fun i _ => hp i
  constructor
  · exact progress_mass_le_conditioned hprogress hs hvalid
  · apply (div_le_iff₀ hs).mpr
    simpa using Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hp i)

/-- Normalizing a positive valid-output mass produces total mass one. -/
theorem conditioned_valid_mass_one {ι : Type*} (p : ι → ℝ)
    (valid : Finset ι) (hs : 0 < ∑ i ∈ valid, p i) :
    (∑ i ∈ valid, p i / (∑ j ∈ valid, p j)) = 1 := by
  rw [← Finset.sum_div, div_self (ne_of_gt hs)]

/-- A geometric failure/cost tail is summable when its ratio is below one. -/
theorem geometric_expected_cost_summable {q a c : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a)
    (hqa : q * a < 1) : Summable (fun h : ℕ => q ^ h * (a ^ h * c)) := by
  simpa only [mul_pow, mul_assoc] using
    (summable_geometric_of_lt_one (mul_nonneg hq ha) hqa).mul_right c

/-- An abstract geometric tail for an expected cost whose failure probability
is `q` and whose stage cost grows by a factor `a`. -/
theorem geometric_expected_cost {q a c : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a)
    (hqa : q * a < 1) :
    (∑' h : ℕ, q ^ h * (a ^ h * c)) = c / (1 - q * a) := by
  simp_rw [← mul_assoc, ← mul_pow]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (mul_nonneg hq ha) hqa]
  ring

/-- Every capped expected geometric cost is bounded by the infinite tail.
This form is suitable for procedures with a finite deterministic query cap. -/
theorem finite_geometric_expected_cost_le {q a c : ℝ} (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hqa : q * a < 1) (N : ℕ) :
    (∑ h ∈ Finset.range N, q ^ h * (a ^ h * c)) ≤ c / (1 - q * a) := by
  rw [← geometric_expected_cost hq ha hqa]
  exact (geometric_expected_cost_summable hq ha hqa).sum_le_tsum (Finset.range N)
    (fun h _ => mul_nonneg (pow_nonneg hq _) (mul_nonneg (pow_nonneg ha _) hc))

/-- Dyadic square-root window costs form a geometric expected tail when
`q * sqrt 2 < 1`. This is an analytic bound, not a search-algorithm construction. -/
theorem dyadic_sqrt_expected_cost {q d : ℝ} (hq : 0 ≤ q) (_hd : 0 ≤ d)
    (hqa : q * Real.sqrt 2 < 1) :
    (∑' h : ℕ, q ^ h * Real.sqrt ((2 : ℝ) ^ h * d)) =
      Real.sqrt d / (1 - q * Real.sqrt 2) := by
  have hpow (h : ℕ) : Real.sqrt ((2 : ℝ) ^ h) = (Real.sqrt 2) ^ h := by
    induction h with
    | zero => simp
    | succ h ih =>
      rw [pow_succ, Real.sqrt_mul (pow_nonneg (by norm_num) h), ih, pow_succ]
  have he (h : ℕ) : Real.sqrt ((2 : ℝ) ^ h * d) = (Real.sqrt 2) ^ h * Real.sqrt d := by
    rw [Real.sqrt_mul (pow_nonneg (by norm_num) h), hpow]
  simp_rw [he]
  exact geometric_expected_cost hq (Real.sqrt_nonneg _) hqa

end MonoidProduct.Infix
