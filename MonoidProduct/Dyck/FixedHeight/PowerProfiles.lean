import MonoidProduct.Dyck.M2.ProfileRoot
import Mathlib.Analysis.MeanInequalities

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Arbitrary positive-power continuation profiles

These scalar lemmas support the higher-event induction. They construct no
query algorithm and do not assume that a separator or an eligible dual exists.
-/
namespace MonoidProduct.FixedHeight
open scoped BigOperators

/-- A positive reciprocal-power envelope on natural event counts. -/
noncomputable def countEnvelope (ε : ℝ) (m : ℕ) : ℝ := ((m : ℝ) + 1) ^ (-ε)

/-- Every count has positive envelope, including zero. -/
theorem countEnvelope_pos (ε : ℝ) (m : ℕ) : 0 < countEnvelope ε m := by
  unfold countEnvelope
  positivity

/-- A nonnegative exponent gives an envelope at most one. -/
theorem countEnvelope_le_one {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) :
    countEnvelope ε m ≤ 1 := by
  exact Real.rpow_le_one_of_one_le_of_nonpos (by have := Nat.cast_nonneg (α := ℝ) m; linarith) (by linarith)

/-- Larger counts decrease the reciprocal-power envelope. -/
theorem countEnvelope_antitone {ε : ℝ} (hε : 0 ≤ ε) : Antitone (countEnvelope ε) := by
  intro m n hmn
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  exact_mod_cast Nat.add_le_add_right hmn 1

/-- The bounded increasing potential used after a summable preparation bound. -/
noncomputable def countProfile (ε A B : ℝ) (m : ℕ) : ℝ := A - B * countEnvelope ε m

/-- The potential lies between its two fixed endpoint coefficients. -/
theorem countProfile_bounds {ε : ℝ} (hε : 0 ≤ ε) (A B : ℝ) (hB : 0 ≤ B) (m : ℕ) :
    A - B ≤ countProfile ε A B m ∧ countProfile ε A B m ≤ A := by
  have hp := countEnvelope_pos ε m
  have hl := countEnvelope_le_one hε m
  unfold countProfile
  constructor <;> nlinarith

/-- Nonincreasing event counts cannot increase continuation cost. -/
theorem countProfile_mono {ε : ℝ} (hε : 0 ≤ ε) (A B : ℝ) (hB : 0 ≤ B) :
    Monotone (countProfile ε A B) := by
  intro m n hmn
  have h := mul_le_mul_of_nonneg_left (countEnvelope_antitone hε hmn) hB
  unfold countProfile
  linarith

/-- Uniform positive saving at a good count contraction. -/
noncomputable def countEnvelopeGain (ε : ℝ) (M : ℕ) : ℝ :=
  M2.rootCountContraction M ^ (-ε) - 1

/-- Every strictly positive power and cutoff give a strictly positive saving. -/
theorem countEnvelopeGain_pos {ε : ℝ} (hε : 0 < ε) (M : ℕ) (hM : 0 < M) :
    0 < countEnvelopeGain ε M := by
  obtain ⟨hp, hl⟩ := M2.rootCountContraction_mem M hM
  exact sub_pos.mpr (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hp hl (by linarith))

/-- A strict decrease below the cutoff, or central contraction above it,
pays one uniform fraction of the count envelope. -/
theorem countProfile_gap {ε : ℝ} (hε : 0 ≤ ε) (A B : ℝ) (hB : 0 ≤ B)
    (M m j : ℕ) (hM : 4 ≤ M) (hj : j < m) (hlarge : M ≤ m → 4 * j ≤ 3 * m) :
    B * countEnvelopeGain ε M * countEnvelope ε m ≤
      countProfile ε A B m - countProfile ε A B j := by
  have hshift := M2.rootCount_shifted_contract M m j hM hj hlarge
  have hq := (M2.rootCountContraction_mem M (by omega)).1
  have he := Real.rpow_le_rpow_of_nonpos
    (show (0 : ℝ) < (j : ℝ) + 1 by positivity) hshift (by linarith : -ε ≤ 0)
  rw [Real.mul_rpow hq.le (by positivity)] at he
  have hm := mul_le_mul_of_nonneg_left he hB
  unfold countProfile countEnvelopeGain countEnvelope
  nlinarith

/-- Exact expected continuation plus preparation closes the bounded potential. -/
theorem countProfile_close {ε : ℝ} (hε : 0 ≤ ε) (A B C g : ℝ)
    (M m j : ℕ) (hB : 0 ≤ B) (hg : 0 ≤ g) (hM : 4 ≤ M)
    (hpay : C ≤ g * B * countEnvelopeGain ε M)
    (hj : j < m) (hlarge : M ≤ m → 4 * j ≤ 3 * m) :
    C * countEnvelope ε m +
      ((1 - g) * countProfile ε A B m + g * countProfile ε A B j) ≤
        countProfile ε A B m := by
  have hp := mul_le_mul_of_nonneg_right hpay (countEnvelope_pos ε m).le
  have hs := mul_le_mul_of_nonneg_left
    (countProfile_gap hε A B hB M m j hM hj hlarge) hg
  nlinarith

/-- The weighted-power estimate behind arbitrary multiplicity exponents. -/
theorem weighted_power_le {ε a : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (ha : 0 ≤ a) :
    a ^ (2 - ε) ≤ ε * a + (1 - ε) * a ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha0
  · simp [Real.zero_rpow (by linarith : 2 - ε ≠ 0)]
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (![ε, 1 - ε] : Fin 2 → ℝ) (![a, a ^ 2] : Fin 2 → ℝ)
    (by intro i _; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_two])
    (by intro i _; fin_cases i <;> simp <;> positivity)
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  have he : a ^ ε * (a ^ 2) ^ (1 - ε) = a ^ (2 - ε) := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha0.le, ← Real.rpow_add ha0]
    congr 1
    ring
  rwa [he] at h

/-- For normalized positive child coefficients, their power sum is controlled
by the squared-coefficient sum with no loss at zero coefficients. -/
theorem weighted_power_sum_le {ι : Type} [Fintype ι] {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i = 1) :
    (∑ i, a i ^ (2 - ε)) ≤ ε + (1 - ε) * ∑ i, a i ^ 2 := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => weighted_power_le hε hε1 (ha i))
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, hs, mul_one] using h

end MonoidProduct.FixedHeight
