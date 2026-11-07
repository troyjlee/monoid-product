import MonoidProduct.Stock.StochasticWeights
import MonoidProduct.Stock.ColoredGeometry

set_option linter.style.header false

/-!
# Uniform saving in the colored-erasure recurrence

The normalized potential is `p = Φ/(L sqrt L)` and the relative erased length
is `r = d/L`. These scalar estimates close the profile
`B sqrt L (10000-p)` once the concrete continuation bounds are supplied.
The rational bound `sqrt(3/4) ≤ 7/8` avoids any approximate real arithmetic.
-/

namespace MonoidProduct.ColoredInversion.ContinuationBudget
open StochasticWeights
open scoped BigOperators

/-- The square-root length decrease dominates half the relative length removed. -/
theorem sqrt_one_sub_le {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.sqrt (1 - r) ≤ 1 - r / 2 := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr hr1)
  have hn := Real.sqrt_nonneg (1 - r)
  nlinarith [sq_nonneg r]

/-- A rational upper bound for the square root of the central-pivot contraction. -/
theorem sqrt_three_quarters_le : Real.sqrt (3 / 4 : ℝ) ≤ 7 / 8 := by
  have hs := Real.sq_sqrt (show 0 ≤ (3 / 4 : ℝ) by norm_num)
  have hn := Real.sqrt_nonneg (3 / 4 : ℝ)
  nlinarith

/-- Every small erasure saves one tenth of its normalized potential.
The coefficient `198/175` is `theta/(7/8)`; the source's sharper `0.14`
intermediate saving is not needed for its final `0.1` saving. -/
theorem small_erasure_saving {r p v : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hp : 0 ≤ p)
    (hv : v ≤ 10000 * Real.sqrt (1 - r) - (198 / 175) * (p - 2 * r)) :
    v ≤ (10000 - p) - p / 10 := by
  have hs := sqrt_one_sub_le hr hr1
  linarith

/-- The crude positive-side bound after a large erasure also saves one tenth
of the normalized potential, uniformly in both child proportions. -/
theorem large_erasure_saving {p v : ℝ} (hp : p ≤ 1)
    (hv : v ≤ 10000 * Real.sqrt (7 / 8 : ℝ) / (1 - beta)) :
    v ≤ (10000 - p) - p / 10 := by
  have hs := Real.sq_sqrt (show 0 ≤ (7 / 8 : ℝ) by norm_num)
  have hn := Real.sqrt_nonneg (7 / 8 : ℝ)
  have hb : Real.sqrt (7 / 8 : ℝ) ≤ 15 / 16 := by nlinarith
  have hden : 1 - beta = (9999 / 10000 : ℝ) := by norm_num [beta]
  rw [hden] at hv
  linarith

/-- A terminal label has no continuation and meets the same saving target. -/
theorem terminal_saving {p : ℝ} (hp : p ≤ 1) :
    (0 : ℝ) ≤ (10000 - p) - p / 10 := by linarith

/-- The profile is positive and at most its advertised uniform coefficient. -/
theorem profile_bounds {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    9999 ≤ 10000 - p ∧ 10000 - p ≤ 10000 := by constructor <;> linarith

/-- The sum-of-square-roots potential has a normalized value in `[0,1]`,
including the empty-word convention provided by real division. -/
theorem normalized_potential_mem_unit {V : Type*} [LinearOrder V] {n : ℕ}
    (x : CWord n V) :
    0 ≤ potential x / ((n : ℝ) * Real.sqrt n) ∧
      potential x / ((n : ℝ) * Real.sqrt n) ≤ 1 := by
  have hp : 0 ≤ potential x := intervalPotential_nonneg x 0 n
  constructor
  · exact div_nonneg hp (by positivity)
  · by_cases hn : n = 0
    · simp [hn]
    · exact (div_le_one (by positivity : 0 < (n : ℝ) * Real.sqrt n)).mpr (potential_le x)

/-- A pointwise primary-label saving survives any normalized valid-label law.
Thus purification does not need to preserve the original uniform pivot law. -/
theorem average_saving {Ω : Type*} [Fintype Ω] (w v : Ω → ℝ) {W s : ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hws : ∑ ω, w ω = 1)
    (hv : ∀ ω, v ω ≤ W - s) : expect w v ≤ W - s := by
  exact (expect_mono hw hv).trans_eq (expect_const w hws (W - s))

/-- Preparation cost is paid by the uniform potential saving with `B ≥ 10 C₀`. -/
theorem close_recurrence {B C t W v : ℝ} (ht : 0 ≤ t) (hpay : 10 * C ≤ B)
    (hv : v ≤ W - B * t / 10) : C * t + v ≤ W := by
  have h := mul_le_mul_of_nonneg_right hpay ht
  nlinarith

/-- Reading every record covers the length-at-most-sixteen base cases. -/
theorem base_case {L B p : ℝ} (hL : 0 ≤ L) (hL16 : L ≤ 16)
    (hB : 1 ≤ B) (hp : p ≤ 1) :
    2 * L ≤ B * Real.sqrt L * (10000 - p) := by
  have hs := Real.sq_sqrt hL
  have hn := Real.sqrt_nonneg L
  have hroot : Real.sqrt L ≤ 4 := by nlinarith
  have hlinear : 2 * L ≤ 8 * Real.sqrt L := by nlinarith
  have hscale : Real.sqrt L ≤ B * Real.sqrt L := by nlinarith
  have hp' : 8 ≤ 10000 - p := by linarith
  have h := mul_le_mul_of_nonneg_left hp' (mul_nonneg (by linarith : 0 ≤ B) hn)
  nlinarith

end MonoidProduct.ColoredInversion.ContinuationBudget
