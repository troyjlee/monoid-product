import MonoidProduct.Dyck.FixedHeight.EligibleLiftDetectorCount
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostExponents

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Explicit costs of actual arbitrary-height threshold procedures -/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- The actual threshold ratio has inverse-square gap at most `64/δ²`.
Balancing the exact dual halves `δ`, which accounts for the factor 64. -/
theorem liftThreshold_inverse_square_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 / (1 - liftThresholdRatio δ) ^ 2 ≤ 64 / δ ^ 2 := by
  have h := dyadic_geometric_gap_inv_le (show 0 < δ / 2 by linarith)
    (show δ / 2 ≤ 1 by linarith)
  have he : - (δ / 2) = -δ / 2 := by ring
  rw [he] at h
  change 1 / (1 - liftThresholdRatio δ) ≤ 4 / (δ / 2) at h
  have hsq := pow_le_pow_left₀
    (by have := (liftThresholdRatio_mem hδ).2; positivity :
      0 ≤ 1 / (1 - liftThresholdRatio δ)) h 2
  convert hsq using 1 <;> field_simp <;> ring

/-- A common old induction coefficient passes linearly through exact-dual
balancing; it is not squared by the two asymmetric loads. -/
theorem liftDetectorScale_common_coefficient {H : ℝ} (hH : 0 ≤ H)
    (N P : ℝ) (b k W : ℕ) :
    liftDetectorScale (H * N) (H * P) b k W = H * liftDetectorScale N P b k W := by
  unfold liftDetectorScale
  rw [show (H * P * Real.sqrt ((b : ℝ) * k)) *
      (H * N * Real.sqrt ((k : ℝ) + W)) =
      H ^ 2 * ((P * Real.sqrt ((b : ℝ) * k)) *
        (N * Real.sqrt ((k : ℝ) + W))) by ring]
  rw [Real.sqrt_mul (sq_nonneg H), Real.sqrt_sq hH]

/-- The actual finite native threshold circuit has explicit inverse-square
multiplicity-exponent loss. This is a physical procedure, not a cost axiom. -/
theorem EligibleLiftDyadicSystem.native_cap_explicit {n q b : ℕ}
    {J : Window} {S : PublicMask} {N P δ : ℝ} {W e a : ℕ}
    (D : EligibleLiftDyadicSystem n q b J S N P δ W e a)
    (hN : 1 ≤ N) (hP : 1 ≤ P) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hb : 1 ≤ b) (hk : 0 < carrierSize J S) :
    (D.native.q : ℝ) ≤ liftScheduleConstant N P b (carrierSize J S) W e a *
      (64 / δ ^ 2) := by
  apply (D.native_cap hN hP hδ hδ1 hb hk).trans
  have h := mul_le_mul_of_nonneg_left (liftThreshold_inverse_square_le hδ hδ1)
    (show 0 ≤ liftScheduleConstant N P b (carrierSize J S) W e a by
      unfold liftScheduleConstant liftDetectorScale; positivity)
  simpa only [mul_one_div] using h

/-- The stopped preparation of the same threshold circuit inherits the
explicit cap on every input, including off-promise inputs. -/
theorem EligibleLiftDyadicSystem.preparation_cost_explicit {n q b : ℕ}
    {J : Window} {S : PublicMask} {N P δ : ℝ} {W e a : ℕ}
    (D : EligibleLiftDyadicSystem n q b J S N P δ W e a)
    (hN : 1 ≤ N) (hP : 1 ≤ P) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hb : 1 ≤ b) (hk : 0 < carrierSize J S) (x : M2Word n) :
    D.preparation.cost x ≤ liftScheduleConstant N P b (carrierSize J S) W e a *
      (64 / δ ^ 2) := by
  apply (D.preparation_cost_cap hN hP hδ hδ1 hb hk x).trans
  have h := mul_le_mul_of_nonneg_left (liftThreshold_inverse_square_le hδ hδ1)
    (show 0 ≤ liftScheduleConstant N P b (carrierSize J S) W e a by
      unfold liftScheduleConstant liftDetectorScale; positivity)
  simpa only [mul_one_div] using h

/-- The actual positive-input expected cost retains its threshold-sensitive
profile while replacing the geometric denominator by an explicit constant. -/
theorem EligibleLiftDyadicSystem.positive_cost_explicit {n q b : ℕ}
    {J : Window} {S : PublicMask} {N P δ : ℝ} {W e a : ℕ}
    (D : EligibleLiftDyadicSystem n q b J S N P δ W e a)
    (hN : 1 ≤ N) (hP : 1 ≤ P) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hb : 1 ≤ b) (hk : 0 < carrierSize J S)
    (j : ℕ) (hj : j < eligibleThresholdDepth (carrierSize J S))
    (x : M2Word n) (hr : 2 ^ j ≤ liftCount q J S x) :
    D.preparation.cost x ≤ liftScheduleConstant N P b (carrierSize J S) W e a *
      (((j : ℝ) + 1) * liftThresholdRatio δ ^ j + eligibleTargetError e a (2 ^ j)) *
        (64 / δ ^ 2) := by
  apply (D.positive_cost hN hP hδ hδ1 hb hk j hj x hr).trans
  have h := mul_le_mul_of_nonneg_left (liftThreshold_inverse_square_le hδ hδ1)
    (show 0 ≤ liftScheduleConstant N P b (carrierSize J S) W e a *
      (((j : ℝ) + 1) * liftThresholdRatio δ ^ j + eligibleTargetError e a (2 ^ j)) by
      unfold liftScheduleConstant liftDetectorScale liftThresholdRatio eligibleTargetError
      positivity)
  simpa only [mul_one_div] using h

end MonoidProduct.FixedHeight
