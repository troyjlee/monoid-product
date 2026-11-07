import MonoidProduct.Dyck.FixedHeight.GeneralHeightCoefficientProduct

set_option linter.style.header false
set_option maxRecDepth 20000

/-! # Dyadic bounds for actual full-product resource extraction -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 GeneralSamplerStage GeneralTerminal

/-- The count-exponent reciprocal has only a linear level exponent. -/
theorem samplerNu_half_inverse_dyadic (t : ℕ) :
    1 / (samplerNu t / 2) ≤ (2 : ℝ) ^ (2 * t + 2) := by
  rw [samplerNu_half_eq_next_delta, one_div, heightDelta_inv]
  calc
    _ ≤ (4 : ℝ) ^ (t + 1) := div_le_self (by positivity) (by norm_num)
    _ = _ := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1

/-- Explicit potential budget, including its reciprocal progress loss. -/
theorem productBoundaryBudget_dyadic (C : ℝ) (t N : ℕ)
    (hC : 0 ≤ C) (hCN : C ≤ (2 : ℝ)^N) :
    productBoundaryBudget C (samplerNu t / 2) ≤ (2 : ℝ)^(N + 2*t+57) := by
  have hν := samplerNu_pos t
  have hi := samplerNu_half_inverse_dyadic t
  have hf : (5000000 : ℝ) ≤ 2^(2*t+56) := by
    apply (show (5000000 : ℝ) ≤ 2^56 by norm_num).trans
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hs : (25000000000000 : ℝ)*513 / (samplerNu t/2) ≤ 2^(2*t+56) := by
    rw [div_eq_mul_one_div]
    calc
      _ ≤ (2 : ℝ)^54 * 2^(2*t+2) := mul_le_mul (by norm_num) hi (by positivity) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1 <;> omega
  have he : productBoundaryBudget C (samplerNu t/2) =
      C*(5000000+25000000000000*513/(samplerNu t/2)) := by
    unfold productBoundaryBudget; ring
  rw [he]
  calc
    _ ≤ (2 : ℝ)^N * (2*2^(2*t+56)) :=
      mul_le_mul hCN (by linarith) (by positivity) (by positivity)
    _ = _ := by rw [mul_left_comm, ← pow_add]; rw [mul_comm, ← pow_succ]; congr 1 <;> omega

/-- The actual exact-dual full-product coefficient is bounded uniformly in
height, with a linear horizon and quadratic event-level exponent. -/
theorem productStepCoefficient_dyadic (h q G D t d : ℕ)
    (hqt : q ≤ t) (hth : t ≤ h) (hD : D ≤ 16 + 2*h)
    (hG : G ≤ 2^(2*h+4)) (hd : d ≤ 2*t) :
    productStepCoefficient q G D t d ≤ (2 : ℝ)^(8192*(h+(t+1)^2)) := by
  have hc := denseProductChargeCoefficient_dyadic h q G D t d hqt hth hD hG hd
  have hn := denseProductChargeCoefficient_nonneg q G D t d ((q+2)^2)
  have hν := samplerNu_pos t
  have hb := productBoundaryBudget_dyadic _ t _ hn hc
  have hv := product_volume_factor_dyadic q t hqt
  have hw : (atomicWidth (q+1) : ℝ) ≤ (2 : ℝ)^(t+4) := by
    have hq : q+2 ≤ 2^(t+2) := (Nat.add_le_add_right hqt 2).trans (Nat.lt_two_pow_self (n := t+2)).le
    have hh : atomicWidth (q+1) ≤ 4*2^(t+2) := by dsimp [atomicWidth]; omega
    have he : 4*2^(t+2) = (2:ℕ)^(t+4) := by rw [show (4:ℕ)=2^2 by norm_num, ← pow_add]; congr 1 <;> omega
    rw [he] at hh; exact_mod_cast hh
  unfold productStepCoefficient
  calc
    _ ≤ (2 : ℝ)^4 * 2^(2*t+5) * 2^(t+4) *
        2^(4096*(h+(t+1)^2)+2*t+57) := by
      apply mul_le_mul _ hb (by unfold productBoundaryBudget; positivity) (by positivity)
      apply mul_le_mul _ hw (by positivity) (by positivity)
      apply mul_le_mul (by norm_num) _ (by positivity) (by positivity)
      norm_cast at hv ⊢
      exact (le_add_of_nonneg_right (by norm_num)).trans hv
    _ = 2^(4096*(h+(t+1)^2)+5*t+70) := by simp only [← pow_add]; congr 1 <;> omega
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      have ht : t + 1 ≤ (t+1)^2 := by nlinarith
      omega

/-- Full-product duals and native block implementations share this explicit
resource coefficient; no unknown physical-cost premise remains. -/
theorem productResourceStepCoefficient_dyadic (h q G D t d : ℕ)
    (hqt : q ≤ t) (hth : t ≤ h) (hD : D ≤ 16 + 2*h)
    (hG : G ≤ 2^(2*h+4)) (hd : d ≤ 2*t) :
    productResourceStepCoefficient q G D t d ≤ (2 : ℝ)^(16384*(h+(t+1)^2)) := by
  have hs := productStepCoefficient_dyadic h q G D t d hqt hth hD hG hd
  have hu : (1 : ℝ) ≤ 2^(8192*(h+(t+1)^2)) := one_le_pow₀ (by norm_num)
  unfold productResourceStepCoefficient
  calc
    _ ≤ (2 : ℝ)^18 * 2^(8192*(h+(t+1)^2)) := by nlinarith
    _ = _ := (pow_add _ _ _).symm
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      have ht : t + 1 ≤ (t+1)^2 := by nlinarith
      omega

end MonoidProduct.FixedHeight
