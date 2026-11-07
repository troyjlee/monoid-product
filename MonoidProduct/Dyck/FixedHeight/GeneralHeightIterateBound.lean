import MonoidProduct.Dyck.FixedHeight.GeneralHeightInductionSchedule
import MonoidProduct.Dyck.FixedHeight.GeneralHeightInitialBound

set_option linter.style.header false

/-! # Cubic growth of the actual finite height-coefficient schedule

The horizon-dependent base is paid once, rather than multiplying its linear
horizon exponent by the entire cubic recurrence estimate.
-/
namespace MonoidProduct.FixedHeight

/-- Retain the initial coefficient multiplicatively while accumulating the
quadratic per-stage loss through a fixed finite horizon. -/
theorem heightCoefficient_horizon_retained (K : ℕ → ℝ) (c h : ℕ)
    (hstep : ∀ j, j < h → K (j+1) ≤
      (2 : ℝ)^(c*(h+(j+1)^2))*max 1 (K j)) (n : ℕ) (hn : n ≤ h) :
    max 1 (K n) ≤ (2 : ℝ)^(c*(n*h+n^3))*max 1 (K 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprior := ih (by omega)
    have hbase : 1 ≤ max 1 (K 0) := le_max_left _ _
    have hpow : (1 : ℝ) ≤ 2^(c*((n+1)*h+(n+1)^3)) := one_le_pow₀ (by norm_num)
    apply max_le
    · exact hpow.trans (le_mul_of_one_le_right (by positivity) hbase)
    · calc
        K (n+1) ≤ 2^(c*(h+(n+1)^2))*max 1 (K n) := hstep n (by omega)
        _ ≤ 2^(c*(h+(n+1)^2))*(2^(c*(n*h+n^3))*max 1 (K 0)) :=
          mul_le_mul_of_nonneg_left hprior (by positivity)
        _ = 2^(c*(h+(n+1)^2)+c*(n*h+n^3))*max 1 (K 0) := by
          rw [pow_add]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply pow_le_pow_right₀ (by norm_num)
          have he : (n+1)^3 = (n+1)^2+n^3+(2*n^2+n) := by ring
          have hs : (n+1)^2+n^3 ≤ (n+1)^3 := by omega
          nlinarith

/-- The explicit schedule, including its once-paid exponential spacing base,
has one cubic exponent independent of the input length and the target height. -/
theorem heightIterateCoefficient_cubic (A : ℝ) (C : ℕ → ℕ → ℝ)
    (c d h j : ℕ) (hA : 1 ≤ A) (hAd : A ≤ (2 : ℝ)^d)
    (hC : ∀ h t, 0 ≤ C h t)
    (hstep : ∀ t, 1 ≤ t → t ≤ h →
      heightStepCoefficient h t (C h t) ≤ (2 : ℝ)^(c*(h+(t+1)^2)))
    (hj : j ≤ h) :
    heightIterateCoefficient A C h j ≤ (2 : ℝ)^((8*c+d+6)*(h+1)^3) := by
  let K := heightIterateCoefficient A C h
  have hK0 : max 1 (K 0) ≤ (2 : ℝ)^(d+2*h+4) := by
    apply max_le (one_le_pow₀ (by norm_num))
    have hG : (carrierTierLower h 1 : ℝ) ≤ (2 : ℝ)^(2*h+4) := by
      exact_mod_cast carrierTierLower_initial_le h
    change A*carrierTierLower h 1 ≤ _
    calc
      _ ≤ (2 : ℝ)^d*(2 : ℝ)^(2*h+4) :=
        mul_le_mul hAd hG (Nat.cast_nonneg _) (by positivity)
      _ = _ := by simp only [pow_add]; ring
  have hs (i : ℕ) (hi : i < h) : K (i+1) ≤
      (2 : ℝ)^((4*c)*(h+(i+1)^2))*max 1 (K i) := by
    have hc := hstep (i+1) (by omega) (by omega)
    have hm : (2 : ℝ)^(c*(h+(i+1+1)^2)) ≤
        (2 : ℝ)^((4*c)*(h+(i+1)^2)) := by
      apply pow_le_pow_right₀ (by norm_num)
      have hp : h+(i+1+1)^2 ≤ 4*(h+(i+1)^2) := by nlinarith
      nlinarith
    have hKi : 0 ≤ max 1 (K i) := by positivity
    change heightStepCoefficient h (i+1) (C h (i+1))*K i ≤ _
    have hcoef : 0 ≤ heightStepCoefficient h (i+1) (C h (i+1)) :=
      (by norm_num : (0:ℝ) ≤ 1).trans
        (heightStepCoefficient_one_le h (i+1) (hC h (i+1)))
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 (K i)) hcoef).trans
      (mul_le_mul_of_nonneg_right (hc.trans hm) hKi)
  have hh := heightCoefficient_horizon_retained K (4*c) h hs j hj
  calc
    K j ≤ max 1 (K j) := le_max_right _ _
    _ ≤ (2 : ℝ)^((4*c)*(j*h+j^3))*max 1 (K 0) := hh
    _ ≤ (2 : ℝ)^((4*c)*(j*h+j^3))*(2 : ℝ)^(d+2*h+4) :=
      mul_le_mul_of_nonneg_left hK0 (by positivity)
    _ = (2 : ℝ)^((4*c)*(j*h+j^3)+(d+2*h+4)) := (pow_add _ _ _).symm
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      have hjcube : j^3 ≤ h^3 := Nat.pow_le_pow_left hj 3
      have hjh : j*h ≤ h*h := Nat.mul_le_mul_right h hj
      have hexpand : (h+1)^3 = h^3+3*h^2+3*h+1 := by ring
      have hsquare : h*h ≤ (h+1)^3 := by nlinarith
      have hcube : h^3 ≤ (h+1)^3 := by omega
      have hlinear : 2*h+4 ≤ 6*(h+1)^3 := by omega
      have hone : 1 ≤ (h+1)^3 := Nat.one_le_pow _ _ (by omega)
      nlinarith

end MonoidProduct.FixedHeight
