import MonoidProduct.Dyck.FixedHeight.GeneralFinderPhysicalCost
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostLinearRecurrence

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Linear height profiles of the actual physical finder coefficient -/
namespace MonoidProduct.FixedHeight.GeneralFinder
open CarrierBase MonoidProduct.M2
open scoped BigOperators

/-- The concrete dependent-height recurrence is bounded by one geometric
multiple of a common search and detector coefficient. -/
theorem workCoefficient_le_common {Q G D : ℕ}
    (B : ∀ r, r ≤ Q → NativeBlockFamily r)
    (F : ∀ r, r ≤ Q → GeneralNativeDetector r G D) (b : ℕ)
    (A : ℝ) (hA : 0 ≤ A)
    (hB : ∀ r hr, generalEventSearchConstant (B r hr) ≤ A)
    (hF : ∀ r hr, detectorCoefficient (F r hr) b ≤ A) :
    ∀ r (hr : r ≤ Q), workCoefficient B F b r hr ≤
      (32 * ((2 * D + Q + 1 : ℕ) : ℝ) * A) * (33 : ℝ) ^ r := by
  let K : ℕ → ℝ := fun r => if hr : r ≤ Q then workCoefficient B F b r hr else 0
  have hk : ∀ r ≤ Q, K r ≤ 32 * (((2 * D + r : ℕ) : ℝ) * A +
      (∑ j ∈ Finset.range r, K j) + A) := by
    intro r hr
    rw [show K r = workCoefficient B F b r hr from dif_pos hr, workCoefficient]
    have hs : (∑ j : Fin r, workCoefficient B F b j.val (j.isLt.le.trans hr)) =
        ∑ j ∈ Finset.range r, K j := by
      rw [← Fin.sum_univ_eq_sum_range K]
      apply Finset.sum_congr rfl
      intro j _
      exact (dif_pos (j.isLt.le.trans hr)).symm
    rw [hs]
    have hb := mul_le_mul_of_nonneg_left (hB r hr)
      (show 0 ≤ ((2 * D + r : ℕ) : ℝ) by positivity)
    have hf := hF r hr
    push_cast at hb ⊢
    linarith
  intro r hr
  have hh := finder_work_recurrence_linear_envelope K A hA D Q hk r hr
  simpa only [K, dif_pos hr] using hh

/-- Balancing the two bounds of one exact family halves only its volume power. -/
theorem detectorCoefficient_profile {q G D : ℕ} (F : GeneralNativeDetector q G D)
    (b d : ℕ) (hb : 0 < b) (H θ : ℝ) (hH : 1 ≤ H) (hθ : 0 ≤ θ)
    (hn : F.negative b ≤ H * (b : ℝ) ^ θ * (1 + Real.log (b : ℝ)) ^ d)
    (hp : F.positive b ≤ H * (1 + Real.log (b : ℝ)) ^ d) :
    detectorCoefficient F b ≤ 16384 * (1 + finderRoot (2 * D) 2) *
      H * (b : ℝ) ^ (θ / 2) * (1 + Real.log (b : ℝ)) ^ d := by
  let T := H * (1 + Real.log (b : ℝ)) ^ d
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have hl : 1 ≤ (1 + Real.log (b : ℝ)) ^ d :=
    one_le_pow₀ (by linarith [Real.log_nonneg hb1])
  have hT : 1 ≤ T := by dsimp [T]; nlinarith
  have hpw : 1 ≤ (b : ℝ) ^ (θ / 2) := Real.one_le_rpow hb1 (by linarith)
  have hh : Real.sqrt (F.positive b * F.negative b) ≤ T * (b : ℝ) ^ (θ / 2) := by
    calc
      _ ≤ Real.sqrt (T * (T * (b : ℝ) ^ θ)) := by
        apply Real.sqrt_le_sqrt
        apply mul_le_mul hp _ (F.negative_pos b).le (by linarith)
        convert hn using 1 <;> dsimp [T] <;> ring
      _ = T * (b : ℝ) ^ (θ / 2) := by
        rw [show T * (T * (b : ℝ) ^ θ) = T ^ 2 * (b : ℝ) ^ θ by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith : 0 ≤ T),
          Real.sqrt_eq_rpow, ← Real.rpow_mul hb0]
        congr 2
        ring
  have hm := mul_le_mul_of_nonneg_right hh (finderRoot_nonneg (2 * D) 2)
  have hunit : 1 ≤ T * (b : ℝ) ^ (θ / 2) := by nlinarith
  unfold detectorCoefficient
  dsimp [T] at hm hunit
  nlinarith [finderRoot_nonneg (2 * D) 2]

/-- All nested lower levels preserve linear dependence on the inherited
coefficient and introduce no additional public-scale logarithms. -/
theorem workCoefficient_profile {Q G D : ℕ}
    (B : ∀ r, r ≤ Q → NativeBlockFamily r)
    (F : ∀ r, r ≤ Q → GeneralNativeDetector r G D)
    (b d : ℕ) (hb : 0 < b) (H θ : ℝ) (hH : 1 ≤ H) (hθ : 0 ≤ θ)
    (hB : ∀ r hr, (B r hr).coefficient ≤ H)
    (hn : ∀ r hr, (F r hr).negative b ≤
      H * (b : ℝ) ^ θ * (1 + Real.log (b : ℝ)) ^ d)
    (hp : ∀ r hr, (F r hr).positive b ≤ H * (1 + Real.log (b : ℝ)) ^ d) :
    workCoefficient B F b Q le_rfl ≤
      (32 * ((2 * D + Q + 1 : ℕ) : ℝ) *
        (80 + 16384 * (1 + finderRoot (2 * D) 2)) * (33 : ℝ) ^ Q) *
      H * (b : ℝ) ^ (θ / 2) * (1 + Real.log (b : ℝ)) ^ d := by
  let E := (b : ℝ) ^ (θ / 2) * (1 + Real.log (b : ℝ)) ^ d
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hpw := Real.one_le_rpow hb1 (show 0 ≤ θ / 2 by linarith)
  have hlog : 1 ≤ (1 + Real.log (b : ℝ)) ^ d :=
    one_le_pow₀ (by linarith [Real.log_nonneg hb1])
  have hE : 1 ≤ E := by dsimp [E]; nlinarith
  let A := (80 + 16384 * (1 + finderRoot (2 * D) 2)) * H * E
  have hA : 0 ≤ A := by dsimp [A]; positivity [finderRoot_nonneg (2 * D) 2]
  have hcB (r : ℕ) (hr : r ≤ Q) : generalEventSearchConstant (B r hr) ≤ A := by
    have hh := hB r hr
    have h80 : 80 * H ≤ A := by
      dsimp [A]
      calc
        80 * H ≤ 80 * H * E := le_mul_of_one_le_right (by positivity) hE
        _ ≤ (80 + 16384 * (1 + finderRoot (2 * D) 2)) * H * E := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          linarith [finderRoot_nonneg (2 * D) 2]
    apply le_trans _ h80
    unfold generalEventSearchConstant
    linarith
  have hcF (r : ℕ) (hr : r ≤ Q) : detectorCoefficient (F r hr) b ≤ A := by
    have hh := detectorCoefficient_profile (F r hr) b d hb H θ hH hθ (hn r hr) (hp r hr)
    have hmore : 0 ≤ 80 * H * E := by positivity
    dsimp [A, E] at hmore ⊢
    nlinarith
  have hh := workCoefficient_le_common B F b A hA hcB hcF Q le_rfl
  convert hh using 1 <;> dsimp [A, E] <;> ring

end MonoidProduct.FixedHeight.GeneralFinder
