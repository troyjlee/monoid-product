import MonoidProduct.Dyck.FixedHeight.GeneralHeightCoefficientResources
import MonoidProduct.Dyck.FixedHeight.GeneralHeightInductionStep

set_option linter.style.header false
set_option maxRecDepth 20000

/-! # Height budget of the implemented simultaneous induction step -/
namespace MonoidProduct.FixedHeight
open GeneralSamplerStage GeneralTerminal

/-- The physical product resources on the actual descending carrier tiers
satisfy an absolute dyadic bound. -/
theorem heightProductResourceCoefficient_dyadic (h t : ℕ) (ht : t ≤ h) :
    heightProductResourceCoefficient h t ≤ (2 : ℝ)^(16384*(h+(t+1)^2)) := by
  have hs := productStepCoefficient_dyadic h t (carrierTierLower h (t+1))
    (carrierTierUpper h (t+1)) t (heightLogDegree t) le_rfl ht
    (generalHeightDensityTier_le h (t+1)) (generalHeightGapTier_le h (t+1))
    (show heightLogDegree t ≤ 2*t by unfold heightLogDegree; omega)
  have he : heightProductCoefficient h t 1 = productStepCoefficient t
      (carrierTierLower h (t+1)) (carrierTierUpper h (t+1)) t (heightLogDegree t) := by
    unfold heightProductCoefficient productStepCoefficient
    simp only [mul_one]
  rw [← he] at hs
  have hu : (1 : ℝ) ≤ 2^(8192*(h+(t+1)^2)) := one_le_pow₀ (by norm_num)
  unfold heightProductResourceCoefficient
  calc
    _ ≤ (2 : ℝ)^19 * 2^(8192*(h+(t+1)^2)) := by nlinarith
    _ = 2^(19+8192*(h+(t+1)^2)) := (pow_add _ _ _).symm
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      have : 1 ≤ (t+1)^2 := Nat.one_le_pow _ _ (by omega)
      omega

/-- The exact implemented height step consumes any explicit raw-charge bound
linearly. The remaining premise is only the scalar raw coefficient estimate. -/
theorem heightStepCoefficient_dyadic (h t c : ℕ) (C : ℝ) (ht : t ≤ h)
    (hC : 0 ≤ C) (hc : C ≤ (2 : ℝ)^(c*(h+(t+1)^2))) :
    heightStepCoefficient h t C ≤ (2 : ℝ)^((c+16448)*(h+(t+1)^2)) := by
  let B := h+(t+1)^2
  have hB : 1 ≤ B := by dsimp [B]; nlinarith
  have htB : t+1 ≤ B := by dsimp [B]; nlinarith
  have hp := heightProductResourceCoefficient_dyadic h t ht
  have hi : 1/heightDelta (t+1) ≤ (2 : ℝ)^(2*t+2) := by
    rw [← samplerNu_half_eq_next_delta]
    exact samplerNu_half_inverse_dyadic t
  have hν := heightDelta_pos (t+1)
  have hm : 5*C/heightDelta (t+1) ≤ (2 : ℝ)^(c*B+2*t+5) := by
    rw [div_eq_mul_one_div]
    calc
      _ ≤ (2 : ℝ)^3 * 2^(c*B) * 2^(2*t+2) := by
        apply mul_le_mul _ hi (by positivity) (by positivity)
        exact mul_le_mul (by norm_num) hc hC (by positivity)
      _ = _ := by simp only [← pow_add]; congr 1 <;> omega
  let E := (c+16384)*B
  have hp' : heightProductResourceCoefficient h t ≤ (2 : ℝ)^E := by
    apply hp.trans
    apply pow_le_pow_right₀ (by norm_num)
    change 16384*B ≤ (c+16384)*B
    rw [Nat.add_mul]
    omega
  have hm' : 5*C/heightDelta (t+1) ≤ (2 : ℝ)^E := by
    apply hm.trans
    apply pow_le_pow_right₀ (by norm_num)
    dsimp [E]
    rw [Nat.add_mul]
    omega
  have hu : (1 : ℝ) ≤ 2^E := one_le_pow₀ (by norm_num)
  unfold heightStepCoefficient
  calc
    _ ≤ (2 : ℝ)^4 * 2^E := by nlinarith
    _ = 2^(4+E) := (pow_add _ _ _).symm
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      change 4+E ≤ (c+16448)*B
      dsimp [E]
      simp only [Nat.add_mul]
      omega
end MonoidProduct.FixedHeight
