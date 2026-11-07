import MonoidProduct.Dyck.M2.StratifiedStageScalar

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Physical-length scaling of the actual mask detector caps -/
namespace MonoidProduct.M2

/-- With a constant multiple of eligible count as volume cap, the exact
balanced detector scale has the required public block-size saving. -/
theorem eligibleDetectorScale_stratified {K : ℝ} (hK : 0 ≤ K) {b k : ℕ}
    (hb : 0 < b) (C : ℕ) :
    eligibleDetectorScale K b k (C * k) =
      K * ((C : ℝ) + 1) ^ (1 / 4 : ℝ) * Real.sqrt ((k : ℝ) * b) *
        (b : ℝ) ^ (-1 / 4 : ℝ) := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hkr : (0 : ℝ) ≤ k := by positivity
  have hC : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  have hsq : Real.sqrt ((b : ℝ) * k) * Real.sqrt ((k : ℝ) + C * k) =
      Real.sqrt (b : ℝ) * Real.sqrt ((C : ℝ) + 1) * k := by
    rw [show (k : ℝ) + C * k = ((C : ℝ) + 1) * k by ring,
      Real.sqrt_mul hbr.le, Real.sqrt_mul hC.le]
    calc
      _ = Real.sqrt (b : ℝ) * Real.sqrt ((C : ℝ) + 1) *
          (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hkr]
  unfold eligibleDetectorScale
  push_cast
  rw [show K * Real.sqrt ((b : ℝ) * k) * (K * Real.sqrt ((k : ℝ) + C * k)) =
      K ^ 2 * (Real.sqrt ((b : ℝ) * k) * Real.sqrt ((k : ℝ) + C * k)) by ring,
    hsq, Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK,
    Real.sqrt_mul (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    Real.sqrt_mul (Real.sqrt_nonneg _)]
  have hbquarter : Real.sqrt (Real.sqrt (b : ℝ)) = (b : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hbr.le]
    norm_num
  have hCquarter : Real.sqrt (Real.sqrt ((C : ℝ) + 1)) =
      ((C : ℝ) + 1) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hC.le]
    norm_num
  have hbcombine : Real.sqrt (b : ℝ) * (b : ℝ) ^ (-1 / 4 : ℝ) =
      (b : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hbr]
    norm_num
  rw [hbquarter, hCquarter, Real.sqrt_mul hkr]
  calc
    _ = K * ((C : ℝ) + 1) ^ (1 / 4 : ℝ) * Real.sqrt (k : ℝ) *
        (Real.sqrt (b : ℝ) * (b : ℝ) ^ (-1 / 4 : ℝ)) := by rw [hbcombine]; ring
    _ = _ := by ring

/-- The quarter-root volume coefficient is bounded by a fixed public constant. -/
theorem eligibleDetectorScale_stratified_le {K : ℝ} (hK : 0 ≤ K) {b k : ℕ}
    (hb : 0 < b) (C : ℕ) :
    eligibleDetectorScale K b k (C * k) ≤
      K * ((C : ℝ) + 1) * Real.sqrt ((k : ℝ) * b) * (b : ℝ) ^ (-1 / 4 : ℝ) := by
  rw [eligibleDetectorScale_stratified hK hb C]
  have hc : ((C : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ (C : ℝ) + 1 := by
    calc
      _ ≤ ((C : ℝ) + 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
        (by have := Nat.cast_nonneg (α := ℝ) C; linarith) (by norm_num)
      _ = _ := Real.rpow_one _
  gcongr

/-- The original physical length controls the stage's public balanced scale
whenever its block size has the stated constant-factor cap. -/
theorem eligibleDetectorScale_padded_le {K : ℝ} (hK : 0 ≤ K) {n b : ℕ}
    (hb : 0 < b) (C D : ℕ) (hcap : b ≤ D * n) :
    eligibleDetectorScale K b (paddingBlocks n b) (C * paddingBlocks n b) ≤
      K * ((C : ℝ) + 1) * Real.sqrt ((D : ℝ) + 1) * Real.sqrt (n : ℝ) *
        (b : ℝ) ^ (-1 / 4 : ℝ) := by
  have h := eligibleDetectorScale_stratified_le hK (k := paddingBlocks n b) hb C
  have hN : (paddingBlocks n b : ℝ) * b ≤ ((D : ℝ) + 1) * n := by
    exact_mod_cast blockPaddedLength_le_multiple n D hb hcap
  have hs := Real.sqrt_le_sqrt hN
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (D : ℝ) + 1)] at hs
  calc
    _ ≤ _ := h
    _ ≤ K * ((C : ℝ) + 1) * (Real.sqrt ((D : ℝ) + 1) * Real.sqrt (n : ℝ)) *
        (b : ℝ) ^ (-1 / 4 : ℝ) := by gcongr
    _ = _ := by ring

end MonoidProduct.M2
