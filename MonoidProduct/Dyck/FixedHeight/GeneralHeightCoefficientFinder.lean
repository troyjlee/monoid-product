import MonoidProduct.Dyck.FixedHeight.GeneralSamplerFinishNormalize
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostCoefficient

set_option linter.style.header false

/-! # Explicit public-tier and physical-finder coefficient bounds -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 GeneralSamplerStage GeneralIsolation

/-- Public gap tier for target horizon `h` and event level `t`. -/
def generalHeightGapTier (h t : ℕ) : ℕ := 16 * 4 ^ (h - t)

/-- Public density tier for target horizon `h` and event level `t`. -/
def generalHeightDensityTier (h t : ℕ) : ℕ := 16 + 2 * (h - t)

/-- Public density grows only linearly in the target horizon. -/
theorem generalHeightDensityTier_le (h t : ℕ) :
    generalHeightDensityTier h t ≤ 16 + 2 * h := by unfold generalHeightDensityTier; omega

/-- Public gap growth has an explicit linear binary exponent. -/
theorem generalHeightGapTier_le (h t : ℕ) :
    generalHeightGapTier h t ≤ 2 ^ (2 * h + 4) := by
  unfold generalHeightGapTier
  calc
    _ ≤ 16 * 4 ^ h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by
      rw [show 16 = 2 ^ 4 by decide, show 4 = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
      congr 1
      omega

/-- The fourth-root leaf conversion is bounded by a simple linear density
factor, including the zero-density endpoint. -/
theorem finderRoot_density_le (D : ℕ) : finderRoot (2 * (D + 2)) 2 ≤ 4 * ((D : ℝ) + 2) := by
  let x : ℝ := 4 * ((D : ℝ) + 2)
  have hx : 1 ≤ x := by dsimp [x]; have := Nat.cast_nonneg (α := ℝ) D; linarith
  have hsq := Real.sq_sqrt (show 0 ≤ x by linarith)
  have hn := Real.sqrt_nonneg x
  have hs : Real.sqrt x ≤ x := by nlinarith
  have hsq2 := Real.sq_sqrt hn
  have hn2 := Real.sqrt_nonneg (Real.sqrt x)
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have hh : Real.sqrt (Real.sqrt x) ≤ x := by nlinarith
  convert hh using 1 <;> unfold finderRoot x <;> congr 2 <;> push_cast <;> ring

/-- The implemented inherited finder coefficient is at most a dyadic
exponential linear in horizon and event level, and contains no old budget. -/
theorem inheritedFinderCoefficient_dyadic (h q D : ℕ)
    (hq : q ≤ h) (hD : D ≤ 16 + 2 * h) :
    inheritedFinderCoefficient q D 1 ≤ (2 : ℝ) ^ (2 * h + 32 + 6 * q) := by
  have hu : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hh : (h : ℝ) ≤ (2 : ℝ) ^ h := by exact_mod_cast (Nat.lt_two_pow_self (n := h)).le
  have hq' : (q : ℝ) ≤ h := by exact_mod_cast hq
  have hD' : (D : ℝ) ≤ 16 + 2 * h := by exact_mod_cast hD
  have hsize : ((2 * (D + 2) + q + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (h + 6) := by
    rw [pow_add]
    norm_num
    push_cast
    linarith
  have hroot := finderRoot_density_le D
  have hdet : 80 + 16384 * (1 + finderRoot (2 * (D + 2)) 2) ≤ (2 : ℝ) ^ (h + 21) := by
    rw [pow_add]
    norm_num
    linarith
  have hpow : (33 : ℝ) ^ q ≤ (2 : ℝ) ^ (6 * q) := by
    calc
      _ ≤ ((2 : ℝ) ^ 6) ^ q := pow_le_pow_left₀ (by norm_num) (by norm_num) q
      _ = _ := (pow_mul _ _ _).symm
  unfold inheritedFinderCoefficient
  simp only [mul_one]
  calc
    _ ≤ 32 * (2 : ℝ) ^ (h + 6) * 2 ^ (h + 21) * 2 ^ (6 * q) := by
      gcongr
      have := finderRoot_nonneg (2 * (D + 2)) 2
      positivity
    _ = _ := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      ring

/-- The implemented fixed-confidence round count has linear binary growth. -/
theorem finderRounds_dyadic (h q D : ℕ) (hq : q ≤ h) (hD : D ≤ 16 + 2 * h) :
    (GeneralFinder.finderRounds (D + 2) q : ℝ) + 64 ≤ (2 : ℝ) ^ (h + 8) := by
  have hu : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hh : (h : ℝ) ≤ (2 : ℝ) ^ h := by exact_mod_cast (Nat.lt_two_pow_self (n := h)).le
  have hq' : (q : ℝ) ≤ h := by exact_mod_cast hq
  have hD' : (D : ℝ) ≤ 16 + 2 * h := by exact_mod_cast hD
  unfold GeneralFinder.finderRounds
  rw [pow_add]
  norm_num
  push_cast
  linarith

/-- The physical allowance and gap factor has a linear binary exponent. -/
theorem sampler_allowance_dyadic (h G : ℕ) (hG : G ≤ 2 ^ (2 * h + 4)) :
    ((G : ℝ) + 1) * (1 + (1073741824 : ℝ) + 3 * (2048 * 1024)) ≤
      (2 : ℝ) ^ (2 * h + 36) := by
  have hG' : (G : ℝ) ≤ (2 : ℝ) ^ (2 * h + 4) := by exact_mod_cast hG
  have hu : (1 : ℝ) ≤ 2 ^ (2 * h + 4) := one_le_pow₀ (by norm_num)
  have hsum : (G : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * h + 5) := by
    rw [show 2 * h + 5 = (2 * h + 4) + 1 by omega, pow_succ]
    linarith
  calc
    _ ≤ (2 : ℝ) ^ (2 * h + 5) * 2 ^ 31 := by
      apply mul_le_mul hsum (by norm_num) (by norm_num) (by positivity)
    _ = _ := by rw [← pow_add]

end MonoidProduct.FixedHeight
