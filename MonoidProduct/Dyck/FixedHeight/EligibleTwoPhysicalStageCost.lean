import MonoidProduct.Dyck.FixedHeight.EligibleTwoScalePreparation

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Physical block-size saving of the concrete level-two detector -/
namespace MonoidProduct.FixedHeight.EligibleTwoPhysicalStage
open MonoidProduct.M2 CarrierBase CarrierThinning EligibleOneIsolation

/-- Exact public scale of an E₂ promise detector, before its multiplicity saving. -/
theorem detectorScale_quarter {K : ℝ} (hK : 0 ≤ K) (b k W : ℕ) :
    liftDetectorScale (eligibleTwoNegative K b) (eligibleTwoPositive K b) b k W =
      K * levelTwoLog b * (b : ℝ) ^ (1 / 8 : ℝ) *
        ((b : ℝ) * k * (k + W)) ^ (1 / 4 : ℝ) := by
  unfold liftDetectorScale eligibleTwoNegative eligibleTwoPositive
  have hl : 0 ≤ levelTwoLog b := (levelTwoLog_pos b).le
  rw [show K * levelTwoLog b * Real.sqrt ((b : ℝ) * k) *
      (K * (b : ℝ) ^ (1 / 4 : ℝ) * levelTwoLog b * Real.sqrt ((k : ℝ) + W)) =
      (K * levelTwoLog b) ^ 2 * (b : ℝ) ^ (1 / 4 : ℝ) *
        (Real.sqrt ((b : ℝ) * k) * Real.sqrt ((k : ℝ) + W)) by ring,
    ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (b : ℝ) * k),
    Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (mul_nonneg hK hl)]
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ b),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (b : ℝ) * k * (k + W))]
  norm_num

/-- A bounded physical scale loses only a fixed factor to block-count rounding. -/
theorem Parameters.sizeCap_mul_le {n : ℕ} (p : Parameters n) (D : ℕ)
    (hcap : p.B ≤ D * p.k) : p.B * p.sizeCap ≤ (1 + 2 * D) * p.k := by
  have h := Nat.div_mul_le_self p.k p.B
  unfold Parameters.sizeCap
  nlinarith

/-- Carrier and volume ceilings share the same inverse-block scale. -/
theorem Parameters.totalCap_mul_le {n : ℕ} (p : Parameters n) (D : ℕ)
    (hcap : p.B ≤ D * p.k) :
    p.B * (p.sizeCap + p.volumeBudget) ≤ (1 + p.C + 3 * D) * (p.k + p.W) := by
  have h := Nat.div_mul_le_self p.k p.B
  have hv := Nat.div_mul_le_self (p.C * (p.k + p.W)) p.B
  unfold Parameters.sizeCap Parameters.volumeBudget
  nlinarith

/-- Uniform coefficient for a scale bounded by a public multiple of host length. -/
noncomputable def capCoefficient (F : EligibleTwoDetectorFamily) (C D e a : ℕ) : ℝ :=
  32768 * (e + a : ℕ) * F.coefficient * ((1 + 2 * (D : ℝ)) * (1 + C + 3 * D)) /
    (1 - liftThresholdRatio (1 / 8)) ^ 2

/-- Every cap coefficient is nonnegative. -/
theorem capCoefficient_nonneg (F : EligibleTwoDetectorFamily) (C D e a : ℕ) :
    0 ≤ capCoefficient F C D e a := by
  have := F.coefficient_ge_one
  unfold capCoefficient
  positivity

/-- An actual E₂ detector's cap saves an eighth power of physical block size,
with only the explicit squared logarithm of that public block size. -/
theorem capBound_volumeScale (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (D : ℕ) (hcap : p.B ≤ D * p.k) :
    capBound F p ≤ capCoefficient F p.C D p.e p.a *
      ((p.k : ℝ) * (p.k + p.W)) ^ (1 / 4 : ℝ) *
      levelTwoLog p.B * (p.B : ℝ) ^ (-1 / 8 : ℝ) := by
  have hB : (0 : ℝ) < p.B := by exact_mod_cast p.thinning_pos
  have hK : 0 ≤ F.coefficient := by linarith [F.coefficient_ge_one]
  let A : ℝ := (1 + 2 * (D : ℝ)) * (1 + p.C + 3 * D)
  have hA : 1 ≤ A := by
    dsimp [A]
    have := Nat.cast_nonneg (α := ℝ) D
    have := Nat.cast_nonneg (α := ℝ) p.C
    nlinarith
  have hk : (p.sizeCap : ℝ) ≤ (1 + 2 * (D : ℝ)) * p.k / p.B := by
    apply (le_div_iff₀ hB).mpr
    have h := p.sizeCap_mul_le D hcap
    exact_mod_cast (by nlinarith : p.sizeCap * p.B ≤ (1 + 2 * D) * p.k)
  have hv : (p.sizeCap : ℝ) + p.volumeBudget ≤
      (1 + (p.C : ℝ) + 3 * D) * (p.k + p.W) / p.B := by
    apply (le_div_iff₀ hB).mpr
    have h := p.totalCap_mul_le D hcap
    exact_mod_cast (by nlinarith : (p.sizeCap + p.volumeBudget) * p.B ≤
      (1 + p.C + 3 * D) * (p.k + p.W))
  have hprod : (p.B : ℝ) * p.sizeCap * (p.sizeCap + p.volumeBudget) ≤
      A * ((p.k : ℝ) * (p.k + p.W)) / p.B := by
    calc
      _ ≤ (p.B : ℝ) * ((1 + 2 * (D : ℝ)) * p.k / p.B) *
          ((1 + (p.C : ℝ) + 3 * D) * (p.k + p.W) / p.B) := by gcongr
      _ = _ := by dsimp [A]; field_simp
  have hroot := Real.rpow_le_rpow (by positivity) hprod (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hAroot : A ^ (1 / 4 : ℝ) ≤ A := by
    calc
      _ ≤ A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
      _ = _ := Real.rpow_one _
  have heq : (A * ((p.k : ℝ) * (p.k + p.W)) / p.B) ^ (1 / 4 : ℝ) =
      A ^ (1 / 4 : ℝ) * ((p.k : ℝ) * (p.k + p.W)) ^ (1 / 4 : ℝ) *
        (p.B : ℝ) ^ (-1 / 4 : ℝ) := by
    rw [Real.div_rpow (by positivity) hB.le,
      Real.mul_rpow (x := A) (by positivity) (by positivity),
      show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.rpow_neg hB.le]
    ring
  rw [heq] at hroot
  have hs : liftDetectorScale (eligibleTwoNegative F.coefficient p.scale)
      (eligibleTwoPositive F.coefficient p.scale) p.scale p.sizeCap p.volumeBudget ≤
      F.coefficient * A * ((p.k : ℝ) * (p.k + p.W)) ^ (1 / 4 : ℝ) *
        levelTwoLog p.B * (p.B : ℝ) ^ (-1 / 8 : ℝ) := by
    rw [detectorScale_quarter hK]
    change F.coefficient * levelTwoLog p.B * (p.B : ℝ) ^ (1 / 8 : ℝ) * _ ≤ _
    have hAr := mul_le_mul_of_nonneg_right hAroot
      (show 0 ≤ ((p.k : ℝ) * (p.k + p.W)) ^ (1 / 4 : ℝ) *
        (p.B : ℝ) ^ (-1 / 4 : ℝ) by positivity)
    have hroot' : (↑p.B * ↑p.sizeCap * (↑p.sizeCap + ↑p.volumeBudget) : ℝ) ^ (1 / 4 : ℝ) ≤
        A * ((p.k : ℝ) * (p.k + p.W)) ^ (1 / 4 : ℝ) * (p.B : ℝ) ^ (-1 / 4 : ℝ) :=
      hroot.trans (by simpa only [mul_assoc] using hAr)
    have hh := mul_le_mul_of_nonneg_left hroot' 
      (show 0 ≤ F.coefficient * levelTwoLog p.B * (p.B : ℝ) ^ (1 / 8 : ℝ) by
        have := (levelTwoLog_pos p.B).le; positivity)
    have hp : (p.B : ℝ) ^ (1 / 8 : ℝ) * (p.B : ℝ) ^ (-1 / 4 : ℝ) =
        (p.B : ℝ) ^ (-1 / 8 : ℝ) := by rw [← Real.rpow_add hB]; norm_num
    calc
      _ ≤ F.coefficient * levelTwoLog p.B * (p.B : ℝ) ^ (1 / 8 : ℝ) *
          (A * ((p.k : ℝ) * (p.k + p.W)) ^ (1 / 4 : ℝ) *
            (p.B : ℝ) ^ (-1 / 4 : ℝ)) := hh
      _ = F.coefficient * A * ((p.k : ℝ) * (p.k + p.W)) ^ (1 / 4 : ℝ) *
          levelTwoLog p.B * ((p.B : ℝ) ^ (1 / 8 : ℝ) *
            (p.B : ℝ) ^ (-1 / 4 : ℝ)) := by ring
      _ = _ := by rw [hp]
  have hm := mul_le_mul_of_nonneg_left hs
    (show (0 : ℝ) ≤ 32768 * (p.e + p.a : ℕ) by positivity)
  have hd := div_le_div_of_nonneg_right hm (sq_nonneg (1 - liftThresholdRatio (1 / 8)))
  unfold capBound scheduleBound liftScheduleConstant
  convert hd using 1 <;> dsimp [capCoefficient, A] <;> ring

end MonoidProduct.FixedHeight.EligibleTwoPhysicalStage
