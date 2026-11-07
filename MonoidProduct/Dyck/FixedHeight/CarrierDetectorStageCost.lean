import MonoidProduct.Dyck.FixedHeight.CarrierScalePreparation
import MonoidProduct.Dyck.M2.StratifiedScaleCost

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Public normalization of actual carrier detector costs -/
namespace MonoidProduct.FixedHeight.CarrierDetectorStage
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- The public fourth-root volume scale uses only the original local carrier. -/
noncomputable def volumeScale (b k W : ℕ) : ℝ :=
  (b : ℝ) ^ (1 / 4 : ℝ) * ((k : ℝ) * (k + W)) ^ (1 / 4 : ℝ)

/-- The public fourth-root volume scale is nonnegative, including empty carriers. -/
theorem volumeScale_nonneg (b k W : ℕ) : 0 ≤ volumeScale b k W := by
  unfold volumeScale
  positivity

/-- The balanced native detector scale is exactly a fourth root. -/
theorem detectorScale_quarter {K : ℝ} (hK : 0 ≤ K) (b k W : ℕ) :
    eligibleDetectorScale K b k W = K * ((b : ℝ) * k * (k + W)) ^ (1 / 4 : ℝ) := by
  unfold eligibleDetectorScale
  push_cast
  rw [show K * Real.sqrt ((b : ℝ) * k) * (K * Real.sqrt ((k : ℝ) + W)) =
    K ^ 2 * (Real.sqrt ((b : ℝ) * k) * Real.sqrt ((k : ℝ) + W)) by ring,
    ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (b : ℝ) * k),
    Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (b : ℝ) * k * (k + W))]
  norm_num

/-- Division rounding and two boundary groups cost only a fixed carrier factor. -/
theorem Parameters.sizeCap_mul_le {n : ℕ} (p : Parameters n) (D : ℕ)
    (hcap : p.B ≤ D * p.k) : p.B * p.sizeCap ≤ (1 + 2 * D) * p.k := by
  have h := Nat.div_mul_le_self p.k p.B
  unfold Parameters.sizeCap
  nlinarith

/-- The positive budget ceiling and selected carrier cap share the same inverse-block scale. -/
theorem Parameters.totalCap_mul_le {n : ℕ} (p : Parameters n) (D : ℕ)
    (hcap : p.B ≤ D * p.k) :
    p.B * (p.sizeCap + p.volumeBudget) ≤ (1 + p.C + 3 * D) * (p.k + p.W) := by
  have h := Nat.div_mul_le_self p.k p.B
  have hv := Nat.div_mul_le_self (p.C * (p.k + p.W)) p.B
  unfold Parameters.sizeCap Parameters.volumeBudget
  nlinarith

/-- A deliberately loose absolute coefficient for a public scale cap `B ≤ D*k`. -/
noncomputable def capCoefficient (F : DetectorFamily) (C D e a : ℕ) : ℝ :=
  32768 * (e + a : ℕ) * F.coefficient * (3 * (1 + 2 * (D : ℝ)) * (1 + C + 3 * D)) /
    (1 - thresholdRatio) ^ 2

/-- This public coefficient is nonnegative. -/
theorem capCoefficient_nonneg (F : DetectorFamily) (C D e a : ℕ) :
    0 ≤ capCoefficient F C D e a := by
  have := F.coefficient_ge_one
  unfold capCoefficient
  positivity

/-- The actual native public cap saves a quarter power of the thinning factor. -/
theorem capBound_volumeScale (F : DetectorFamily) {n : ℕ} (p : Parameters n)
    (D : ℕ) (hcap : p.B ≤ D * p.k) :
    capBound F p ≤ capCoefficient F p.C D p.e p.a * volumeScale p.b p.k p.W *
      (p.B : ℝ) ^ (-1 / 4 : ℝ) := by
  have hB : (0 : ℝ) < p.B := by exact_mod_cast p.thinning_pos
  have hK : 0 ≤ F.coefficient := by linarith [F.coefficient_ge_one]
  let L : ℝ := 3 * (1 + 2 * (D : ℝ)) * (1 + p.C + 3 * D)
  have hL : 1 ≤ L := by
    dsimp [L]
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
  have hprod : (p.scale : ℝ) * p.sizeCap * (p.sizeCap + p.volumeBudget) ≤
      L * ((p.b : ℝ) * p.k * (p.k + p.W)) / p.B := by
    calc
      _ ≤ (p.scale : ℝ) * ((1 + 2 * (D : ℝ)) * p.k / p.B) *
          ((1 + (p.C : ℝ) + 3 * D) * (p.k + p.W) / p.B) := by gcongr
      _ = _ := by dsimp [Parameters.scale, L]; push_cast; field_simp <;> ring
  have hroot := Real.rpow_le_rpow (by positivity) hprod (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hLroot : L ^ (1 / 4 : ℝ) ≤ L := by
    calc
      _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = _ := Real.rpow_one _
  have heq : (L * ((p.b : ℝ) * p.k * (p.k + p.W)) / p.B) ^ (1 / 4 : ℝ) =
      L ^ (1 / 4 : ℝ) * volumeScale p.b p.k p.W * (p.B : ℝ) ^ (-1 / 4 : ℝ) := by
    have hbase : ((p.b : ℝ) * p.k * (p.k + p.W)) ^ (1 / 4 : ℝ) =
        volumeScale p.b p.k p.W := by
      unfold volumeScale
      rw [mul_assoc, Real.mul_rpow (by positivity) (by positivity)]
    rw [Real.div_rpow (by positivity) hB.le,
      Real.mul_rpow (x := L) (by positivity) (by positivity), hbase,
      show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.rpow_neg hB.le]
    ring
  rw [heq] at hroot
  have hs : eligibleDetectorScale F.coefficient p.scale p.sizeCap p.volumeBudget ≤
      F.coefficient * L * volumeScale p.b p.k p.W * (p.B : ℝ) ^ (-1 / 4 : ℝ) := by
    rw [detectorScale_quarter hK]
    calc
      _ ≤ F.coefficient * (L ^ (1 / 4 : ℝ) * volumeScale p.b p.k p.W *
          (p.B : ℝ) ^ (-1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hroot hK
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_left hLroot
          (show 0 ≤ F.coefficient * volumeScale p.b p.k p.W *
            (p.B : ℝ) ^ (-1 / 4 : ℝ) by
            have := volumeScale_nonneg p.b p.k p.W; positivity)
        convert hm using 1 <;> ring
  have hm := mul_le_mul_of_nonneg_left hs
    (show (0 : ℝ) ≤ 32768 * (p.e + p.a : ℕ) by positivity)
  have hd := div_le_div_of_nonneg_right hm (sq_nonneg (1 - thresholdRatio))
  unfold capBound scheduleBound eligibleScheduleConstant
  convert hd using 1 <;> dsimp [capCoefficient, L] <;> ring


/-- The actual stage has a common all-input count envelope at every public scale. -/
theorem preparation_cost_uniform (F : DetectorFamily) {n : ℕ} (p : Parameters n)
    (D : ℕ) (ha : 0 < p.a) (hcap : p.B ≤ D * p.k) (x : M2Word n) :
    (preparation F p).cost x ≤
      (3 * (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) * capCoefficient F p.C D p.e p.a) *
        volumeScale p.b p.k p.W * rootEnvelope (CarrierBase.localResetCount x p.J p.S) *
          (p.B : ℝ) ^ (-1 / 8 : ℝ) := by
  have hb0 : (0 : ℝ) < p.B := by exact_mod_cast p.thinning_pos
  have hb1 : (1 : ℝ) ≤ p.B := by exact_mod_cast p.thinning_pos
  have hA := capCoefficient_nonneg F p.C D p.e p.a
  have hn0 := volumeScale_nonneg p.b p.k p.W
  have hd : 1 ≤ 8 + 4 / (1 - stageEnvelopeRatio) ^ 2 := by
    have hh : 0 ≤ (4 : ℝ) / (1 - stageEnvelopeRatio) ^ 2 := by positivity
    linarith
  have hpow := Real.rpow_nonneg hb0.le (-1 / 8 : ℝ)
  by_cases hμ : 2 ≤ (CarrierBase.localResetCount x p.J p.S : ℝ) / p.B
  · have hm0 : (0 : ℝ) < CarrierBase.localResetCount x p.J p.S := by
      have hh := (le_div_iff₀ hb0).mp hμ
      nlinarith
    have hm1 : (1 : ℝ) ≤ CarrierBase.localResetCount x p.J p.S := by
      exact_mod_cast (show 0 < CarrierBase.localResetCount x p.J p.S by exact_mod_cast hm0)
    have he := reciprocal_eighth_compare hm0
      (show (0 : ℝ) < (CarrierBase.localResetCount x p.J p.S : ℝ) + 1 by positivity)
      (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : (CarrierBase.localResetCount x p.J p.S : ℝ) + 1 ≤
        2 * CarrierBase.localResetCount x p.J p.S)
    have h := (preparation_cost_envelope F p ha x hμ).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (capBound_volumeScale F p D hcap)
          (show 0 ≤ 8 + 4 / (1 - stageEnvelopeRatio) ^ 2 by positivity))
        (show 0 ≤ ((CarrierBase.localResetCount x p.J p.S : ℝ) / p.B) ^
          (-1 / 8 : ℝ) by positivity))
    have hf := stage_density_power_factor hm0 hb0
    have hre : (CarrierBase.localResetCount x p.J p.S : ℝ) ^ (-1 / 8 : ℝ) ≤
        2 * rootEnvelope (CarrierBase.localResetCount x p.J p.S) := he
    have hr := rootEnvelope_pos (CarrierBase.localResetCount x p.J p.S)
    calc
      _ ≤ _ := h
      _ = capCoefficient F p.C D p.e p.a * volumeScale p.b p.k p.W *
          (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) *
          ((CarrierBase.localResetCount x p.J p.S : ℝ) ^ (-1 / 8 : ℝ) *
            (p.B : ℝ) ^ (-1 / 8 : ℝ)) := by rw [← hf]; ring
      _ ≤ _ := by
        have h3 : (CarrierBase.localResetCount x p.J p.S : ℝ) ^ (-1 / 8 : ℝ) ≤
            3 * rootEnvelope (CarrierBase.localResetCount x p.J p.S) := by linarith
        have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hpow)
          (show 0 ≤ capCoefficient F p.C D p.e p.a * volumeScale p.b p.k p.W *
            (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) by positivity)
        convert hh using 1 <;> ring
  · have hm : (CarrierBase.localResetCount x p.J p.S : ℝ) + 1 ≤ 3 * p.B := by
      have hh := (div_lt_iff₀ hb0).mp (lt_of_not_ge hμ)
      linarith
    have he := reciprocal_eighth_compare hb0
      (show (0 : ℝ) < (CarrierBase.localResetCount x p.J p.S : ℝ) + 1 by positivity)
      (by norm_num : (1 : ℝ) ≤ 3) hm
    have hre : (p.B : ℝ) ^ (-1 / 8 : ℝ) ≤
        3 * rootEnvelope (CarrierBase.localResetCount x p.J p.S) := he
    have hbq : (p.B : ℝ) ^ (-1 / 4 : ℝ) =
        (p.B : ℝ) ^ (-1 / 8 : ℝ) * (p.B : ℝ) ^ (-1 / 8 : ℝ) := by
      rw [← Real.rpow_add hb0]
      norm_num
    have h := (preparation_cost_cap F p x).trans (capBound_volumeScale F p D hcap)
    rw [hbq] at h
    have hr := rootEnvelope_pos (CarrierBase.localResetCount x p.J p.S)
    calc
      _ ≤ _ := h
      _ ≤ _ := by
        have h3 : (p.B : ℝ) ^ (-1 / 8 : ℝ) ≤
            3 * (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) *
              rootEnvelope (CarrierBase.localResetCount x p.J p.S) := by nlinarith
        have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hpow)
          (mul_nonneg hA hn0)
        convert hh using 1 <;> ring

end MonoidProduct.FixedHeight.CarrierDetectorStage
