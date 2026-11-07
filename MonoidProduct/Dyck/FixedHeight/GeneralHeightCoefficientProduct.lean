import MonoidProduct.Dyck.FixedHeight.GeneralHeightCoefficientSampler
import MonoidProduct.Dyck.FixedHeight.GeneralProductTransferRoot

set_option linter.style.header false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

/-! # Explicit height bounds for the implemented full-product raw coefficients -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 GeneralSamplerStage GeneralIsolation GeneralTerminal

/-- The explicit overlap-volume allowance is at most exponential linear in level. -/
theorem product_volume_factor_dyadic (q t : ℕ) (hq : q ≤ t) :
    (((q + 2) ^ 2 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * t + 5) := by
  have hqt : q + 2 ≤ 2 ^ (t + 2) := (Nat.add_le_add_right hq 2).trans
    (Nat.lt_two_pow_self (n := t + 2)).le
  have hs : (((q + 2) ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * t + 4) := by
    have hh := Nat.pow_le_pow_left hqt 2
    have he : (2 ^ (t + 2) : ℕ) ^ 2 = 2 ^ (2 * t + 4) := by rw [← pow_mul]; congr 1; ring
    rw [he] at hh
    exact_mod_cast hh
  have hu : (1 : ℝ) ≤ 2 ^ (2 * t + 4) := one_le_pow₀ (by norm_num)
  have he : (2 : ℝ) ^ (2 * t + 5) = 2 ^ (2 * t + 4) * 2 := pow_succ _ _
  rw [he]
  linarith

/-- The fixed512-event terminal contributes an absolute, explicitly bounded constant. -/
theorem fixedProductTerminalCoefficient_dyadic :
    fixedProductTerminalCoefficient ≤ (2 : ℝ) ^ 1566 := by
  unfold fixedProductTerminalCoefficient
  have hp : (5 : ℝ) ^ 512 ≤ ((2 : ℝ) ^ 3) ^ 512 :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    _ ≤ (2 : ℝ) ^ 30 * ((2 : ℝ) ^ 3) ^ 512 :=
      mul_le_mul (by norm_num) hp (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_add]

/-- Dense physical fresh-work coefficient has the same quadratic per-level
budget as the ordinary fresh-work coefficient, with explicit volume allowance. -/
theorem denseFreshProductCoefficient_dyadic (h q G D t d : ℕ)
    (hqt : q ≤ t) (hth : t ≤ h) (hD : D ≤ 16 + 2 * h)
    (hG : G ≤ 2 ^ (2 * h + 4)) (hd : d ≤ 2 * t) :
    denseFreshProductCoefficient q G D t d ((q + 2) ^ 2) ≤
      (2 : ℝ) ^ (512 * (h + (t + 1) ^ 2)) := by
  have hf := freshChargeCoefficient_dyadic h q G D t d hqt hth hD hG hd
  have hv := product_volume_factor_dyadic q t hqt
  have hn : 0 ≤ GeneralFinish.freshChargeCoefficient q G D t d := by
    unfold GeneralFinish.freshChargeCoefficient inheritedFinderCoefficient
    have := finderRoot_nonneg (2 * (D + 2)) 2
    have := samplerAlpha_pos (t + 1)
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1024)
    positivity
  have he : denseFreshProductCoefficient q G D t d ((q + 2) ^ 2) =
      GeneralFinish.freshChargeCoefficient q G D t d * ((((q + 2) ^ 2 : ℕ) : ℝ) + 1) / 2 := by
    unfold denseFreshProductCoefficient GeneralFinish.freshChargeCoefficient
    ring
  rw [he]
  calc
    _ ≤ GeneralFinish.freshChargeCoefficient q G D t d * ((((q + 2) ^ 2 : ℕ) : ℝ) + 1) :=
      div_le_self (by positivity) (by norm_num)
    _ ≤ (2 : ℝ) ^ (256 * (h + (t + 1) ^ 2)) * 2 ^ (2 * t + 5) :=
      mul_le_mul hf hv (by positivity) (by positivity)
    _ = 2 ^ (256 * (h + (t + 1) ^ 2) + (2 * t + 5)) := (pow_add _ _ _).symm
    _ ≤ _ := by apply pow_le_pow_right₀ (by norm_num); nlinarith

/-- The actual fixed-terminal and successor finishing coefficient has an
absolute dyadic budget, including the large but height-independent terminal. -/
theorem denseProductFinishCoefficient_dyadic (h q G t : ℕ)
    (hqt : q ≤ t) (hG : G ≤ 2 ^ (2 * h + 4)) :
    denseProductFinishCoefficient G 1024 ((q + 2) ^ 2) ≤
      (2 : ℝ) ^ (2048 * (h + (t + 1) ^ 2)) := by
  have ha := sampler_allowance_dyadic h G hG
  have hv := product_volume_factor_dyadic q t hqt
  have hg := stageEnvelope_inverse_gap_le
  have hgap : 0 < 1 - stageEnvelopeRatio := by linarith [stageEnvelopeRatio_mem.2]
  have ht : 24 * fixedProductTerminalCoefficient ≤ (2 : ℝ) ^ 1571 := by
    calc
      _ ≤ (2 : ℝ) ^ 5 * 2 ^ 1566 :=
        mul_le_mul (by norm_num) fixedProductTerminalCoefficient_dyadic
          (by unfold fixedProductTerminalCoefficient; positivity) (by positivity)
      _ = _ := by rw [← pow_add]
  have hs : (24 * 40 * (((G : ℝ) + 1) * (1 + 1073741824 + 3 * (2048 * 1024))) /
      (1 - stageEnvelopeRatio)) * ((((q + 2) ^ 2 : ℕ) : ℝ) + 1) ≤
        (2 : ℝ) ^ (2 * h + 2 * t + 56) := by
    rw [div_eq_mul_one_div]
    calc
      _ ≤ (2 : ℝ) ^ 10 * 2 ^ (2 * h + 36) * 2 ^ 5 * 2 ^ (2 * t + 5) := by
        apply mul_le_mul _ hv (by positivity) (by positivity)
        apply mul_le_mul _ (by norm_num at hg ⊢; exact hg) (by positivity) (by positivity)
        exact mul_le_mul (by norm_num) ha (by positivity) (by positivity)
      _ = _ := by simp only [← pow_add]; congr 1; omega
  let E := 2048 * (h + (t + 1) ^ 2) - 1
  have ht' : (2 : ℝ) ^ 1571 ≤ 2 ^ E := by
    apply pow_le_pow_right₀ (by norm_num)
    dsimp [E]
    have : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have hs' : (2 : ℝ) ^ (2 * h + 2 * t + 56) ≤ 2 ^ E := by
    apply pow_le_pow_right₀ (by norm_num)
    dsimp [E]
    have hh : 2 * h + 2 * t + 57 ≤ 2048 * (h + (t + 1) ^ 2) := by nlinarith
    omega
  have hh : denseProductFinishCoefficient G 1024 ((q + 2) ^ 2) ≤ 2 * (2 : ℝ) ^ E := by
    unfold denseProductFinishCoefficient
    linarith [ht.trans ht', hs.trans hs']
  apply hh.trans_eq
  rw [mul_comm, ← pow_succ]
  congr 1

/-- The actual dense full-product raw charge coefficient has the claimed
quadratic per-level/linear-horizon exponent, without a hidden cost premise. -/
theorem denseProductChargeCoefficient_dyadic (h q G D t d : ℕ)
    (hqt : q ≤ t) (hth : t ≤ h) (hD : D ≤ 16 + 2 * h)
    (hG : G ≤ 2 ^ (2 * h + 4)) (hd : d ≤ 2 * t) :
    denseProductChargeCoefficient q G D t d ((q + 2) ^ 2) ≤
      (2 : ℝ) ^ (4096 * (h + (t + 1) ^ 2)) := by
  let E := 2048 * (h + (t + 1) ^ 2)
  have hf : denseFreshProductCoefficient q G D t d ((q + 2) ^ 2) ≤ (2 : ℝ) ^ E := by
    apply (denseFreshProductCoefficient_dyadic h q G D t d hqt hth hD hG hd).trans
    apply pow_le_pow_right₀ (by norm_num)
    dsimp [E]; omega
  have hs := denseProductFinishCoefficient_dyadic h q G t hqt hG
  have hv := product_volume_factor_dyadic q t hqt
  have hb : (2 : ℝ) ^ (88 * (t + 1) ^ 2) * ((((q + 2) ^ 2 : ℕ) : ℝ) + 1) ≤ 2 ^ E := by
    apply (mul_le_mul_of_nonneg_left hv (by positivity)).trans
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    dsimp [E]; nlinarith
  have hh : denseProductChargeCoefficient q G D t d ((q + 2) ^ 2) ≤ 8 * (2 : ℝ) ^ E := by
    unfold denseProductChargeCoefficient
    change denseProductFinishCoefficient G 1024 ((q + 2) ^ 2) ≤ (2 : ℝ) ^ E at hs
    have hp : 0 ≤ (2 : ℝ) ^ E := by positivity
    linarith
  apply hh.trans
  calc
    8 * (2 : ℝ) ^ E = 2 ^ (E + 3) := by rw [pow_add]; norm_num; ring
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      dsimp [E]; nlinarith

end MonoidProduct.FixedHeight
