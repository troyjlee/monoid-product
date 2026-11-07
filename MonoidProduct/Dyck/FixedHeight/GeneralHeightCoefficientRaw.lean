import MonoidProduct.Dyck.FixedHeight.GeneralHeightCoefficientStep
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerAugmentedRaw

set_option linter.style.header false
set_option maxRecDepth 20000

/-! # Explicit bound for actual volume-mixture raw funding -/
namespace MonoidProduct.FixedHeight
open GeneralSamplerStage GeneralAugmented

/-- The fixed fourth-root mixture ratio leaves an absolute numerical gap. -/
theorem mixture_ratio_gap : (1 : ℝ)/16 ≤ 1-GeneralMixture.ratio := by
  have hr := GeneralMixture.ratio_mem
  have he := GeneralMixture.ratio_pow_fourth 1
  simp only [pow_one] at he
  by_contra hn
  have hh : (15/16:ℝ) ≤ GeneralMixture.ratio := by linarith
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 15/16) hh 4
  norm_num at hp
  linarith

/-- The exact useful-mass normalization costs at most an absolute 30-bit factor. -/
theorem rawFundingCoefficient_le (C : ℝ) (hC : 0 ≤ C) :
    rawFundingCoefficient C ≤ (2:ℝ)^30*C := by
  unfold rawFundingCoefficient
  apply max_le
  · apply (div_le_iff₀ (by linarith [mixture_ratio_gap] : (0:ℝ)<(1-GeneralMixture.ratio)/40000000)).mpr
    have hg := mul_le_mul_of_nonneg_left mixture_ratio_gap hC
    norm_num
    nlinarith
  · norm_num; nlinarith

/-- The explicit volume multiplier is polynomial in the event level. -/
theorem mixture_volume_factor_le (q : ℕ) : GeneralMixture.volumeFactor q ≤ (q+2)^2 := by
  rw [GeneralMixture.volumeFactor_closed]
  have hh := Nat.div_mul_le_self ((q+1)*(q+4)) 2
  nlinarith

/-- The physical mixture's work coefficient has a linear-horizon and quadratic
level exponent; its inherited query coefficient remains external and linear. -/
theorem rawWorkCoefficient_dyadic (h t G D : ℕ) (ht : t ≤ h)
    (hG : G ≤ 2^(2*h+4)) (hD : D ≤ 16+2*h) :
    rawWorkCoefficient t G D ≤ (2:ℝ)^(1024*(h+(t+1)^2)) := by
  let B := h+(t+1)^2
  have hB : t+1 ≤ B := by dsimp [B]; nlinarith
  have hf := samplerChargeCoefficient_dyadic h t G D t (heightLogDegree t)
    le_rfl ht hD hG (show heightLogDegree t ≤ 2*t by unfold heightLogDegree; omega)
  have hv : (GeneralMixture.volumeFactor t:ℝ)+1 ≤ 2^(2*t+5) := by
    have hh := product_volume_factor_dyadic t t le_rfl
    have hm := mixture_volume_factor_le t
    have hc : (GeneralMixture.volumeFactor t:ℝ) ≤ (((t+2)^2:ℕ):ℝ) := by exact_mod_cast hm
    linarith
  have hg : (G:ℝ) ≤ 2^(2*h+4) := by exact_mod_cast hG
  have hvG : (GeneralMixture.volumeFactor t*G:ℕ) ≤ (2:ℝ)^(2*t+2*h+9) := by
    have hh := mul_le_mul (show (GeneralMixture.volumeFactor t:ℝ) ≤ 2^(2*t+5) by linarith) hg (by positivity) (by positivity)
    push_cast
    apply hh.trans_eq
    rw [← pow_add]; congr 1 <;> omega
  have hl : ((Nat.log 2 (GeneralMixture.volumeFactor t*G)+3:ℕ):ℝ) ≤
      (2:ℝ)^(2*t+2*h+11) := by
    have hh : (Nat.log 2 (GeneralMixture.volumeFactor t*G):ℝ) ≤
        (GeneralMixture.volumeFactor t*G:ℕ) := by exact_mod_cast Nat.log_le_self 2 (GeneralMixture.volumeFactor t*G)
    have hu : (1:ℝ) ≤ 2^(2*t+2*h+9) := one_le_pow₀ (by norm_num)
    have he : (2:ℝ)^(2*t+2*h+11) = 4*2^(2*t+2*h+9) := by
      rw [show 2*t+2*h+11=(2*t+2*h+9)+2 by omega, pow_add]; norm_num; ring
    rw [he]; push_cast; linarith
  have hs : Real.sqrt G ≤ (2:ℝ)^(2*h+5) := by
    have hsq := Real.sq_sqrt (show (0:ℝ) ≤ G by positivity)
    have hn := Real.sqrt_nonneg (G:ℝ)
    have hu : (1:ℝ) ≤ 2^(2*h+4) := one_le_pow₀ (by norm_num)
    have he : (2:ℝ)^(2*h+5) = 2*2^(2*h+4) := by rw [pow_succ]; ring
    rw [he]; nlinarith [sq_nonneg (Real.sqrt (G:ℝ)-1)]
  have hp : 40*((Nat.log 2 (GeneralMixture.volumeFactor t*G)+3:ℕ):ℝ)+
      ((GeneralMixture.volumeFactor t+1:ℕ):ℝ)*Real.sqrt G ≤ (2:ℝ)^(2*t+2*h+18) := by
    have ha := mul_le_mul_of_nonneg_left hl (show (0:ℝ)≤40 by norm_num)
    have hb := mul_le_mul hv hs (by positivity) (by positivity)
    have he : (2:ℝ)^(2*t+5)*2^(2*h+5) ≤ 2^(2*t+2*h+11) := by
      rw [← pow_add]; apply pow_le_pow_right₀ (by norm_num); omega
    have hc : (2:ℝ)^(2*t+2*h+18)=128*2^(2*t+2*h+11) := by
      rw [show 2*t+2*h+18=(2*t+2*h+11)+7 by omega, pow_add]; norm_num; ring
    rw [hc]; push_cast at *; linarith [hb.trans he]
  unfold rawWorkCoefficient
  calc
    _ ≤ (2:ℝ)^(2*t+2*h+18)*2^(512*B) :=
      mul_le_mul hp hf (GeneralAugmented.samplerChargeCoefficient_nonneg t G D) (by positivity)
    _ = 2^(2*t+2*h+18+512*B) := (pow_add _ _ _).symm
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      change 2*t+2*h+18+512*B ≤ 1024*B
      have : h ≤ B := by dsimp [B]; omega
      omega

/-- Actual raw funding has an absolute explicit per-level exponent. -/
theorem rawCoefficient_dyadic (h t G D : ℕ) (ht : t ≤ h)
    (hG : G ≤ 2^(2*h+4)) (hD : D ≤ 16+2*h) :
    rawCoefficient t G D ≤ (2:ℝ)^(2048*(h+(t+1)^2)) := by
  let B := h+(t+1)^2
  have hB : 1 ≤ B := by dsimp [B]; nlinarith
  have hw := rawWorkCoefficient_dyadic h t G D ht hG hD
  have hn := rawWorkCoefficient_nonneg t G D
  have hf := rawFundingCoefficient_le (rawWorkCoefficient t G D+8) (by linarith)
  have hu : (1:ℝ) ≤ 2^(1024*B) := one_le_pow₀ (by norm_num)
  unfold rawCoefficient
  calc
    _ ≤ (2:ℝ)^34*2^(1024*B) := by nlinarith
    _ = 2^(34+1024*B) := (pow_add _ _ _).symm
    _ ≤ _ := by apply pow_le_pow_right₀ (by norm_num); change 34+1024*B ≤ 2048*B; omega
end MonoidProduct.FixedHeight
