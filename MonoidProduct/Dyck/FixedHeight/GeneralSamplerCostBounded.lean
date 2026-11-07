import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostTotal

set_option linter.style.header false
set_option maxRecDepth 2000

/-! # Uniform count-sensitive cost of the actual bounded scale estimator -/
namespace MonoidProduct.FixedHeight

/-- The complete scale-summation multiplier is nonnegative. -/
theorem samplerScaleSumCoefficient_nonneg (t d : ℕ) : 0 ≤ samplerScaleSumCoefficient t d := by
  unfold samplerScaleSumCoefficient
  have := samplerAlpha_pos t
  positivity

/-- The factorial all-input cap is covered by the full summation coefficient. -/
theorem sampler_factorial_le_sum_coefficient (t d : ℕ) :
    (d.factorial : ℝ) * (4 / samplerAlpha t) ^ (d + 1) ≤
      2 * samplerScaleSumCoefficient t d := by
  have ha := samplerAlpha_pos t
  have hq : 0 ≤ (d.factorial : ℝ) * (4 / samplerAlpha t) ^ (d + 1) := by positivity
  have hi : 0 ≤ 128 / samplerAlpha t := by positivity
  unfold samplerScaleSumCoefficient
  nlinarith

/-- Shifting a positive count by one changes its logarithmic reciprocal-power
profile by at most two for exponents between zero and one. -/
theorem count_log_shift_le {s ν : ℝ} (hs : 1 ≤ s) (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (d : ℕ) :
    (1 + Real.log s) ^ d * s ^ (-ν) ≤
      2 * (1 + Real.log (s + 1)) ^ d * (s + 1) ^ (-ν) := by
  have hp := late_scale_count_factor_le (b := 1) (s := s + 1) (B := s)
    (α := ν) (ν := ν) (by norm_num) hs (by linarith) (by linarith)
    hν hν1 le_rfl 0
  simp only [pow_zero, one_mul, mul_one] at hp
  have hlog := Real.log_le_log (by linarith : 0 < s) (show s ≤ s + 1 by linarith)
  have hpow := pow_le_pow_left₀ (by linarith [Real.log_nonneg hs])
    (show 1 + Real.log s ≤ 1 + Real.log (s + 1) by linarith) d
  have hm := mul_le_mul hpow hp (by positivity)
    (show 0 ≤ (1 + Real.log (s + 1)) ^ d by
      have := Real.log_nonneg (show 1 ≤ s + 1 by linarith)
      positivity)
  convert hm using 1 <;> ring

namespace GeneralSamplerStage
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
variable {q G D : ℕ}

/-- Every scale in the actual bounded schedule respects the original-carrier
cap with explicit overshoot factor two. -/
theorem Parameters.scale_factor_le {n : ℕ} (p : Parameters G D n) (L : ℕ)
    (hL : 0 < L) (hk : 0 < p.k) {i : ℕ} (hi : i < p.scaleDepth L) :
    2 ^ i ≤ (2 * L) * p.k := by
  have hh : 2 ^ i ≤ 2 ^ (p.scaleDepth L - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hl := p.lastScale_le L hL hk
  nlinarith

/-- The actual complete bounded first-NO estimator has a uniform shifted
count-log profile, including zero-event inputs. It is linear in the old
exact-dual coefficient and has explicit factorial/exponent losses. The public
cutoff is fixed before seeing the input; the proof alone chooses its split. -/
theorem boundedScalePreparation_cost_count (F : DetectorFamily q (4 * G) (D + 2))
    {n : ℕ} (p : Parameters G D n) (L t d : ℕ) (hL : 0 < L) (hk : 0 < p.k)
    (ht : 1 ≤ t) (H : ℝ) (hH : 0 ≤ H) (ha : 0 < p.a)
    (hδ : F.exponent = heightDelta t)
    (hneg : ∀ i < p.scaleDepth L, F.negative (p.atScale i).scale ≤
      H * (1 + Real.log ((p.atScale i).scale : ℝ)) ^ d *
        ((p.atScale i).scale : ℝ) ^ heightTheta t)
    (hpos : ∀ i < p.scaleDepth L, F.positive (p.atScale i).scale ≤
      H * (1 + Real.log ((p.atScale i).scale : ℝ)) ^ d) (x : M2Word n) :
    (boundedScalePreparation F p L).cost x ≤
      stageCostCoefficient p.C (2 * L) p.e p.a F.exponent H *
        samplerPhysicalScale (heightTheta t) p.b p.k p.W *
        (1 + Real.log (p.b : ℝ)) ^ d *
        (1 + Real.log ((liftCount q p.J p.S x : ℝ) + 1)) ^ (d + 2) *
        ((liftCount q p.J p.S x : ℝ) + 1) ^ (-samplerNu t) *
        (2 * samplerScaleSumCoefficient t d) := by
  let s := liftCount q p.J p.S x
  let A := stageCostCoefficient p.C (2 * L) p.e p.a F.exponent H *
    samplerPhysicalScale (heightTheta t) p.b p.k p.W * (1 + Real.log (p.b : ℝ)) ^ d
  have hb : (1 : ℝ) ≤ p.b := by exact_mod_cast p.density.scale_pos
  have hA : 0 ≤ A := by
    dsimp [A]
    have := stageCostCoefficient_nonneg p.C (2 * L) p.e p.a F.exponent H hH
    have := samplerPhysicalScale_nonneg (heightTheta t) p.b p.k p.W
    have := Real.log_nonneg hb
    positivity
  have hcap : ∀ i < p.scaleDepth L, 2 ^ i ≤ (2 * L) * p.k :=
    fun _ hi => p.scale_factor_le L hL hk hi
  by_cases hs : s = 0
  · have hc := scalePreparation_cost_scheduled F p (2 * L) t d (p.scaleDepth L)
      hcap H hH hneg hpos x
    have hq := mul_le_mul_of_nonneg_left (sampler_factorial_le_sum_coefficient t d) hA
    change (boundedScalePreparation F p L).cost x ≤ A *
      (1 + Real.log ((s : ℝ) + 1)) ^ (d + 2) * ((s : ℝ) + 1) ^ (-samplerNu t) * _
    simp only [hs, Nat.cast_zero, zero_add, Real.log_one, add_zero, one_pow,
      Real.one_rpow, mul_one]
    exact hc.trans hq
  · have hspos : 0 < s := Nat.pos_of_ne_zero hs
    let J := Nat.log 2 s
    let N := p.scaleDepth L
    have hJ : 2 ^ J ≤ s := Nat.pow_log_le_self 2 hs
    have hsJ : s ≤ 2 * 2 ^ J := by
      have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
      simp only [pow_succ] at hh
      dsimp [J]
      nlinarith
    have hsk : s ≤ L * p.k := by
      have hcount : s ≤ p.k := liftCount_le_carrierSize (q := q) p.J p.S x
      nlinarith
    have hJN : J ≤ N := by
      have hh := Nat.log_mono_right (b := 2) hsk
      dsimp [J, N, Parameters.scaleDepth]
      omega
    have hsplit : J + (N - J) = N := Nat.add_sub_of_le hJN
    have hc := scalePreparation_cost_count_split F p (2 * L) t d J (N - J) ht
      (by simpa only [hsplit] using hcap) H hH ha hδ
      (by simpa only [hsplit] using hneg) (by simpa only [hsplit] using hpos) x hJ hsJ
    rw [hsplit] at hc
    have hshift := count_log_shift_le (by exact_mod_cast hspos : (1 : ℝ) ≤ s)
      (samplerNu_pos t).le ((samplerNu_le_alpha ht).trans (samplerAlpha_le_one t)) (d + 2)
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshift hA)
      (samplerScaleSumCoefficient_nonneg t d)
    apply hc.trans
    convert hm using 1 <;> dsimp [A, s] <;> ring

end GeneralSamplerStage
end MonoidProduct.FixedHeight
