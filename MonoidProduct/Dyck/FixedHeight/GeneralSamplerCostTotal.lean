import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostEarlyStage
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostLate

set_option linter.style.header false
set_option maxRecDepth 2000

/-! # Count-sensitive cost of the actual complete first-NO estimator -/
namespace MonoidProduct.FixedHeight
open scoped BigOperators

/-- At positive event levels the count exponent never exceeds thinning decay. -/
theorem samplerNu_le_alpha {t : ℕ} (ht : 1 ≤ t) : samplerNu t ≤ samplerAlpha t := by
  by_cases h : t = 1
  · subst t; rw [sampler_first_exponents.1, sampler_first_exponents.2]
  · have := samplerNu_le_half_alpha (show 2 ≤ t by omega)
    have := samplerAlpha_pos t
    linarith

/-- The exceptional first-level number of early scales and all later
geometric sums share one count-log bound with explicit coefficient. -/
theorem sampler_early_sum_count_log {t : ℕ} (ht : 1 ≤ t) (J : ℕ) {s : ℝ}
    (hJ : ((2 ^ J : ℕ) : ℝ) ≤ s) :
    (∑ i ∈ Finset.range J, ((2 : ℝ) ^ (samplerNu t - samplerAlpha t)) ^ i) ≤
      (2 + 8 / samplerAlpha t) * (1 + Real.log s) := by
  have hpow : (1 : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow J 2 (by decide)
  have hs : 1 ≤ s := hpow.trans hJ
  have hl := Real.log_nonneg hs
  have ha := samplerAlpha_pos t
  by_cases he : t = 1
  · subst t
    rw [sampler_first_early_scale_sum]
    have hj := useful_density_log_index J hJ
    have hm := mul_nonneg (show 0 ≤ 8 / samplerAlpha 1 by positivity)
      (show 0 ≤ 1 + Real.log s by linarith)
    nlinarith
  · have hh := sampler_early_scale_sum_le (show 2 ≤ t by omega) J
    have hm := mul_nonneg (show 0 ≤ 8 / samplerAlpha t by positivity) hl
    nlinarith

/-- Explicit cost multiplier after early and late public-scale summation. -/
noncomputable def samplerScaleSumCoefficient (t d : ℕ) : ℝ :=
  32 + 128 / samplerAlpha t + 2 * ((d.factorial : ℝ) * (4 / samplerAlpha t) ^ (d + 1))

namespace GeneralSamplerStage
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
variable {q G D : ℕ}

/-- A complete actual first-NO estimator, split at a dyadic scale in `[s/2,s]`,
has count-log degree `d+2` and count decay `ν_t`. The cost includes every bad
mask, false detector outcome, and exhausted history. Only exact-dual load
bounds are premises; no per-stage or sampler cost bound is assumed. -/
theorem scalePreparation_cost_count_split (F : DetectorFamily q (4 * G) (D + 2))
    {n : ℕ} (p : Parameters G D n) (L t d J M : ℕ) (ht : 1 ≤ t)
    (hcap : ∀ i < J + M, 2 ^ i ≤ L * p.k) (H : ℝ) (hH : 0 ≤ H)
    (ha : 0 < p.a) (hδ : F.exponent = heightDelta t)
    (hneg : ∀ i < J + M, F.negative (p.atScale i).scale ≤
      H * (1 + Real.log ((p.atScale i).scale : ℝ)) ^ d *
        ((p.atScale i).scale : ℝ) ^ heightTheta t)
    (hpos : ∀ i < J + M, F.positive (p.atScale i).scale ≤
      H * (1 + Real.log ((p.atScale i).scale : ℝ)) ^ d)
    (x : M2Word n)
    (hJ : (2 ^ J : ℕ) ≤ liftCount q p.J p.S x)
    (hsJ : liftCount q p.J p.S x ≤ 2 * 2 ^ J) :
    (scalePreparation F p (J + M)).cost x ≤
      stageCostCoefficient p.C L p.e p.a F.exponent H *
        samplerPhysicalScale (heightTheta t) p.b p.k p.W *
        (1 + Real.log (p.b : ℝ)) ^ d *
        (1 + Real.log (liftCount q p.J p.S x : ℝ)) ^ (d + 2) *
        (liftCount q p.J p.S x : ℝ) ^ (-samplerNu t) * samplerScaleSumCoefficient t d := by
  let s : ℝ := liftCount q p.J p.S x
  let A := stageCostCoefficient p.C L p.e p.a F.exponent H *
    samplerPhysicalScale (heightTheta t) p.b p.k p.W
  let Z := A * (1 + Real.log (p.b : ℝ)) ^ d *
    (1 + Real.log s) ^ (d + 2) * s ^ (-samplerNu t)
  let Q := (d.factorial : ℝ) * (4 / samplerAlpha t) ^ (d + 1)
  let cost := fun i => (preparation F (p.atScale i)).cost x
  have hA : 0 ≤ A := mul_nonneg (stageCostCoefficient_nonneg _ _ _ _ _ _ hH)
    (samplerPhysicalScale_nonneg _ _ _ _)
  have hb : (1 : ℝ) ≤ p.b := by exact_mod_cast p.density.scale_pos
  have hBJ : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
  have hJs : (2 : ℝ) ^ J ≤ s := by dsimp [s]; exact_mod_cast hJ
  have hsJ' : s ≤ 2 * (2 : ℝ) ^ J := by dsimp [s]; exact_mod_cast hsJ
  have hs : 1 ≤ s := hBJ.trans hJs
  have hls := Real.log_nonneg hs
  have hlb := Real.log_nonneg hb
  have hQ : 0 ≤ Q := by dsimp [Q]; have := samplerAlpha_pos t; positivity
  have hearly : (∑ i ∈ Finset.range J, cost i) ≤ Z * (32 + 128 / samplerAlpha t) := by
    let E := A * 16 * (1 + Real.log (p.b : ℝ)) ^ d *
      (1 + Real.log s) ^ (d + 1) * s ^ (-samplerNu t)
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hterms : ∀ i < J, cost i ≤ E *
        ((2 : ℝ) ^ (samplerNu t - samplerAlpha t)) ^ i := by
      intro i hi
      have hiN : i < J + M := by omega
      have htwo : 2 * 2 ^ i ≤ liftCount q p.J p.S x := by
        have hh : 2 ^ (i + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by decide) (by omega)
        simpa only [pow_succ, Nat.mul_comm] using hh.trans hJ
      have hμ : 2 ≤ (liftCount q p.J p.S x : ℝ) / (2 ^ i : ℕ) := by
        apply (le_div_iff₀ (by positivity)).2
        exact_mod_cast htwo
      have hh := preparation_cost_early_normalized F (p.atScale i) L t d (hcap i hiN)
        H hH ha hδ (hneg i hiN) (hpos i hiN) x hμ
      have hp : (((2 ^ i : ℕ) : ℝ)) ^ (samplerNu t - samplerAlpha t) =
          ((2 : ℝ) ^ (samplerNu t - samplerAlpha t)) ^ i := by
        push_cast
        rw [Real.rpow_pow_comm (by norm_num)]
      change cost i ≤ E * (((2 ^ i : ℕ) : ℝ)) ^ (samplerNu t - samplerAlpha t) at hh
      rwa [hp] at hh
    calc
      _ ≤ ∑ i ∈ Finset.range J, E *
          ((2 : ℝ) ^ (samplerNu t - samplerAlpha t)) ^ i :=
        Finset.sum_le_sum (fun i hi => hterms i (Finset.mem_range.mp hi))
      _ = E * ∑ i ∈ Finset.range J,
          ((2 : ℝ) ^ (samplerNu t - samplerAlpha t)) ^ i := by rw [Finset.mul_sum]
      _ ≤ E * ((2 + 8 / samplerAlpha t) * (1 + Real.log s)) :=
        mul_le_mul_of_nonneg_left (sampler_early_sum_count_log ht J (by dsimp [s]; exact_mod_cast hJ)) hE
      _ = _ := by dsimp [E, Z]; rw [show d + 2 = (d + 1) + 1 by omega, pow_succ]; ring
  have hlate : (∑ j ∈ Finset.range M, cost (J + j)) ≤ Z * (2 * Q) := by
    have hterms : (∑ j ∈ Finset.range M, cost (J + j)) ≤
        A * ((2 : ℝ) ^ (-samplerAlpha t)) ^ J *
          (1 + Real.log ((p.b : ℝ) * (2 : ℝ) ^ J)) ^ d * Q := by
      apply le_trans _ (sampler_late_shifted_log_sum_le hA hb t d J M)
      apply Finset.sum_le_sum
      intro j hj
      have hi : J + j < J + M := by simpa using Finset.mem_range.mp hj
      have hh := (preparation_cost_cap F (p.atScale (J + j)) x).trans
        (capBound_atScale_scheduled F p L t d (J + j) (hcap _ hi) H hH (hneg _ hi) (hpos _ hi))
      exact hh
    have hfactor := late_scale_count_factor_le hb hBJ hJs hsJ'
      (samplerAlpha_pos t).le (samplerAlpha_le_one t) (samplerNu_le_alpha ht) d
    have hp : ((2 : ℝ) ^ (-samplerAlpha t)) ^ J = ((2 : ℝ) ^ J) ^ (-samplerAlpha t) := by
      rw [Real.rpow_pow_comm (by norm_num)]
    rw [hp] at hterms
    have hpow : (1 + Real.log s) ^ d ≤ (1 + Real.log s) ^ (d + 2) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfactor hA) hQ
    have hm2 := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ A * 2 * (1 + Real.log (p.b : ℝ)) ^ d * s ^ (-samplerNu t) * Q by positivity)
    calc
      _ ≤ _ := hterms
      _ ≤ A * (2 * (1 + Real.log (p.b : ℝ)) ^ d *
          (1 + Real.log s) ^ d * s ^ (-samplerNu t)) * Q := by convert hm using 1 <;> ring
      _ ≤ Z * (2 * Q) := by dsimp [Z]; convert hm2 using 1 <;> ring
  have htotal : (scalePreparation F p (J + M)).cost x ≤
      ∑ i ∈ Finset.range (J + M), cost i := by
    have hh := firstNoPreparation_cost_le (J + M)
      (fun i => preparation F (p.atScale i.val)) x
    change (scalePreparation F p (J + M)).cost x ≤ ∑ i : Fin (J + M), cost i.val at hh
    rw [Fin.sum_univ_eq_sum_range cost] at hh
    exact hh
  rw [Finset.sum_range_add] at htotal
  have hh := htotal.trans (add_le_add hearly hlate)
  convert hh using 1 <;> dsimp [Z, A, s, Q, samplerScaleSumCoefficient] <;> ring

end GeneralSamplerStage
end MonoidProduct.FixedHeight
