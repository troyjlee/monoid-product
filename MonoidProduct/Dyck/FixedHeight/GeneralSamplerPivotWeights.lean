import MonoidProduct.Dyck.FixedHeight.GeneralSamplerPivotCost

set_option linter.style.header false
namespace MonoidProduct.FixedHeight

/-- An actual first-NO weight gains any fractional count exponent at most one.
The shifted count makes this valid even when there are no sources. -/
theorem stopping_fractional_weight (s B : ℕ) (hB : 0 < B) (w ν : ℝ)
    (hw : w ≤ 1) (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hstop : 0 < (s:ℝ)/B → w ≤ 8 / ((s:ℝ)/B)) :
    w ≤ 16 * ((s:ℝ)+1)^(-ν) * (B:ℝ)^ν := by
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have hs : (0:ℝ) < (s:ℝ)+1 := by positivity
  let z : ℝ := (B:ℝ)/((s:ℝ)+1)
  have hz : 0 < z := by dsimp [z]; positivity
  have heq : 16*z^ν = 16*((s:ℝ)+1)^(-ν)*(B:ℝ)^ν := by
    dsimp [z]
    rw [Real.div_rpow hb.le hs.le,Real.rpow_neg hs.le]
    ring
  rw [← heq]
  by_cases hz1 : 1 ≤ z
  · have hp : 1 ≤ z^ν := Real.one_le_rpow hz1 hν
    linarith
  · have hzle : z ≤ 1 := le_of_not_ge hz1
    have hp : z ≤ z^ν := by
      calc
        z = z^(1:ℝ) := (Real.rpow_one z).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hz hzle hν1
    have sw : w ≤ 16*z := by
      by_cases hsz : s = 0
      · subst s
        have hbb : (1:ℝ) ≤ B := by exact_mod_cast hB
        dsimp [z] at hz1
        simp only [Nat.cast_zero,zero_add,div_one] at hz1
        exact (hz1 hbb).elim
      · have hsn : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hsz
        have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hsn
        have hh := hstop (div_pos (by linarith) hb)
        have hc : 8/((s:ℝ)/B) ≤ 16*z := by
          dsimp [z]
          field_simp
          nlinarith
        exact hh.trans hc
    linarith

namespace GeneralIsolation
open MonoidProduct.M2 CarrierBase GeneralSamplerStage
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
variable {q G Δ n : ℕ}

/-- The true finite stopping law satisfies the fractional bound on all inputs. -/
theorem scale_stop_fractional (A : DetectorFamily q (4*G) (Δ+2))
    (p : Parameters G Δ n) (ha : 0 < p.a) (N : ℕ) (x : Word n)
    (i : Fin N) (ν : ℝ) (hν : 0 ≤ ν) (hν1 : ν ≤ 1) :
    (scalePreparation A p N).prob x i.castSucc ≤
      16*((liftCount q p.J p.S x:ℝ)+1)^(-ν)*((2^i.val:ℕ):ℝ)^ν := by
  apply stopping_fractional_weight _ _ (Nat.two_pow_pos _) _ ν
    (Preparation.prob_le_one _ _ _) hν hν1
  intro hμ
  by_cases hh : 2 ≤ (liftCount q p.J p.S x:ℝ)/((2^i.val:ℕ):ℝ)
  · exact scalePreparation_stop_le A p N x ha i hh
  · apply (Preparation.prob_le_one _ _ _).trans
    apply (le_div_iff₀ hμ).mpr
    linarith
/-- Full fresh-cost summation under the explicit physical profile. Any residual
count exponent below half the thinning decay is retained without count logs. -/
theorem scale_weighted_profile_sum (A : DetectorFamily q (4*G) (Δ+2))
    (p : Parameters G Δ n) (ha : 0 < p.a) (N t d : ℕ) (x : Word n)
    (C z ε : ℝ) (hC : 0 ≤ C) (hz : 1 ≤ z) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hgap : ε ≤ samplerAlpha t / 2) (f : Fin N → ℝ) (hf0 : ∀ i, 0 ≤ f i)
    (hf : ∀ i, f i ≤ C*(1+Real.log (z*(2:ℝ)^i.val))^d *
      ((2:ℝ)^(-samplerAlpha t))^i.val) :
    (∑ i : Fin N, (scalePreparation A p N).prob x i.castSucc * f i) ≤
      16*C*((liftCount q p.J p.S x:ℝ)+1)^(-ε) * (1+Real.log z)^d *
      ((d.factorial:ℝ)*(4/samplerAlpha (t+1))^(d+1)) := by
  have ht : samplerAlpha (t+1) = samplerAlpha t / 2 := by
    unfold samplerAlpha
    rw [show t+1+1=(t+1)+1 by omega,pow_succ]
    ring
  have hpoint (i : Fin N) :
      (scalePreparation A p N).prob x i.castSucc * f i ≤
      (16*C*((liftCount q p.J p.S x:ℝ)+1)^(-ε)) *
        (1+Real.log (z*(2:ℝ)^i.val))^d * ((2:ℝ)^(-samplerAlpha (t+1)))^i.val := by
    have hp := scale_stop_fractional A p ha N x i ε hε hε1
    have hlog : 0 ≤ 1+Real.log (z*(2:ℝ)^i.val) := by
      have hh : 1 ≤ z*(2:ℝ)^i.val := one_le_mul_of_one_le_of_one_le hz
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
      have := Real.log_nonneg hh
      linarith
    have hm := mul_le_mul hp (hf i) (hf0 i)
      (by positivity : 0 ≤ 16*((liftCount q p.J p.S x:ℝ)+1)^(-ε)*((2^i.val:ℕ):ℝ)^ε)
    have hpw : ((2^i.val:ℕ):ℝ)^ε * ((2:ℝ)^(-samplerAlpha t))^i.val ≤
        ((2:ℝ)^(-samplerAlpha (t+1)))^i.val := by
      push_cast
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
      rw [mul_comm (i.val:ℝ) ε,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      rw [Real.rpow_natCast,← mul_pow,← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      apply pow_le_pow_left₀ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [ht]
      linarith
    apply hm.trans
    have hh := mul_le_mul_of_nonneg_left hpw
      (by positivity : 0 ≤ 16*C*((liftCount q p.J p.S x:ℝ)+1)^(-ε) *
        (1+Real.log (z*(2:ℝ)^i.val))^d)
    convert hh using 1 <;> ring
  apply (Finset.sum_le_sum (fun i _ => hpoint i)).trans
  simpa only [← Fin.sum_univ_eq_sum_range] using
    sampler_late_log_cost_factorial_sum_le
      (show 0 ≤ 16*C*((liftCount q p.J p.S x:ℝ)+1)^(-ε) by positivity) hz (t+1) d N

end GeneralIsolation
end MonoidProduct.FixedHeight
