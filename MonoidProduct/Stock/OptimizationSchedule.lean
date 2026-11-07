import MonoidProduct.Stock.OptimizationPrimitives

/-! # Explicit native amplification and cap schedules for the stock recursion -/

namespace MonoidProduct.Stock.Optimization
open QuantumQueryComplexity
set_option linter.unusedSectionVars false

/-- Native plurality repetitions grow linearly with absolute recursion depth. -/
def amplificationDepth (h : ℕ) : ℕ := 2*h+5

/-- Ideal-visit first-error allowance of one local stock call. -/
noncomputable def callError (h : ℕ) : ℝ := (1/8)^(2*h+6)

/-- Later-depth calls have no larger individual error. -/
theorem callError_succ_le (h : ℕ) : callError (h+1) ≤ callError h := by
  unfold callError
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  omega

/-- The crossover and all 256 threshold calls fit the ideal first-error schedule.
This gives at most `1/12` total ideal error after strict-record charging. -/
theorem local_error_schedule (h : ℕ) : callError h + 256*callError h ≤
    1/(24*(14:ℝ)^h) := by
  have hp : (14:ℝ)^h ≤ 64^h := pow_le_pow_left₀ (by norm_num) (by norm_num) h
  have hp0 : (0:ℝ) < 64^h := by positivity
  have he : (8:ℝ)^(2*h+6) = 262144*64^h := by
    rw [show 2*h+6=6+2*h by omega,pow_add,pow_mul]
    norm_num
  unfold callError
  rw [one_div_pow,he]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<24*14^h)).mpr
  have hd : (0:ℝ) < 262144*64^h := by positivity
  rw [show (1:ℝ)/(262144*64^h)+256*(1/(262144*64^h)) = 257/(262144*64^h) by ring,
    div_mul_eq_mul_div]
  apply (div_le_one hd).mpr
  nlinarith

/-- Square roots of complete 256-ary lengths are exact powers of 16. -/
theorem sqrt_stockLength (d : ℕ) : Real.sqrt (256^d : ℕ) = (16:ℝ)^d := by
  have he : ((256^d : ℕ) : ℝ) = ((16:ℝ)^d)^2 := by
    push_cast
    rw [←pow_mul, Nat.mul_comm d 2, pow_mul]
    norm_num
  rw [he, Real.sqrt_sq (by positivity)]

/-- The virtual threshold length costs at most twice the block square root. -/
theorem sqrt_twice_stockLength (d : ℕ) : Real.sqrt (2*(256^d : ℕ)) ≤ 2*(16:ℝ)^d := by
  rw [Real.sqrt_mul (by norm_num),sqrt_stockLength]
  have hs : Real.sqrt 2 ≤ (2:ℝ) := by apply (Real.sqrt_le_left (by norm_num)).2; norm_num
  exact mul_le_mul_of_nonneg_right hs (by positivity)

/-- Fixed numerical crossover constant for 256 child blocks. -/
noncomputable def crossoverConstant : ℝ :=
  192*(24*Real.sqrt (Fintype.card (Option (Trade 256))))

/-- Explicit coefficient for amplified concrete crossover query caps. -/
noncomputable def crossoverCapCoefficient : ℝ :=
  48*uniformExtractionConstant*(1+crossoverConstant)

/-- Explicit coefficient for amplified concrete threshold query caps. -/
noncomputable def thresholdCapCoefficient (C : ℝ) : ℝ :=
  64*uniformExtractionConstant*(1+8*C)

/-- Combined local coefficient, uniform in the alphabet and all price precision. -/
noncomputable def optimizerCapCoefficient (C : ℝ) : ℝ :=
  crossoverCapCoefficient + 256*thresholdCapCoefficient C

/-- The crossover coefficient is nonnegative. -/
theorem crossoverCapCoefficient_nonneg : 0 ≤ crossoverCapCoefficient := by
  unfold crossoverCapCoefficient crossoverConstant uniformExtractionConstant
  positivity

/-- The threshold coefficient is nonnegative for a nonnegative CIP constant. -/
theorem thresholdCapCoefficient_nonneg {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ thresholdCapCoefficient C := by
  unfold thresholdCapCoefficient uniformExtractionConstant
  positivity

/-- The total optimizer cap coefficient is nonnegative. -/
theorem optimizerCapCoefficient_nonneg {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ optimizerCapCoefficient C :=
  add_nonneg crossoverCapCoefficient_nonneg (mul_nonneg (by norm_num)
    (thresholdCapCoefficient_nonneg hC))

/-- Native crossover caps simplify to a linear-depth times square-root schedule. -/
theorem crossover_cap_schedule (d h : ℕ) :
    (8*(amplificationDepth h+1) : ℕ)*uniformExtractionConstant*
      (1+(192*Real.sqrt (256^d : ℕ))*(24*Real.sqrt (Fintype.card (Option (Trade 256))))) ≤
        crossoverCapCoefficient*((h:ℝ)+1)*(16:ℝ)^d := by
  rw [sqrt_stockLength]
  have hs : (1:ℝ) ≤ 16^d := one_le_pow₀ (by norm_num)
  have hc : 0 ≤ crossoverConstant := by unfold crossoverConstant; positivity
  have hu : 0 ≤ uniformExtractionConstant := by unfold uniformExtractionConstant; positivity
  have hh : (0:ℝ) ≤ h := Nat.cast_nonneg h
  unfold amplificationDepth crossoverCapCoefficient
  push_cast
  change (8*(2*(h:ℝ)+5+1))*uniformExtractionConstant*
    (1+(192*(16:ℝ)^d)*(24*Real.sqrt (Fintype.card (Option (Trade 256))))) ≤ _
  have he : (192*(16:ℝ)^d)*(24*Real.sqrt (Fintype.card (Option (Trade 256)))) =
      crossoverConstant*(16:ℝ)^d := by unfold crossoverConstant; ring
  rw [he]
  have ha : 8*(2*(h:ℝ)+5+1) ≤ 48*((h:ℝ)+1) := by linarith
  have hb : 1+crossoverConstant*(16:ℝ)^d ≤ (1+crossoverConstant)*(16:ℝ)^d := by nlinarith
  calc
    _ ≤ (48*((h:ℝ)+1))*uniformExtractionConstant*((1+crossoverConstant)*(16:ℝ)^d) :=
      mul_le_mul (mul_le_mul_of_nonneg_right ha hu) hb (by positivity) (by positivity)
    _ = _ := by ring

/-- Threshold calls at depth `h+1` obey the explicit local cap allowance. -/
theorem threshold_cap_schedule {C : ℝ} (hC : 0 ≤ C) (d h : ℕ) :
    (8*(amplificationDepth (h+1)+1) : ℕ)*uniformExtractionConstant*
      (1+4*(C*Real.sqrt (2*(256^d : ℕ)))) ≤
        thresholdCapCoefficient C*((h:ℝ)+1)*(16:ℝ)^d := by
  have hs := sqrt_twice_stockLength d
  have hs1 : (1:ℝ) ≤ 16^d := one_le_pow₀ (by norm_num)
  have hh : (0:ℝ) ≤ h := Nat.cast_nonneg h
  have hu : 0 ≤ uniformExtractionConstant := by unfold uniformExtractionConstant; positivity
  unfold amplificationDepth thresholdCapCoefficient
  push_cast
  have hm : 4*(C*Real.sqrt (2*(256^d : ℕ))) ≤ 8*C*(16:ℝ)^d := by nlinarith
  push_cast at hm
  have ha : 8*(2*((h:ℝ)+1)+5+1) ≤ 64*((h:ℝ)+1) := by linarith
  have hb : 1+4*(C*Real.sqrt (2*256^d)) ≤ (1+8*C)*(16:ℝ)^d := by nlinarith
  calc
    _ ≤ (64*((h:ℝ)+1))*uniformExtractionConstant*((1+8*C)*(16:ℝ)^d) :=
      mul_le_mul (mul_le_mul_of_nonneg_right ha hu) hb (by positivity) (by positivity)
    _ = _ := by ring

end MonoidProduct.Stock.Optimization
