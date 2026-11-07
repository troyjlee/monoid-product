import MonoidProduct.Dyck.FixedHeight.GeneralFinderPhysicalCorrect

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Public confidence rounds with no scale-dependent logarithmic overhead -/
namespace MonoidProduct.FixedHeight.GeneralFinder

/-- A public confidence depth, linear in height and the upper-spacing allowance. -/
def finderRounds (D q : ℕ) : ℕ := 8*D+2*q+25

/-- The round count has exactly its stated linear bound. -/
theorem finderRounds_eq (D q : ℕ) : finderRounds D q = 8*D+2*q+25 := rfl

/-- The explicit confidence depth makes the canonical finder error absolute,
independent of height, physical scale, carrier count, and input length. -/
theorem finderRounds_error (D q : ℕ) :
    errorCoefficient D q*(1/4:ℝ)^(finderRounds D q) ≤ (1/4:ℝ)^20 := by
  let a := 8*D+5
  have hnat (m : ℕ) : (m:ℝ) ≤ (4:ℝ)^m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ]
      push_cast
      have hp : (1:ℝ) ≤ 4^m := one_le_pow₀ (by norm_num)
      nlinarith
  have ha : (a:ℝ) ≤ (4:ℝ)^a := hnat a
  have hq : (5:ℝ)^q ≤ (16:ℝ)^q := pow_le_pow_left₀ (by norm_num) (by norm_num) q
  have hc : errorCoefficient D q ≤ (4:ℝ)^(a+2*q) := by
    have hclosed := errorCoefficient_closed D q
    have hm := mul_le_mul ha hq (by positivity : (0:ℝ) ≤ 5^q) (by positivity)
    have he : (4:ℝ)^a*16^q = (4:ℝ)^(a+2*q) := by
      rw [pow_add (4:ℝ) a (2*q), pow_mul (4:ℝ) 2 q]
      norm_num
    rw [he] at hm
    have hac : (a:ℝ) = 8*D+5 := by dsimp [a]; push_cast; ring
    rw [hac] at hm
    linarith
  have ht : finderRounds D q = a+2*q+20 := by dsimp [finderRounds, a]; omega
  rw [ht]
  calc
    _ ≤ (4:ℝ)^(a+2*q)*(1/4:ℝ)^(a+2*q+20) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (1/4:ℝ)^20 := by
      rw [pow_add (1/4:ℝ) (a+2*q) 20, ← mul_assoc, ← mul_pow]
      norm_num

end MonoidProduct.FixedHeight.GeneralFinder
