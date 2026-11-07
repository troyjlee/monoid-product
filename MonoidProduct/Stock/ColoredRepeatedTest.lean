import MonoidProduct.Stock.ColoredSummary

/-!
# Adjustable one-sided incompatibility tests

Independent repetitions stop as soon as a certified incompatibility is found.
Every YES remains sound. The miss probability is at most `8⁻ʳ`, while the cap
is at most `r` times the square-root cost of one test.
-/
namespace MonoidProduct.ColoredInversion

open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {I V : Type} [Fintype I] [DecidableEq I] [LinearOrder I] [Nonempty I]
  [Fintype V] [LinearOrder V]

/-- Repeat the physical certified test, stopping at the first YES. -/
noncomputable def repeatIncompatibilityTest : ℕ → Preparation I (CRecord V) Bool
  | 0 => pure false
  | r + 1 => incompatibilityTest.bind fun b =>
      if b then pure true else repeatIncompatibilityTest r

/-- The exact probability of exhausting all repetitions without a certificate. -/
theorem repeatIncompatibilityTest_false (r : ℕ) (x : I → CRecord V) :
    (repeatIncompatibilityTest r).prob x false = (incompatibilityTest.prob x false) ^ r := by
  induction r with
  | zero => simp [repeatIncompatibilityTest, pure_prob]
  | succ r ih =>
      simp [repeatIncompatibilityTest, bind_prob, Fintype.sum_bool, pure_prob, ih, pow_succ, mul_comm]

/-- Repetition incurs at most a linear factor in the deterministic query cap. -/
theorem repeatIncompatibilityTest_cost (r : ℕ) (x : I → CRecord V) :
    (repeatIncompatibilityTest r).cost x ≤ (r : ℝ) *
      (2 * (49 * uniformExtractionConstant + 1) * Real.sqrt (Fintype.card I)) := by
  induction r with
  | zero => simp [repeatIncompatibilityTest, Preparation.pure]
  | succ r ih =>
      rw [repeatIncompatibilityTest, bind_cost]
      simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
      change incompatibilityTest.cost x +
        (incompatibilityTest.prob x true * 0 +
          incompatibilityTest.prob x false * (repeatIncompatibilityTest r).cost x) ≤ _
      have hcap := incompatibilityTest_cost x
      have hprob := incompatibilityTest.prob_le_one x false
      have hnonneg := (repeatIncompatibilityTest (I := I) (V := V) r).cost_nonneg x
      have hm := mul_le_mul_of_nonneg_right hprob hnonneg
      push_cast
      nlinarith

/-- A compatible input never produces a false positive, at any repetition count. -/
theorem repeatIncompatibilityTest_oneSided (r : ℕ) (x : I → CRecord V)
    (hx : ¬ IncompatibleRecords x) : (repeatIncompatibilityTest r).prob x true = 0 := by
  have ht := incompatibilityTest_oneSided x hx
  have hs := incompatibilityTest.sum_prob x
  simp only [Fintype.sum_bool, ht, zero_add] at hs
  have hf : (repeatIncompatibilityTest r).prob x false = 1 := by
    rw [repeatIncompatibilityTest_false, hs, one_pow]
  have hs' := (repeatIncompatibilityTest (I := I) (V := V) r).sum_prob x
  simp only [Fintype.sum_bool, hf] at hs'
  linarith

/-- On an incompatible input, all repetitions miss with probability at most `8⁻ʳ`. -/
theorem repeatIncompatibilityTest_miss (r : ℕ) (x : I → CRecord V)
    (hx : IncompatibleRecords x) :
    (repeatIncompatibilityTest r).prob x false ≤ (1 / 8 : ℝ) ^ r := by
  rw [repeatIncompatibilityTest_false]
  have ht := incompatibilityTest_correct x hx
  have hs := incompatibilityTest.sum_prob x
  simp only [Fintype.sum_bool] at hs
  exact pow_le_pow_left₀ (incompatibilityTest.prob_nonneg x false) (by linarith) r

/-- The success probability is at least one minus the geometric miss allowance. -/
theorem repeatIncompatibilityTest_correct (r : ℕ) (x : I → CRecord V)
    (hx : IncompatibleRecords x) :
    1 - (1 / 8 : ℝ) ^ r ≤ (repeatIncompatibilityTest r).prob x true := by
  have hm := repeatIncompatibilityTest_miss r x hx
  have hs := (repeatIncompatibilityTest (I := I) (V := V) r).sum_prob x
  simp only [Fintype.sum_bool] at hs
  linarith

/-- Six repetitions supply the small fixed error used by the upward-radius sample. -/
theorem six_tests_miss (x : I → CRecord V) (hx : IncompatibleRecords x) :
    (repeatIncompatibilityTest 6).prob x false ≤ (1 / 40000 : ℝ) :=
  (repeatIncompatibilityTest_miss 6 x hx).trans (by norm_num)

end MonoidProduct.ColoredInversion
