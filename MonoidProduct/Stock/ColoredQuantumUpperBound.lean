import MonoidProduct.Stock.ColoredRecursion
import QuantumQueryComplexity.Quantum.UniformHasDual
import Mathlib.Analysis.Asymptotics.Defs

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Native quantum colored-inversion square-root upper bound

The exact recursively constructed dual is converted once to an actual native
full-record quantum query algorithm. The coefficient is absolute and has no
dependence on the finite value alphabet, magnitude, or precision.
-/
namespace MonoidProduct.ColoredInversion
open QuantumQueryComplexity

variable {V : Type} [Fintype V] [LinearOrder V]

/-- The concrete uniform dual coefficient is nonnegative. -/
theorem coloredSqrtConstant_nonneg : 0 ≤ coloredSqrtConstant := by
  unfold coloredSqrtConstant
  have h : 0 ≤ coloredProfileConstant := le_trans (by norm_num) coloredProfileConstant_ge_one
  positivity

/-- An actual attained native query count computes colored inversion with
error at most one sixteenth, with a literal uniform worst-case query cap. -/
theorem CIP_queryCounts (n : ℕ) :
    ∃ q : ℕ, q ∈ QueryCounts (id : CWord n V → Fin n → CRecord V) (CIP n) (1 / 16) ∧
      (q : ℝ) ≤ uniformExtractionConstant * (1 + coloredSqrtConstant * Real.sqrt n) := by
  obtain ⟨K, hK, P, hP⟩ := (hasDual_CIP_sqrt (V := V) n).hasDualOn
  let _ := hK
  let _ := Classical.decEq K
  exact exists_algorithm_of_dualPairOn_uniform P hP
    (mul_nonneg coloredSqrtConstant_nonneg (Real.sqrt_nonneg _))

/-- The empty colored word has no witness. -/
theorem CIP_zero (x : CWord 0 V) : CIP 0 x = false := by
  simp [CIP]

/-- Unconditional native one-third-error square-root query upper bound,
including the empty input. -/
theorem CIP_qQuery_sqrt (n : ℕ) :
    (qQuery (CIP n (V := V)) (1 / 3) : ℝ) ≤
      (uniformExtractionConstant * (1 + coloredSqrtConstant)) * Real.sqrt n := by
  by_cases hn : n = 0
  · subst n
    have hz := qQueryOn_const_eq_zero (id : CWord 0 V → Fin 0 → CRecord V)
      (f := CIP 0) (c := false) CIP_zero (by norm_num : (0 : ℝ) ≤ 1 / 3)
    simpa only [qQuery, hz, Nat.cast_zero, Real.sqrt_zero, mul_zero] using (le_refl (0 : ℝ))
  · have hs : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
    have h := qQueryOn_third_le_of_hasDualOn_uniform
      (hasDual_CIP_sqrt (V := V) n).hasDualOn
      (mul_nonneg coloredSqrtConstant_nonneg (Real.sqrt_nonneg _))
    apply h.trans
    have hc : 0 ≤ uniformExtractionConstant := by unfold uniformExtractionConstant; positivity
    have hm := mul_le_mul_of_nonneg_left hs hc
    nlinarith

/-- For each finite alphabet, native query complexity is asymptotically
`O(sqrt n)` with the same absolute coefficient supplied above. -/
theorem CIP_qQuery_isBigO_sqrt :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (qQuery (CIP n (V := V)) (1 / 3) : ℝ)) (fun n : ℕ => Real.sqrt n) := by
  apply Asymptotics.IsBigO.of_bound (uniformExtractionConstant * (1 + coloredSqrtConstant))
  apply Filter.Eventually.of_forall
  intro n
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_nonneg (Real.sqrt_nonneg _)] using CIP_qQuery_sqrt (V := V) n

end MonoidProduct.ColoredInversion
