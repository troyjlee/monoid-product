import MonoidProduct.Dyck.FixedHeight.M3RootPreparation
import MonoidProduct.Dyck.M3.NativeProduct

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional native square-root query bound for the full M₃ product

This theorem constructs finite native quantum algorithms over the original
31-element monoid alphabet. Their bounded-error correctness holds on every
input and their query counts have a uniform deterministic square-root cap.
All eligible-dual, physical-sampler, validity, and recursion obligations have
been proved, rather than retained as parameters or new axioms.
-/
namespace MonoidProduct.M3
open QuantumQueryComplexity FixedHeight

/-- The full arbitrary-letter M₃ product has an unconditional uniform root dual,
including the empty input. Both output-side budgets belong to one exact dual. -/
theorem product_hasDual_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ n,
      HasDual (orderedProd : (Fin n → DyckNF 3) → DyckNF 3) (C * Real.sqrt (n : ℝ)) :=
  product_hasDual_sqrt_of_separatorData 512 m3RootSeparatorConstant (1 / 5000000)
    (by norm_num) (by decide) m3RootSeparatorConstant_pos.le (by norm_num)
    exists_m3SeparatorGramData

/-- For every length there is a finite native bounded-error circuit computing the
full M₃ product, with a uniform worst-case O(√n) physical-query cap. The result
has no semantic, probability, sampler-existence or query-theoretic hypotheses. -/
theorem exists_nativeProduct_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ∃ D : NativeProductCircuit n,
      D.Correct (1 / 3) ∧ (D.queries : ℝ) ≤ C * Real.sqrt (n : ℝ) :=
  exists_nativeProduct_sqrt_of_separatorData 512 m3RootSeparatorConstant (1 / 5000000)
    (by norm_num) (by decide) m3RootSeparatorConstant_pos.le (by norm_num)
    exists_m3SeparatorGramData

/-- The actual native arbitrary-product query complexity is uniformly bounded by
C√n, without a promise on inputs, event counts, alphabet values or length. -/
theorem product_qQuery_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ n,
      (qQuery (orderedProd : (Fin n → DyckNF 3) → DyckNF 3) (1 / 3) : ℝ) ≤
        C * Real.sqrt (n : ℝ) :=
  product_qQuery_sqrt_of_separatorData 512 m3RootSeparatorConstant (1 / 5000000)
    (by norm_num) (by decide) m3RootSeparatorConstant_pos.le (by norm_num)
    exists_m3SeparatorGramData

end MonoidProduct.M3
