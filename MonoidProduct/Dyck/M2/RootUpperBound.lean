import MonoidProduct.Dyck.M2.RootResetGram
import MonoidProduct.Dyck.M2.RootResetBudget
import MonoidProduct.Dyck.M2.LazyReduction

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional square-root quantum query upper bound for M₂

The actual stratified preparation and its all-input expected-work budget supply
the exact separator data. Physical-length induction constructs one exact dual,
then native adversary extraction gives a fixed-query bounded-error algorithm.
Every input letter is an arbitrary element of the fifteen-element monoid.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity

/-- Concrete local separator Grams, with no algorithmic or quantitative premises. -/
theorem exists_rootSeparatorGramData {n : ℕ} (hn : 0 < n) :
    Nonempty (M2SeparatorGramData n 512
      (8000000 * rootResetBudgetConstant concreteStratifiedDetectorFamily)
      (1 / 8000000)) := by
  apply exists_rootSeparatorGramData_of_budget concreteStratifiedDetectorFamily hn
  intro x
  exact rootResetPreparation_budget concreteStratifiedDetectorFamily hn x

/-- All sixteen boundary predicates have an unconditional uniform square-root dual. -/
theorem exists_hasDual_boundary_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ n (A B : Boundary),
      HasDual (boundaryWordPredicate A B : M2Word n → Bool) (C * Real.sqrt (n : ℝ)) := by
  apply hasDual_boundary_sqrt_of_separatorData 512
    (8000000 * rootResetBudgetConstant concreteStratifiedDetectorFamily) (1 / 8000000)
    (by norm_num) ?_ (by norm_num) (fun _ hn => exists_rootSeparatorGramData hn)
  have h := rootResetBudgetConstant_ge_one concreteStratifiedDetectorFamily
  positivity

/-- The lazy physical zero predicate has an unconditional uniform square-root dual. -/
theorem exists_hasDual_lazyZero_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ n, HasDual (lazyZero n) (C * Real.sqrt (n : ℝ)) := by
  apply hasDual_lazyZero_sqrt_of_separatorData 512
    (8000000 * rootResetBudgetConstant concreteStratifiedDetectorFamily) (1 / 8000000)
    (by norm_num) ?_ (by norm_num) (fun _ hn => exists_rootSeparatorGramData hn)
  have h := rootResetBudgetConstant_ge_one concreteStratifiedDetectorFamily
  positivity

/-- A fixed absolute coefficient furnished by the proved lazy-zero dual construction. -/
noncomputable def lazySqrtConstant : ℝ := exists_hasDual_lazyZero_sqrt.choose

/-- The selected lazy-zero coefficient is strictly positive. -/
theorem lazySqrtConstant_pos : 0 < lazySqrtConstant :=
  exists_hasDual_lazyZero_sqrt.choose_spec.1

/-- Unconditional lazy-zero dual bound, including the empty word. -/
theorem hasDual_lazyZero_sqrt (n : ℕ) :
    HasDual (lazyZero n) (lazySqrtConstant * Real.sqrt (n : ℝ)) :=
  exists_hasDual_lazyZero_sqrt.choose_spec.2 n

/-- The complete product of arbitrary M₂ letters has an unconditional exact dual. -/
theorem product_hasDual_sqrt (n : ℕ) :
    HasDual (orderedProd : (Fin n → DyckNF 2) → DyckNF 2)
      ((144 * lazySqrtConstant) * Real.sqrt (n : ℝ)) :=
  product_hasDual_sqrt_of_lazyZero n lazySqrtConstant lazySqrtConstant_pos.le
    (hasDual_lazyZero_sqrt _)

/-- An attained native algorithm computes the full M₂ product with error at most
one sixteenth and a literal worst-case square-root query cap. -/
theorem product_queryCounts (n : ℕ) :
    ∃ q : ℕ, q ∈ QueryCounts (id : (Fin n → DyckNF 2) → Fin n → DyckNF 2)
      orderedProd (1 / 16) ∧
      (q : ℝ) ≤ (8192 * (1 + 144 * lazySqrtConstant)) * Real.sqrt (n : ℝ) := by
  let : Nonempty (DyckNF 2) := ⟨1⟩
  by_cases hn : n = 0
  · subst n
    refine ⟨0, mem_queryCounts (computesWithErrorOn_const id
      (orderedProd (fun i : Fin 0 => Fin.elim0 i))
      (fun x => congrArg _ (Subsingleton.elim _ _)) (by norm_num)), ?_⟩
    simp
  · obtain ⟨K, hK, P, hP⟩ := (product_hasDual_sqrt n).hasDualOn
    let _ := hK
    let _ := Classical.decEq K
    obtain ⟨q, hq, hcap⟩ := exists_algorithm_of_dualPairOn_uniform P hP
      (mul_nonneg (mul_nonneg (by norm_num) lazySqrtConstant_pos.le) (Real.sqrt_nonneg _))
    refine ⟨q, hq, ?_⟩
    have hs : 1 ≤ Real.sqrt (n : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
    norm_num [uniformExtractionConstant] at hcap
    nlinarith

/-- Unconditional one-third-error quantum query bound for full M₂ product. -/
theorem product_qQuery_sqrt (n : ℕ) :
    (qQuery (orderedProd : (Fin n → DyckNF 2) → DyckNF 2) (1 / 3) : ℝ) ≤
      (8192 * (1 + 144 * lazySqrtConstant)) * Real.sqrt (n : ℝ) :=
  product_qQuery_sqrt_of_lazyZero n lazySqrtConstant lazySqrtConstant_pos.le
    (hasDual_lazyZero_sqrt _)

/-- Full product over arbitrary letters of M₂ has quantum query complexity O(√n). -/
theorem product_qQuery_isBigO_sqrt :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (qQuery (orderedProd : (Fin n → DyckNF 2) → DyckNF 2) (1 / 3) : ℝ))
      (fun n : ℕ => Real.sqrt (n : ℝ)) :=
  product_qQuery_isBigO_sqrt_of_lazyZero lazySqrtConstant lazySqrtConstant_pos.le
    hasDual_lazyZero_sqrt

end MonoidProduct.M2
