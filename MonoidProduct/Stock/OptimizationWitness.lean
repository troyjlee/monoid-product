import QuantumQueryComplexity.HasDual
import QuantumQueryComplexity.Quantum.UniformHasDual
import Mathlib.Data.Prod.Lex

/-!
# Native maximum finding with an exact attaining index

The value and its index are maximized together in lexicographic order. This
removes ambiguity from ties and proves an actual `QueryCounts` upper bound,
uniform in the value alphabet. It is an extrema primitive for the stock proof,
not a proof of the recursive Chan decision-to-optimization reduction.
-/

namespace MonoidProduct.Stock.Optimization

open QuantumQueryComplexity

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

variable {ι σ V : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
  [Fintype σ] [DecidableEq σ] [LinearOrder V]

/-- Maximum value together with its largest attaining index. The index is
retained in the output rather than chosen from the unknown input afterward. -/
noncomputable def maximumWithIndex (value : ι → σ → V) (x : ι → σ) :
    Lex (V × ι) := maxFun fun i => toLex (value i (x i), i)

/-- The returned pair is an actual input coordinate and its exact value. -/
theorem maximumWithIndex_attained (value : ι → σ → V) (x : ι → σ) :
    ∃ i, ofLex (maximumWithIndex value x) = (value i (x i), i) := by
  obtain ⟨i, hi⟩ := exists_eq_maxFun (fun i => toLex (value i (x i), i))
  exact ⟨i, congrArg ofLex hi.symm⟩

/-- The output's value is exactly the value at its reported attaining index. -/
theorem maximumWithIndex_authentic (value : ι → σ → V) (x : ι → σ) :
    (ofLex (maximumWithIndex value x)).1 =
      value (ofLex (maximumWithIndex value x)).2
        (x (ofLex (maximumWithIndex value x)).2) := by
  obtain ⟨i, hi⟩ := maximumWithIndex_attained value x
  simp [hi]

/-- Every candidate is bounded above by the returned value. -/
theorem le_maximumWithIndex (value : ι → σ → V) (x : ι → σ) (i : ι) :
    value i (x i) ≤ (ofLex (maximumWithIndex value x)).1 := by
  exact Prod.Lex.monotone_fst _ _ (le_maxFun (fun j => toLex (value j (x j), j)) i)

/-- The first output coordinate is the exact maximum, not an approximation. -/
theorem maximumWithIndex_value (value : ι → σ → V) (x : ι → σ) :
    (ofLex (maximumWithIndex value x)).1 = maxFun (fun i => value i (x i)) := by
  obtain ⟨i, hi⟩ := maximumWithIndex_attained value x
  refine le_antisymm ?_ (maxFun_le (le_maximumWithIndex value x))
  rw [hi]
  exact le_maxFun (fun j => value j (x j)) i

/-- Indexed value maps and an attaining index cost at most `48*sqrt(n)` in
the exact adversary-dual model, with no restriction on the value range. -/
theorem maximumWithIndex_hasDual (value : ι → σ → V) :
    HasDual (maximumWithIndex value) (48 * Real.sqrt (Fintype.card ι)) := by
  have h := HasDual.max' (Pi := ι) (c₀ := 2) (by norm_num : (0 : ℝ) ≤ 2)
    (g := fun i x => toLex (value i (x i), i))
    (fun i => hasDual_ofCoord i (fun s => toLex (value i s, i)))
  convert h using 1 <;> try rfl
  ring

variable [Nonempty V]

/-- A native full-value quantum algorithm returns both the exact maximum and
an attaining index with error at most `1/16`. This is an attained physical-query
count, not merely a bound on an infimum that might be empty. -/
theorem maximumWithIndex_queryCounts (value : ι → σ → V) :
    ∃ q : ℕ,
      q ∈ QueryCounts (id : (ι → σ) → ι → σ) (maximumWithIndex value) (1 / 16) ∧
      (q : ℝ) ≤ uniformExtractionConstant * (1 + 48 * Real.sqrt (Fintype.card ι)) := by
  obtain ⟨K, hK, P, hP⟩ := (maximumWithIndex_hasDual value).hasDualOn
  let _ := hK
  let _ := Classical.decEq K
  exact exists_algorithm_of_dualPairOn_uniform P hP (by positivity)

/-- The native bounded-error query bound for an exact value and attaining index,
uniform in both the input alphabet and value precision. -/
theorem maximumWithIndex_qQuery_le (value : ι → σ → V) :
    (qQuery (maximumWithIndex value) (1 / 3) : ℝ) ≤
      uniformExtractionConstant * (1 + 48 * Real.sqrt (Fintype.card ι)) := by
  exact qQueryOn_third_le_of_hasDualOn_uniform
    (maximumWithIndex_hasDual value).hasDualOn (by positivity)

end MonoidProduct.Stock.Optimization
