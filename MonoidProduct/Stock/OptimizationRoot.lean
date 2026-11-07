import MonoidProduct.Stock.OptimizationUpper
import MonoidProduct.Stock.ColoredRecursion
import QuantumQueryComplexity.Quantum.Postcomp
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Unconditional native square-root stock optimization

The complete colored-inversion theorem discharges the last premise of the
concrete Chan optimizer. The final native quantum algorithm returns the exact
maximum strict gain and a canonical attaining buy/sell pair. Its physical query
cap is an absolute constant times `√n`, independent of the input alphabet,
price magnitude, precision, and ties.
-/

namespace MonoidProduct.Stock.Optimization
open QuantumQueryComplexity
open MonoidProduct.ColoredInversion
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-- The unconditional CIP construction supplies the only decision premise of
the concrete stock optimizer. -/
theorem finiteCIPBound_coloredSqrtConstant : FiniteCIPBound coloredSqrtConstant := by
  intro n V _ _
  exact hasDual_CIP_sqrt n

/-- The absolute CIP coefficient is nonnegative. -/
theorem coloredSqrtConstant_nonneg : 0 ≤ coloredSqrtConstant := by
  unfold coloredSqrtConstant
  have h := coloredProfileConstant_ge_one
  positivity

/-- Explicit absolute physical-query coefficient for exact stock optimization. -/
noncomputable def stockRootConstant : ℝ := stockQueryConstant coloredSqrtConstant

variable {S P : Type} [Fintype S] [DecidableEq S]
  [AddCommGroup P] [LinearOrder P] [IsOrderedAddMonoid P] {n : ℕ}

/-- Exact strict-stock output, uniformly defined for every input length at least
two: original maximum gain and a deterministic attaining chronological pair. -/
noncomputable def exactStockOutput (hn : 2 ≤ n) (value : Fin n → S → P) (x : Fin n → S) :
    P×Trade n := by
  letI := trade_nonempty hn
  exact canonicalOutput (fun i => value i (x i))

/-- The pair in the exact stock output really attains its reported gain. -/
theorem exactStockOutput_attained (hn : 2 ≤ n) (value : Fin n → S → P) (x : Fin n → S) :
    (exactStockOutput hn value x).1 =
      value (exactStockOutput hn value x).2.val.2 (x (exactStockOutput hn value x).2.val.2) -
      value (exactStockOutput hn value x).2.val.1 (x (exactStockOutput hn value x).2.val.1) := by
  letI := trade_nonempty hn
  exact canonicalOutput_attained (fun i => value i (x i))

/-- Every strict chronological trade has gain at most the reported exact output. -/
theorem gain_le_exactStockOutput (hn : 2 ≤ n) (value : Fin n → S → P) (x : Fin n → S)
    (p : Trade n) : value p.val.2 (x p.val.2)-value p.val.1 (x p.val.1) ≤
      (exactStockOutput hn value x).1 := by
  letI := trade_nonempty hn
  rw [exactStockOutput_attained]
  exact gain_le_canonicalTrade (fun i => value i (x i)) p

/-- An unconditional attained native-query count for exact strict stock profit
and its attaining pair, with error at most `1/16` and absolute `C√n` cap. -/
theorem exactStock_queryCounts (hn : 2 ≤ n) (value : Fin n → S → P) :
    ∃ q : ℕ, q ∈ QueryCounts (id : (Fin n → S) → Fin n → S)
      (exactStockOutput hn value) (1/16) ∧ (q:ℝ) ≤ stockRootConstant*Real.sqrt n := by
  cases n with
  | zero => omega
  | succ n =>
      cases n with
      | zero => omega
      | succ n =>
          have he : exactStockOutput hn value =
              (fun x => canonicalOutput (fun i => value i (x i))) := by
            funext x
            rfl
          rw [he]
          simpa [stockRootConstant,Nat.cast_add,Nat.cast_one,add_assoc] using
            canonicalStock_queryCounts_of_cip value coloredSqrtConstant_nonneg
              finiteCIPBound_coloredSqrtConstant

/-- Unconditional uniform native bounded-error `O(√n)` query bound for exact
stock optimization with an attaining strict buy/sell pair. -/
theorem exactStock_qQuery_le (hn : 2 ≤ n) (value : Fin n → S → P) :
    (qQuery (exactStockOutput hn value) (1/3):ℝ) ≤ stockRootConstant*Real.sqrt n := by
  obtain ⟨q,hq,hbound⟩ := exactStock_queryCounts hn value
  have h : qQuery (exactStockOutput hn value) (1/3) ≤ q :=
    Nat.sInf_le (queryCounts_mono (by norm_num) hq)
  exact (by exact_mod_cast h : (qQuery (exactStockOutput hn value) (1/3):ℝ) ≤ q).trans hbound

/-- Exact optional-trade output: nonpositive strict gains become no trade, while
positive optima retain their exact profit and canonical attaining pair. -/
noncomputable def optionalStockOutput (hn : 2 ≤ n) (value : Fin n → S → P)
    (x : Fin n → S) : Option (P×Trade n) :=
  let p := exactStockOutput hn value x
  if p.1 ≤ 0 then none else some p

/-- Profit read from an optional-trade output, with no trade worth zero. -/
def optionalStockGain (o : Option (P×Trade n)) : P := o.elim 0 Prod.fst

/-- Optional-trade postprocessing implements exactly `max(0, strict optimum)`. -/
theorem optionalStockOutput_gain (hn : 2 ≤ n) (value : Fin n → S → P) (x : Fin n → S) :
    optionalStockGain (optionalStockOutput hn value x) = max 0 (exactStockOutput hn value x).1 := by
  unfold optionalStockOutput optionalStockGain
  dsimp only
  split_ifs with h
  · simp only [Option.elim_none,max_eq_left h]
  · simp only [Option.elim_some,max_eq_right (le_of_not_ge h)]

/-- The optional output has the exact optional stock optimum over all strict
pairs, including the all-nonpositive case. -/
theorem optionalStockOutput_optimal (hn : 2 ≤ n) (value : Fin n → S → P) (x : Fin n → S) :
    optionalStockGain (optionalStockOutput hn value x) = optionalProfit (fun i => value i (x i)) := by
  rw [optionalStockOutput_gain]
  apply le_antisymm
  · apply max_le (optionalProfit_nonneg _)
    rw [exactStockOutput_attained]
    exact gain_le_optionalProfit (fun i => value i (x i)) _ _ (exactStockOutput hn value x).2.property
  · apply optionalProfit_le _ (le_max_left _ _)
    intro i j hij
    exact (gain_le_exactStockOutput hn value x ⟨(i,j),hij⟩).trans (le_max_right _ _)

/-- Whenever an optional output reports a trade, its gain is positive and its
strict chronological pair genuinely attains that reported gain. -/
theorem optionalStockOutput_some (hn : 2 ≤ n) (value : Fin n → S → P) (x : Fin n → S)
    {p : P×Trade n} (hp : optionalStockOutput hn value x = some p) :
    0 < p.1 ∧ p.1 = value p.2.val.2 (x p.2.val.2)-value p.2.val.1 (x p.2.val.1) := by
  unfold optionalStockOutput at hp
  dsimp only at hp
  by_cases h : (exactStockOutput hn value x).1 ≤ 0
  · simp [h] at hp
  · rw [if_neg h] at hp
    have he : exactStockOutput hn value x = p := Option.some.inj hp
    subst p
    exact ⟨lt_of_not_ge h,exactStockOutput_attained hn value x⟩

/-- Free native measurement postprocessing supplies optional no trade without
changing the attained query count, error bound, or absolute square-root cap. -/
theorem optionalStock_queryCounts (hn : 2 ≤ n) (value : Fin n → S → P) :
    ∃ q : ℕ, q ∈ QueryCounts (id : (Fin n → S) → Fin n → S)
      (optionalStockOutput hn value) (1/16) ∧ (q:ℝ) ≤ stockRootConstant*Real.sqrt n := by
  obtain ⟨q,hq,hbound⟩ := exactStock_queryCounts hn value
  refine ⟨q,?_,hbound⟩
  exact queryCounts_postcomp (fun p : P×Trade n => if p.1 ≤ 0 then none else some p)
    id (exactStockOutput hn value) (1/16) hq

/-- Native one-third-error optional-trade complexity has the same square-root bound. -/
theorem optionalStock_qQuery_le (hn : 2 ≤ n) (value : Fin n → S → P) :
    (qQuery (optionalStockOutput hn value) (1/3):ℝ) ≤ stockRootConstant*Real.sqrt n := by
  obtain ⟨q,hq,hbound⟩ := optionalStock_queryCounts hn value
  have h : qQuery (optionalStockOutput hn value) (1/3) ≤ q :=
    Nat.sInf_le (queryCounts_mono (by norm_num) hq)
  exact (by exact_mod_cast h : (qQuery (optionalStockOutput hn value) (1/3):ℝ) ≤ q).trans hbound

/-- Precise asymptotic wrapper for any fixed finite physical alphabet and any
known coordinate-dependent price family. Lengths zero and one are assigned zero
complexity here because the strict optimization problem is defined for `n≥2`. -/
theorem exactStock_qQuery_isBigO_sqrt (value : ∀ n : ℕ, Fin n → S → P) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => if hn : 2 ≤ n then
        (qQuery (exactStockOutput hn (value n)) (1/3):ℝ) else 0)
      (fun n : ℕ => Real.sqrt n) := by
  apply Asymptotics.IsBigO.of_bound stockRootConstant
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  simpa only [dif_pos hn,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),
    abs_of_nonneg (Real.sqrt_nonneg _)] using exactStock_qQuery_le hn (value n)

/-- The same precise fixed-alphabet asymptotic statement for optional trading. -/
theorem optionalStock_qQuery_isBigO_sqrt (value : ∀ n : ℕ, Fin n → S → P) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => if hn : 2 ≤ n then
        (qQuery (optionalStockOutput hn (value n)) (1/3):ℝ) else 0)
      (fun n : ℕ => Real.sqrt n) := by
  apply Asymptotics.IsBigO.of_bound stockRootConstant
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  simpa only [dif_pos hn,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),
    abs_of_nonneg (Real.sqrt_nonneg _)] using optionalStock_qQuery_le hn (value n)

end MonoidProduct.Stock.Optimization
