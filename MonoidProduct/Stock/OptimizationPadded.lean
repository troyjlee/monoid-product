import MonoidProduct.Stock.OptimizationConcrete
import MonoidProduct.Infix.CappedQueryRestriction

/-! # Arbitrary-length stock preparation by authenticated right padding -/

namespace MonoidProduct.Stock.Optimization
open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {n : ℕ} {S P : Type} [Fintype S] [DecidableEq S]
  [AddCommGroup P] [LinearOrder P] [IsOrderedAddMonoid P]

/-- Known padded coordinate-dependent price map. The last complete price is
copied, including any position tie-break already encoded in its value. -/
def paddedValue (hn : 0 < n) (value : Fin n → S → P) : Fin (256^paddingDepth n) → S → P :=
  fun i => value (clampIndex hn i)

/-- Exact padded finite label corresponding to one original physical input. -/
noncomputable def paddedProfitLabel (hn : 0 < n) (value : Fin n → S → P)
    (x : Fin n → S) : GainValue (paddedValue hn value) :=
  encodedProfit (paddedValue hn value) id (x ∘ clampIndex hn)

/-- The padded finite label has the exact original chronological profit. -/
theorem paddedProfitLabel_value (hn : 0 < n) (value : Fin n → S → P) (x : Fin n → S) :
    (paddedProfitLabel hn value x).val = optionalProfit (fun i => value i (x i)) := by
  dsimp only [paddedProfitLabel,encodedProfit,paddedValue,Function.comp_apply,id_eq]
  exact optionalProfit_padPrices hn (le_paddingLength hn) (fun i => value i (x i))

/-- Padding changes the square-root length by at most 16. -/
theorem padding_sqrt_le (hn : 2 ≤ n) :
    (16:ℝ)^paddingDepth n ≤ 16*Real.sqrt n := by
  rw [←sqrt_stockLength]
  have hp : ((256^paddingDepth n : ℕ):ℝ) ≤ 256*(n:ℝ) := by
    exact_mod_cast (paddingLength_lt hn).le
  have hs := Real.sqrt_le_sqrt hp
  simpa only [Real.sqrt_mul (by norm_num : (0:ℝ)≤256),show Real.sqrt 256=16 by norm_num] using hs

/-- Natural honest global cap, strictly positive and large enough for Markov. -/
noncomputable def stockBudget (C : ℝ) (n : ℕ) : ℕ :=
  ⌈48*optimizerCapCoefficient C*(16:ℝ)^paddingDepth n⌉₊+1

/-- The global stock budget is positive. -/
theorem stockBudget_pos (C : ℝ) (n : ℕ) : 0 < stockBudget C n := by unfold stockBudget; omega

/-- The global stock budget meets the concrete capped-program requirement. -/
theorem stockBudget_ge (C : ℝ) (n : ℕ) :
    48*optimizerCapCoefficient C*(16:ℝ)^paddingDepth n ≤ stockBudget C n := by
  have h := Nat.le_ceil (48*optimizerCapCoefficient C*(16:ℝ)^paddingDepth n)
  unfold stockBudget
  push_cast
  linarith

/-- The actual integer global cap is uniformly `O(√n)`, with explicit constant. -/
theorem stockBudget_le {C : ℝ} (hC : 0 ≤ C) (hn : 2 ≤ n) :
    (stockBudget C n : ℝ) ≤ (768*optimizerCapCoefficient C+2)*Real.sqrt n := by
  have hc := optimizerCapCoefficient_nonneg hC
  have hp := padding_sqrt_le hn
  have hs : (1:ℝ) ≤ Real.sqrt n := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    exact_mod_cast (show 1 ≤ n by omega)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 48*optimizerCapCoefficient C*(16:ℝ)^paddingDepth n by positivity)
  unfold stockBudget
  push_cast
  nlinarith

/-- Actual honest-capped preparation for an arbitrary stock length at least two.
Its successful finite label contains the exact original optional profit. Native
calls, first-error charging, strict records, and the global cap are all proved;
only the uniform CIP decision theorem remains as a named prerequisite. -/
theorem stock_preparation (hn : 2 ≤ n) (value : Fin n → S → P) {C : ℝ}
    (hC : 0 ≤ C) (hcip : FiniteCIPBound C) :
    ∃ A : Preparation (Fin n) S (Option (GainValue (paddedValue (by omega) value))),
      (∀ x, A.cost x ≤ stockBudget C n) ∧
      (∀ x, 5/6 ≤ A.prob x (some (paddedProfitLabel (by omega) value x))) ∧
      (stockBudget C n : ℝ) ≤ (768*optimizerCapCoefficient C+2)*Real.sqrt n := by
  have hn0 : 0 < n := by omega
  obtain ⟨A,hcost,hsuccess⟩ := power_stock_preparation (paddingDepth n) (paddedValue hn0 value)
    hC hcip (stockBudget C n) (stockBudget_pos C n) (stockBudget_ge C n)
  refine ⟨A.pullback (clampIndex hn0),?_,?_,stockBudget_le hC hn⟩
  · intro x; exact hcost (x ∘ clampIndex hn0)
  · intro x; exact hsuccess (x ∘ clampIndex hn0)

end MonoidProduct.Stock.Optimization
