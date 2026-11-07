import MonoidProduct.Stock.OptimizationTree
import MonoidProduct.Stock.OptimizationSchedule

/-!
# The concrete honest-capped stock optimizer

All calls below are actual native quantum algorithms extracted from proved
crossover duals and the uniform CIP decision bound. No optimizer oracle or
abstract correctness/cost hypothesis remains in the main success theorem.
-/

namespace MonoidProduct.Stock.Optimization
open QuantumQueryComplexity
open MonoidProduct.Stock.Chan
open MonoidProduct.Infix.CappedQueryStopped
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {L : ℕ} [NeZero L] {S P : Type} [Fintype S] [DecidableEq S]
  [AddCommGroup P] [LinearOrder P] [IsOrderedAddMonoid P]

/-- Exact crossover used in the reference semantics of the actual stock calls. -/
noncomputable def stockCrossValue (value : Fin L → S → P)
    (depth _h : ℕ) (node : Fin L) (x : Fin L → S) : GainValue value :=
  treeCrossover value (depth-1) node x

/-- A single date has the known optional no-trade value. -/
def stockLeaf (value : Fin L → S → P) (_node : Fin L) : GainValue value :=
  ⟨0,zero_mem_gainAlphabet value⟩

/-- The exact reference semantics of the recursive query program are the real
stock optimum on every subtree, including every adaptive threshold target. -/
theorem stockOptimum_eq_treeProfit (value : Fin L → S → P) (depth h : ℕ)
    (node : Fin L) (x : Fin L → S) :
    ProgramOptimizer.optimum (stockCrossValue value) stockChild (stockLeaf value)
      depth h node x = treeProfit value depth node x := by
  induction depth generalizing h node with
  | zero => exact (treeProfit_zero value node x).symm
  | succ d ih =>
      rw [ProgramOptimizer.optimum]
      simp only [ih,stockCrossValue,Nat.add_sub_cancel]
      rw [treeProfit_decomposition]
      apply le_antisymm
      · apply Optimizer.idealScan_le
        · exact le_max_left _ _
        · intro next hn
          obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hn
          exact (le_maxFun (fun a : Fin 256 => treeProfit value d (stockChild node a) x) a).trans
            (le_max_right _ _)
      · apply max_le
        · exact Optimizer.le_idealScan _ _ _
        · apply maxFun_le
          intro a
          exact Optimizer.value_le_idealScan (fun next => treeProfit value d next x)
            (List.ofFn (stockChild node)) (treeCrossover value d node x)
            (List.mem_ofFn.mpr ⟨a,rfl⟩)

/-- Actual amplified native crossover call at the scheduled recursion depth. -/
noncomputable def stockCrossCall (value : Fin L → S → P)
    (depth h : ℕ) (node : Fin L) : Call (Fin L) S (GainValue value) :=
  Classical.choose (exists_crossover_call value
    (fun a => stockIndex (depth-1) (stockChild node a)) (amplificationDepth h))

/-- The crossover call has the explicit local cap used in record charging. -/
theorem stockCrossCall_cap (value : Fin L → S → P) (d h : ℕ) (node : Fin L) :
    ((stockCrossCall value (d+1) h node).cap : ℝ) ≤
      crossoverCapCoefficient*((h:ℝ)+1)*(16:ℝ)^d := by
  have hc := (Classical.choose_spec (exists_crossover_call value
    (fun a => stockIndex d (stockChild node a)) (amplificationDepth h))).1
  exact hc.trans (crossover_cap_schedule d h)

/-- The actual crossover's measured error satisfies its depth schedule. -/
theorem stockCrossCall_error (value : Fin L → S → P) (d h : ℕ) (node : Fin L)
    (x : Fin L → S) :
    (IdealCall.deterministic (stockCrossCall value (d+1) h node)
      (stockCrossValue value (d+1) h node)).error x ≤ callError h := by
  exact (Classical.choose_spec (exists_crossover_call value
    (fun a => stockIndex d (stockChild node a)) (amplificationDepth h))).2 x

/-- Actual amplified native threshold call, conditional only on CIP's bound. -/
noncomputable def stockTestCall (value : Fin L → S → P) {C : ℝ}
    (hC : 0 ≤ C) (hcip : FiniteCIPBound C)
    (depth h : ℕ) (node : Fin L) (v : GainValue value) : Call (Fin L) S Bool :=
  Classical.choose (exists_threshold_call value (stockIndex depth node) v.val hC hcip
    (amplificationDepth h))

/-- The actual threshold's cap fits the local query schedule. -/
theorem stockTestCall_cap (value : Fin L → S → P) {C : ℝ}
    (hC : 0 ≤ C) (hcip : FiniteCIPBound C) (d h : ℕ) (node : Fin L) (v : GainValue value) :
    ((stockTestCall value hC hcip d (h+1) node v).cap : ℝ) ≤
      thresholdCapCoefficient C*((h:ℝ)+1)*(16:ℝ)^d := by
  exact (Classical.choose_spec (exists_threshold_call value (stockIndex d node) v.val hC hcip
    (amplificationDepth (h+1)))).1 |>.trans (threshold_cap_schedule hC d h)

/-- The threshold's measured error is charged only to ideal visits, not arbitrary
branches reached after an earlier wrong answer. -/
theorem stockTestCall_error (value : Fin L → S → P) {C : ℝ}
    (hC : 0 ≤ C) (hcip : FiniteCIPBound C) (d h : ℕ) (node : Fin L) (v : GainValue value)
    (x : Fin L → S) :
    (IdealCall.deterministic (stockTestCall value hC hcip d (h+1) node v)
      (fun y => decide (v < ProgramOptimizer.optimum (stockCrossValue value) stockChild
        (stockLeaf value) d (h+1) node y))).error x ≤ callError h := by
  simp_rw [stockOptimum_eq_treeProfit]
  exact ((Classical.choose_spec (exists_threshold_call value (stockIndex d node) v.val hC hcip
    (amplificationDepth (h+1)))).2 x).trans (callError_succ_le h)

/-- Actual stock query tree, using native crossover and threshold calls. -/
noncomputable def stockProgram (value : Fin L → S → P) {C : ℝ}
    (hC : 0 ≤ C) (hcip : FiniteCIPBound C) (depth : ℕ) (node : Fin L) :
    Program (Fin L) S (GainValue value) :=
  ProgramOptimizer.optimize (stockCrossCall value) (stockTestCall value hC hcip)
    (stockCrossValue value) stockChild (stockLeaf value) depth 0 node

/-- The concrete capped stock optimizer succeeds on the exact optional profit
with probability at least `5/6`. Its actual preparation cost is always at most
the global budget, including all branches following incorrect primitive answers.
The only external theorem hypothesis is the uniform finite-alphabet CIP bound. -/
theorem stockProgram_capped_success (value : Fin L → S → P) {C : ℝ}
    (hC : 0 ≤ C) (hcip : FiniteCIPBound C) (depth : ℕ) (node : Fin L)
    (budget : ℕ) (hb : 0 < budget)
    (hcap : 48*optimizerCapCoefficient C*(16:ℝ)^depth ≤ budget) (x : Fin L → S) :
    ((stockProgram value hC hcip depth node).run budget).cost x ≤ budget ∧
      5/6 ≤ ((stockProgram value hC hcip depth node).run budget).prob x
        (some (treeProfit value depth node x)) := by
  have hs := ProgramOptimizer.capped_success_256 (stockCrossCall value)
    (stockTestCall value hC hcip) (stockCrossValue value) stockChild (stockLeaf value)
    (fun d h => thresholdCapCoefficient C*((h:ℝ)+1)*(16:ℝ)^d)
    (fun _ h => callError h) (optimizerCapCoefficient_nonneg hC) x
    (stockTestCall_cap value hC hcip) ?_ (fun d h node v => stockTestCall_error value hC hcip d h node v x)
    ?_ depth node budget hb hcap
  · simpa only [stockOptimum_eq_treeProfit,stockProgram] using hs
  · intro d h node
    calc
      _ ≤ crossoverCapCoefficient*((h:ℝ)+1)*(16:ℝ)^d +
          (thresholdCapCoefficient C*((h:ℝ)+1)*(16:ℝ)^d)*256 :=
        add_le_add (stockCrossCall_cap value d h node) le_rfl
      _ = optimizerCapCoefficient C*((h:ℝ)+1)*(16:ℝ)^d := by
        unfold optimizerCapCoefficient
        ring
      _ ≤ optimizerCapCoefficient C*((h:ℝ)+1)*(16:ℝ)^(d+1) := by
        apply mul_le_mul_of_nonneg_left
        · exact pow_le_pow_right₀ (by norm_num) (by omega)
        · exact mul_nonneg (optimizerCapCoefficient_nonneg hC) (by positivity)
  · intro d h node
    exact (add_le_add (stockCrossCall_error value d h node x) le_rfl).trans
      (by simpa [mul_comm] using local_error_schedule h)

/-- At a full power-length root, the finite stock tree returns the exact
chronological optional optimum of the original coordinate-dependent prices. -/
theorem treeProfit_root (D : ℕ) (value : Fin (256^D) → S → P) (x : Fin (256^D) → S) :
    treeProfit value D 0 x = encodedProfit value id x := by
  apply Subtype.ext
  change optionalProfit (fun i => value (stockIndex D 0 i) (x (stockIndex D 0 i))) = _
  simp only [stockIndex_root]
  rfl

/-- Complete capped preparation for an unpadded power-length stock word. -/
theorem power_stock_preparation (D : ℕ) (value : Fin (256^D) → S → P) {C : ℝ}
    (hC : 0 ≤ C) (hcip : FiniteCIPBound C) (budget : ℕ) (hb : 0 < budget)
    (hcap : 48*optimizerCapCoefficient C*(16:ℝ)^D ≤ budget) :
    ∃ A : Preparation (Fin (256^D)) S (Option (GainValue value)),
      (∀ x, A.cost x ≤ budget) ∧
      ∀ x, 5/6 ≤ A.prob x (some (encodedProfit value id x)) := by
  refine ⟨(stockProgram value hC hcip D 0).run budget,?_,?_⟩
  · intro x; exact (stockProgram_capped_success value hC hcip D 0 budget hb hcap x).1
  · intro x
    have h := (stockProgram_capped_success value hC hcip D 0 budget hb hcap x).2
    simpa only [treeProfit_root] using h

end MonoidProduct.Stock.Optimization
