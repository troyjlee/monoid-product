import MonoidProduct.Tropical.WidthFourEntryAlphabet
import MonoidProduct.Tropical.WidthFourScalarTree
import MonoidProduct.Tropical.WidthFourNativeSchedule
import MonoidProduct.Stock.ChanProgramBounds

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option maxRecDepth 65536

/-! # Concrete capped four-state scalar optimization

The 256-way recursive program uses constructed native crossing and strict
threshold calls on the original oracle. Its finite ordered outputs are exact
tropical values, including bottom. No scalar optimizer is a hypothesis.
-/
namespace MonoidProduct.Tropical.WidthFourScalar
open QuantumQueryComplexity MonoidProduct.Stock.Chan MonoidProduct.Stock.Optimization
open MonoidProduct.Infix.CappedQueryStopped

variable {L : ℕ} [NeZero L] {S : Type} [Fintype S] [DecidableEq S]
  {letter : S → TMat 4}

/-- Exact subtree top, represented in the common finite scalar alphabet. -/
noncomputable def scalarTop (hL : ∀ a, IsPure (letter a)) (d : ℕ) (node : Fin L)
    (x : Fin L → S) : ScalarEntry letter hL := encodeTop hL (stockIndex d node) x

/-- Crossing initial value at a recursive call, before scanning its children. -/
noncomputable def scalarCross (hL : ∀ a, IsPure (letter a))
    (depth _h : ℕ) (node : Fin L) (x : Fin L → S) : ScalarEntry letter hL :=
  encodeCross hL (fun a => stockIndex (depth - 1) (stockChild node a)) x

/-- A singleton pure letter has no full-top path, hence its known leaf is bottom. -/
def scalarLeaf (hL : ∀ a, IsPure (letter a)) (_node : Fin L) : ScalarEntry letter hL :=
  ⟨⊥, bot_mem_utropEntrySums _ _⟩

/-- The ideal generic recursion is exactly the actual product top at every
node, so its adaptive tests compare actual subproblem values. -/
theorem scalarOptimum_eq (hL : ∀ a, IsPure (letter a)) (depth h : ℕ)
    (node : Fin L) (x : Fin L → S) :
    ProgramOptimizer.optimum (scalarCross hL) stockChild (scalarLeaf hL)
      depth h node x = scalarTop hL depth node x := by
  induction depth generalizing h node with
  | zero =>
      apply Subtype.ext
      exact (treeTop_zero hL node x).symm
  | succ d ih =>
      rw [ProgramOptimizer.optimum]
      simp only [ih]
      apply le_antisymm
      · apply Optimizer.idealScan_le
        · change treeCross letter d node x ≤ treeTop letter (d + 1) node x
          rw [treeTop_succ hL]
          exact le_sup_left
        · intro next hn
          obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hn
          change treeTop letter d (stockChild node a) x ≤ treeTop letter (d + 1) node x
          rw [treeTop_succ hL]
          exact (Finset.le_sup (f := fun a => treeTop letter d (stockChild node a) x)
            (Finset.mem_univ a)).trans le_sup_right
      · change treeTop letter (d + 1) node x ≤ _
        rw [treeTop_succ hL]
        apply sup_le
        · exact Optimizer.le_idealScan (fun next => scalarTop hL d next x)
            (List.ofFn (stockChild node)) (scalarCross hL (d + 1) h node x)
        · apply Finset.sup_le
          intro a _
          exact Optimizer.value_le_idealScan (fun next => scalarTop hL d next x)
            (List.ofFn (stockChild node)) (scalarCross hL (d + 1) h node x)
            (List.mem_ofFn.mpr ⟨a, rfl⟩)

private theorem encoded_cross_dual (hL : ∀ a, IsPure (letter a))
    (depth h : ℕ) (node : Fin L) :
    HasDual (scalarCross hL depth h node)
      (crossingConstant 256 * Real.sqrt (256 ^ (depth - 1) : ℕ)) := by
  classical
  exact (crossing_hasDual hL (fun a => stockIndex (depth - 1) (stockChild node a))).ofKer
    fun _ _ => ⟨Subtype.ext, fun h => congrArg Subtype.val h⟩

/-- Actual amplified native crossing call extracted from the proved dual. -/
noncomputable def scalarCrossCall (hL : ∀ a, IsPure (letter a))
    (depth h : ℕ) (node : Fin L) : Call (Fin L) S (ScalarEntry letter hL) := by
  classical
  exact Classical.choose (Call.exists_amplified_of_hasDual
    (encoded_cross_dual hL depth h node)
    (mul_nonneg (crossingConstant_nonneg 256) (Real.sqrt_nonneg _)) (amplificationDepth h))

/-- The native crossing cap satisfies the local square-root schedule. -/
theorem scalarCrossCall_cap (hL : ∀ a, IsPure (letter a)) (d h : ℕ) (node : Fin L) :
    ((scalarCrossCall hL (d + 1) h node).cap : ℝ) ≤
      nativeCapCoefficient (crossingConstant 256) * ((h : ℝ) + 1) * (16 : ℝ) ^ d := by
  exact (Classical.choose_spec (Call.exists_amplified_of_hasDual
    (encoded_cross_dual hL (d + 1) h node)
    (mul_nonneg (crossingConstant_nonneg 256) (Real.sqrt_nonneg _))
    (amplificationDepth h))).1 |>.trans
      (native_cap_schedule (crossingConstant_nonneg 256) d h h (by omega))

/-- The actual crossing's measured first-error charge obeys its depth schedule. -/
theorem scalarCrossCall_error (hL : ∀ a, IsPure (letter a)) (d h : ℕ) (node : Fin L)
    (x : Fin L → S) :
    (IdealCall.deterministic (scalarCrossCall hL (d + 1) h node)
      (scalarCross hL (d + 1) h node)).error x ≤ callError h := by
  exact (Classical.choose_spec (Call.exists_amplified_of_hasDual
    (encoded_cross_dual hL (d + 1) h node)
    (mul_nonneg (crossingConstant_nonneg 256) (Real.sqrt_nonneg _))
    (amplificationDepth h))).2 x

/-- Actual native strict-improvement call for any finite or bottom incumbent. -/
noncomputable def scalarTestCall (hL : ∀ a, IsPure (letter a))
    (d h : ℕ) (node : Fin L) (v : ScalarEntry letter hL) : Call (Fin L) S Bool :=
  Classical.choose (exists_test_call hL (stockIndex d node) v.val (amplificationDepth h))

/-- Native child-test caps fit the linear-depth square-root schedule. -/
theorem scalarTestCall_cap (hL : ∀ a, IsPure (letter a)) (d h : ℕ) (node : Fin L)
    (v : ScalarEntry letter hL) :
    ((scalarTestCall hL d (h + 1) node v).cap : ℝ) ≤
      nativeCapCoefficient thresholdConstant * ((h : ℝ) + 1) * (16 : ℝ) ^ d :=
  (Classical.choose_spec (exists_test_call hL (stockIndex d node) v.val
    (amplificationDepth (h + 1)))).1 |>.trans
      (native_cap_schedule thresholdConstant_nonneg d h (h + 1) le_rfl)

/-- Native tests have the required first-error bound against the exact ideal
recursive optimum, with no correctness assumption about an optimizer. -/
theorem scalarTestCall_error (hL : ∀ a, IsPure (letter a)) (d h : ℕ) (node : Fin L)
    (v : ScalarEntry letter hL) (x : Fin L → S) :
    (IdealCall.deterministic (scalarTestCall hL d (h + 1) node v)
      (fun y => decide (v < ProgramOptimizer.optimum (scalarCross hL) stockChild
        (scalarLeaf hL) d (h + 1) node y))).error x ≤ callError h := by
  simp_rw [scalarOptimum_eq]
  exact ((Classical.choose_spec (exists_test_call hL (stockIndex d node) v.val
    (amplificationDepth (h + 1)))).2 x).trans (callError_succ_le h)

/-- The actual finite adaptive optimizer program before applying its global cap. -/
noncomputable def scalarProgram (hL : ∀ a, IsPure (letter a)) (depth : ℕ) (node : Fin L) :
    Program (Fin L) S (ScalarEntry letter hL) :=
  ProgramOptimizer.optimize (scalarCrossCall hL) (scalarTestCall hL)
    (scalarCross hL) stockChild (scalarLeaf hL) depth 0 node

/-- Concrete native scalar optimization succeeds with probability at least
`5/6` at the exact actual product top. Its preparation has a single honest
query cap, including branches after erroneous primitive outcomes. -/
theorem scalarProgram_capped_success (hL : ∀ a, IsPure (letter a))
    (depth : ℕ) (node : Fin L) (budget : ℕ) (hb : 0 < budget)
    (hcap : 48 * scalarOptimizerCoefficient * (16 : ℝ) ^ depth ≤ budget)
    (x : Fin L → S) :
    ((scalarProgram hL depth node).run budget).cost x ≤ budget ∧
      5 / 6 ≤ ((scalarProgram hL depth node).run budget).prob x
        (some (scalarTop hL depth node x)) := by
  have hs := ProgramOptimizer.capped_success_256 (scalarCrossCall hL)
    (scalarTestCall hL) (scalarCross hL) stockChild (scalarLeaf hL)
    (fun d h => nativeCapCoefficient thresholdConstant * ((h : ℝ) + 1) * (16 : ℝ) ^ d)
    (fun _ h => callError h) scalarOptimizerCoefficient_nonneg x
    (scalarTestCall_cap hL) ?_ (fun d h node v => scalarTestCall_error hL d h node v x)
    ?_ depth node budget hb hcap
  · simpa only [scalarOptimum_eq, scalarProgram] using hs
  · intro d h node
    calc
      _ ≤ nativeCapCoefficient (crossingConstant 256) * ((h : ℝ) + 1) * (16 : ℝ) ^ d +
          (nativeCapCoefficient thresholdConstant * ((h : ℝ) + 1) * (16 : ℝ) ^ d) * 256 :=
        add_le_add (scalarCrossCall_cap hL d h node) le_rfl
      _ = scalarOptimizerCoefficient * ((h : ℝ) + 1) * (16 : ℝ) ^ d := by
        unfold scalarOptimizerCoefficient
        ring
      _ ≤ scalarOptimizerCoefficient * ((h : ℝ) + 1) * (16 : ℝ) ^ (d + 1) := by
        apply mul_le_mul_of_nonneg_left
        · exact pow_le_pow_right₀ (by norm_num) (by omega)
        · exact mul_nonneg scalarOptimizerCoefficient_nonneg (by positivity)
  · intro d h node
    exact (add_le_add (scalarCrossCall_error hL d h node x) le_rfl).trans
      (by simpa [mul_comm] using local_error_schedule h)

/-- A positive integer cap for the complete recursion tree. -/
noncomputable def scalarBudget (D : ℕ) : ℕ :=
  ⌈48 * scalarOptimizerCoefficient * (16 : ℝ) ^ D⌉₊ + 1

/-- The integer cap is positive even for the singleton root. -/
theorem scalarBudget_pos (D : ℕ) : 0 < scalarBudget D := by
  unfold scalarBudget
  omega

/-- Rounding the budget upwards preserves the native capped success condition. -/
theorem scalarBudget_ge (D : ℕ) :
    48 * scalarOptimizerCoefficient * (16 : ℝ) ^ D ≤ scalarBudget D := by
  have h := Nat.le_ceil (48 * scalarOptimizerCoefficient * (16 : ℝ) ^ D)
  unfold scalarBudget
  push_cast
  linarith

/-- The attained integer cap is at most an absolute constant times the literal
square root of the word length, without a logarithmic or precision factor. -/
theorem scalarBudget_le (D : ℕ) :
    (scalarBudget D : ℝ) ≤ (48 * scalarOptimizerCoefficient + 2) *
      Real.sqrt (256 ^ D : ℕ) := by
  rw [sqrt_stockLength]
  have ha := scalarOptimizerCoefficient_nonneg
  have hs : (1 : ℝ) ≤ 16 ^ D := one_le_pow₀ (by norm_num)
  have hc := Nat.ceil_lt_add_one
    (show 0 ≤ 48 * scalarOptimizerCoefficient * (16 : ℝ) ^ D by positivity)
  unfold scalarBudget
  push_cast
  nlinarith

/-- Complete power-length original-oracle preparation with exact tropical
output and an attained honest square-root cap. Its only premise is purity of
the finite input alphabet; no decision or optimization oracle is assumed. -/
theorem power_preparation (hL : ∀ a, IsPure (letter a)) (D : ℕ) :
    ∃ A : Preparation (Fin (256 ^ D)) S (Option (ScalarEntry letter hL)),
      (∀ x, A.cost x ≤ scalarBudget D) ∧
      (∀ x, 5 / 6 ≤ A.prob x (some (encodeTop hL id x))) ∧
      (scalarBudget D : ℝ) ≤ (48 * scalarOptimizerCoefficient + 2) *
        Real.sqrt (256 ^ D : ℕ) := by
  refine ⟨(scalarProgram hL D 0).run (scalarBudget D), ?_, ?_, scalarBudget_le D⟩
  · intro x
    exact (scalarProgram_capped_success hL D 0 (scalarBudget D)
      (scalarBudget_pos D) (scalarBudget_ge D) x).1
  · intro x
    have h := (scalarProgram_capped_success hL D 0 (scalarBudget D)
      (scalarBudget_pos D) (scalarBudget_ge D) x).2
    have he : scalarTop hL D (0 : Fin (256 ^ D)) x = encodeTop hL id x := by
      apply Subtype.ext
      exact treeTop_root letter D x
    rwa [he] at h

end MonoidProduct.Tropical.WidthFourScalar
