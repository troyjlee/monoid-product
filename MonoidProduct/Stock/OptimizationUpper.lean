import MonoidProduct.Stock.OptimizationStrict
import MonoidProduct.Stock.PreparationOutput

/-!
# Uniform square-root native stock optimization from colored inversion

This endpoint constructs the honest-capped native-call preparation, verifies its
exact canonical value-plus-pair labels, purifies, and extracts an actual native
quantum algorithm. The only remaining hypothesis is the separate uniform
colored-inversion decision theorem. There is no Chan or optimizer hypothesis.
-/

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

/-- Uniform coefficient for the complete strict stock preparation. -/
noncomputable def strictPreparationCoefficient (C : ℝ) : ℝ :=
  768*optimizerCapCoefficient C+2+1544*uniformExtractionConstant

/-- Uniform coefficient for the exact canonical-output dual after purification. -/
noncomputable def stockDualConstant (C : ℝ) : ℝ :=
  3*(2*strictPreparationCoefficient C+(784+32*C))

/-- Uniform physical-query coefficient after literal native algorithm extraction. -/
noncomputable def stockQueryConstant (C : ℝ) : ℝ :=
  uniformExtractionConstant*(1+stockDualConstant C)

/-- Preparation coefficient is nonnegative. -/
theorem strictPreparationCoefficient_nonneg {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ strictPreparationCoefficient C := by
  unfold strictPreparationCoefficient
  have h := optimizerCapCoefficient_nonneg hC
  unfold uniformExtractionConstant
  positivity

/-- The canonical-output dual coefficient is nonnegative. -/
theorem stockDualConstant_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ stockDualConstant C := by
  unfold stockDualConstant
  have h := strictPreparationCoefficient_nonneg hC
  positivity

/-- Strict preparation's complete physical cost is bounded uniformly by `√n`. -/
theorem strict_preparation_cost_le {C : ℝ} (hC : 0 ≤ C) :
    (stockBudget C (n+2) : ℝ)+8*uniformExtractionConstant*(1+192*Real.sqrt (n+1)) ≤
      strictPreparationCoefficient C*Real.sqrt (n+2) := by
  have hb := stockBudget_le hC (show 2 ≤ n+2 by omega)
  have hs : Real.sqrt (n+1) ≤ Real.sqrt (n+2) := Real.sqrt_le_sqrt (by norm_num)
  have hs1 : (1:ℝ) ≤ Real.sqrt (n+2) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    norm_num <;> linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hu : 0 ≤ uniformExtractionConstant := by unfold uniformExtractionConstant; positivity
  unfold strictPreparationCoefficient
  push_cast at hb
  nlinarith [mul_le_mul_of_nonneg_left hs hu,mul_le_mul_of_nonneg_left hs1 hu]

/-- The exact per-label validity dual also has a uniform square-root cost. -/
theorem stockValidityCost_le {C : ℝ} (hC : 0 ≤ C) :
    stockValidityCost C (n+2) ≤ (784+32*C)*Real.sqrt (n+2) := by
  have hs1 : (1:ℝ) ≤ Real.sqrt (n+2) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    norm_num <;> linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hs : Real.sqrt (2*(n+2)) ≤ 2*Real.sqrt (n+2) := by
    rw [Real.sqrt_mul (by norm_num)]
    have h2 : Real.sqrt 2 ≤ (2:ℝ) := by apply (Real.sqrt_le_left (by norm_num)).2; norm_num
    exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
  unfold stockValidityCost
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hs hC]

/-- Full exact-output dual for strict stock profit and its canonical attaining
pair. Its only conditional premise is the finite-alphabet CIP `C√n` theorem;
the actual optimizer, errors, strict-record expectations, cap, authentic labels,
and output separation have all been constructed and proved. -/
theorem canonicalStock_hasDual_of_cip (value : Fin (n+2) → S → P) {C : ℝ}
    (hC : 0 ≤ C) (hcip : FiniteCIPBound C) :
    HasDual (fun x => canonicalOutput (fun i => value i (x i)))
      (stockDualConstant C*Real.sqrt (n+2)) := by
  classical
  letI : Fintype (StrictLabel value) := Fintype.ofFinite _
  obtain ⟨A,hcost,hsuccess⟩ := strict_stock_preparation value hC hcip
  let valid : StrictLabel value → (Fin (n+2) → S) → Bool := fun p =>
    scoreValid value (strictCandidate value p)
  have hgood (x : Fin (n+2) → S) : valid (strictCorrectLabel value x) x = true := by
    exact (scoreValid_iff value _ x).mpr (strictCorrectLabel_score value x)
  have hmass (x : Fin (n+2) → S) :
      (2/3:ℝ) ≤ ∑ p, if valid p x=true then A.prob x p else 0 := by
    calc
      _ ≤ A.prob x (strictCorrectLabel value x) := hsuccess x
      _ ≤ _ := by
        have h := Finset.single_le_sum (s:=Finset.univ)
          (f:=fun p => if valid p x=true then A.prob x p else 0)
          (fun p _ => by split_ifs; exact A.prob_nonneg x p; exact le_rfl) (Finset.mem_univ (strictCorrectLabel value x))
        simpa only [hgood,ite_true] using h
  have h := PreparationOutput.hasDual_of_valid_preparation_arbitrary A
    (fun x => canonicalOutput (fun i => value i (x i))) valid
    (fun _ => stockValidityCost C (n+2)) (δ:=2/3)
    (c:=(3/2)*(2*strictPreparationCoefficient C+(784+32*C))*Real.sqrt (n+2))
    (by norm_num) hmass
    (fun p => scoreValid_hasDual value (strictCandidate value p) hC hcip)
    (fun p x y hx hy => scoreValid_separates value (strictCandidate value p) x y hx hy) ?_
  · convert h using 1
    unfold stockDualConstant
    ring
  · intro x
    rw [←Finset.sum_mul,sum_prob,one_mul]
    have hc := (hcost x).trans (strict_preparation_cost_le hC)
    have hv := stockValidityCost_le (n:=n) hC
    push_cast at hc hv ⊢
    nlinarith

/-- An attained physical native-query count, rather than an infimum-only bound,
for exact stock value together with its uniquely specified attaining pair. -/
theorem canonicalStock_queryCounts_of_cip (value : Fin (n+2) → S → P) {C : ℝ}
    (hC : 0 ≤ C) (hcip : FiniteCIPBound C) :
    ∃ q : ℕ, q ∈ QueryCounts (id : (Fin (n+2) → S) → Fin (n+2) → S)
      (fun x => canonicalOutput (fun i => value i (x i))) (1/16) ∧
      (q : ℝ) ≤ stockQueryConstant C*Real.sqrt (n+2) := by
  obtain ⟨K,hK,D,hD⟩ := (canonicalStock_hasDual_of_cip value hC hcip).hasDualOn
  letI := hK
  letI := Classical.decEq K
  obtain ⟨q,hq,hqcap⟩ := exists_algorithm_of_dualPairOn_uniform D hD
    (mul_nonneg (stockDualConstant_nonneg hC) (Real.sqrt_nonneg _))
  refine ⟨q,hq,hqcap.trans ?_⟩
  have hs : (1:ℝ) ≤ Real.sqrt (n+2) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    norm_num <;> linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  unfold stockQueryConstant
  have hu : 0 ≤ uniformExtractionConstant := by unfold uniformExtractionConstant; positivity
  nlinarith [mul_le_mul_of_nonneg_left hs hu]

/-- Native bounded-error stock query complexity is `O(√n)`, uniformly in the
finite input alphabet and arbitrary ordered additive price values. -/
theorem canonicalStock_qQuery_le_of_cip (value : Fin (n+2) → S → P) {C : ℝ}
    (hC : 0 ≤ C) (hcip : FiniteCIPBound C) :
    (qQuery (fun x => canonicalOutput (fun i => value i (x i))) (1/3) : ℝ) ≤
      stockQueryConstant C*Real.sqrt (n+2) := by
  obtain ⟨q,hq,hqcap⟩ := canonicalStock_queryCounts_of_cip value hC hcip
  have h : qQuery (fun x => canonicalOutput (fun i => value i (x i))) (1/3) ≤ q :=
    Nat.sInf_le (queryCounts_mono (by norm_num) hq)
  exact (by exact_mod_cast h :
    (qQuery (fun x => canonicalOutput (fun i => value i (x i))) (1/3) : ℝ) ≤ q).trans hqcap

end MonoidProduct.Stock.Optimization
