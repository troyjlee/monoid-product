import MonoidProduct.Infix.SeparatorPreparation
import MonoidProduct.Infix.CappedQueryAdaptive
import QuantumQueryComplexity.Quantum.UniformHasDual

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# A concrete low-count quantum preparation

Uniform extraction is applied to the already proved bounded-change dual. The
physical algorithm outputs a scan state; classical relabeling ensures that
erroneous low-count runs cannot introduce recursive SPLIT labels.
-/
namespace MonoidProduct.Infix
open QuantumQueryComplexity CappedQueryStopped

/-- A total dual gives a finite native preparation with its actual bounded-error
output law. This is the established cardinality-free extraction theorem. -/
theorem exists_preparation_of_hasDual {n : ℕ} {O : Type} [Fintype O]
    [DecidableEq O] [Nonempty O] {f : Word n → O} {c : ℝ}
    (hc : 0 ≤ c) (h : HasDual f c) :
    ∃ P : Preparation (Fin n) (Fin 3) O,
      (∀ x, P.cost x ≤ 8192 * (1 + c)) ∧
      ∀ x, 1 - (1 / 16 : ℝ) ≤ P.prob x (f x) := by
  classical
  obtain ⟨K, hK, D, hD⟩ := h.hasDualOn
  let := hK
  obtain ⟨q, hq, hcost⟩ := exists_algorithm_of_dualPairOn_uniform D hD hc
  obtain ⟨W, hW, hdW, A, hA⟩ := hq
  let := hW
  let := hdW
  refine ⟨Preparation.ofQAlg A q, ?_, ?_⟩
  · intro x
    exact hcost
  · intro x
    rw [Preparation.ofQAlg_prob]
    exact hA x

/-- An actual bounded-error preparation of the low-count scan's exact state. -/
theorem exists_lowRaw {n M : ℕ} (hM : 0 < M) :
    ∃ P : Preparation (Fin n) (Fin 3) (LowState n M),
      (∀ x, P.cost x ≤ 8192 * (1 + 8 * Real.sqrt ((n : ℝ) * (2 * M : ℕ)))) ∧
      ∀ x, 1 - (1 / 16 : ℝ) ≤
        P.prob x (scanState (lowInitial n hM) lowStep x n) := by
  let : Nonempty (LowState n M) := ⟨.overflow⟩
  apply exists_preparation_of_hasDual (by positivity)
  simpa only [id_eq, Nat.cast_mul, Nat.cast_ofNat] using
    hasDual_scan (q₀ := lowInitial n hM) (δ := lowStep) id (low_changeCount hM)

/-- Select the concrete physical preparation supplied by dual extraction. -/
noncomputable def lowRaw {n M : ℕ} (hM : 0 < M) :
    Preparation (Fin n) (Fin 3) (LowState n M) := (exists_lowRaw hM).choose

/-- Low-count label preparation; all outputs are terminal even when erroneous. -/
noncomputable def lowPreparation {n M : ℕ} (hM : 0 < M) :
    Preparation (Fin n) (Fin 3) (SeparatorLabel n) := (lowRaw hM).relabel lowOutput

/-- Relabeling cannot decrease the probability of the image of one outcome. -/
theorem prob_le_relabel_prob {I S O R : Type} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R] (P : Preparation I S O) (f : O → R)
    (x : I → S) (o : O) : P.prob x o ≤ (P.relabel f).prob x (f o) := by
  rw [Preparation.relabel_prob]
  simpa only [ite_true] using Finset.single_le_sum
    (f := fun r => if f r = f o then P.prob x r else 0)
    (fun r _ => by split_ifs; exact P.prob_nonneg x r; exact le_rfl)
    (Finset.mem_univ o)

/-- The correct terminal label has probability at least `15/16`. -/
theorem lowPreparation_correct {n M : ℕ} (hM : 0 < M) (x : Word n) :
    1 - (1 / 16 : ℝ) ≤ (lowPreparation hM).prob x
      (lowOutput (scanState (lowInitial n hM) lowStep x n)) :=
  ((exists_lowRaw hM).choose_spec.2 x).trans (prob_le_relabel_prob _ _ x _)

/-- No execution of the low-count preparation can return a SPLIT. -/
theorem lowPreparation_no_split {n M : ℕ} (hM : 0 < M) (x : Word n) (k : Fin n) :
    (lowPreparation hM).prob x (.SPLIT k) = 0 := by
  rw [lowPreparation, Preparation.relabel_prob]
  apply Finset.sum_eq_zero
  intro s _
  have hne : lowOutput s ≠ .SPLIT k := by
    intro he
    have ht := lowOutput_terminal s
    rw [he] at ht
    exact ht
  simp only [hne, ite_false]

/-- An explicit length-independent multiplier for the low-count square-root cap. -/
noncomputable def lowConstant (M : ℕ) : ℝ := 8192 * (1 + 8 * Real.sqrt (2 * M : ℕ))

/-- The concrete low-count preparation has an actual square-root cost bound. -/
theorem lowPreparation_cost {n M : ℕ} (hn : 0 < n) (hM : 0 < M) (x : Word n) :
    (lowPreparation hM).cost x ≤ lowConstant M * Real.sqrt (n : ℝ) := by
  have h := (exists_lowRaw hM).choose_spec.1 x
  change (lowRaw hM).cost x ≤ _
  apply h.trans
  have hs : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  rw [Real.sqrt_mul (by positivity : 0 ≤ (n : ℝ))]
  dsimp [lowConstant]
  nlinarith

/-- Below the threshold, the actual low-count preparation has valid mass at
least `15/16`, not merely a correctness promise for an abstract subroutine. -/
theorem lowPreparation_small_success {n M : ℕ} (hM : 0 < M) (x : Word n)
    (hm : twoCount x < M) : 1 - (1 / 16 : ℝ) ≤ validMass M (lowPreparation hM) x := by
  let p := lowOutput (scanState (lowInitial n hM) lowStep x n)
  have hp : p.Valid M x := lowOutput_small_valid hM x hm
  apply (lowPreparation_correct hM x).trans
  unfold validMass
  simpa only [ite_eq_left hp] using Finset.single_le_sum
    (f := fun r => if r.Valid M x then (lowPreparation hM).prob x r else 0)
    (fun r _ => by split_ifs; exact (lowPreparation hM).prob_nonneg x r; exact le_rfl)
    (Finset.mem_univ p)

/-- Expectations under classical relabeling are computed on the original law. -/
theorem relabel_expectation {I S O R : Type} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R] (P : Preparation I S O) (f : O → R)
    (x : I → S) (g : R → ℝ) :
    (∑ r, (P.relabel f).prob x r * g r) = ∑ o, P.prob x o * g (f o) := by
  simp_rw [Preparation.relabel_prob, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  rw [Finset.sum_eq_single (f o)]
  · simp
  · intro r _ hne
    simp [Ne.symm hne]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Every low-count output has a validity cost bounded at the full-length scale. -/
theorem lowOutput_validityCost_le {n M : ℕ} (s : LowState n M) :
    validityCost M (lowOutput s) ≤
      (8 * Real.sqrt (2 * M : ℕ) + 16) * Real.sqrt (n : ℝ) := by
  cases s with
  | running c p =>
      simp only [lowOutput, validityCost]
      rw [Real.sqrt_mul (by positivity : 0 ≤ (n : ℝ))]
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
  | pair l r =>
      simp only [lowOutput]
      split_ifs with hlr
      · have hw : pairWidth l r ≤ n := by
          have := r.isLt
          dsimp [pairWidth]
          change l.val < r.val at hlr
          omega
        have hs := Real.sqrt_le_sqrt (show (pairWidth l r : ℝ) ≤ n by exact_mod_cast hw)
        dsimp [validityCost]
        nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sqrt_nonneg (2 * M : ℕ),
          mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (Real.sqrt_nonneg (2 * M : ℕ))]
      · dsimp [validityCost]; positivity
  | overflow => dsimp [lowOutput, validityCost]; positivity

/-- The probability-weighted low-count validity charge is also `O_M(√n)`. -/
theorem lowPreparation_validityCost {n M : ℕ} (hM : 0 < M) (x : Word n) :
    (∑ p, (lowPreparation hM).prob x p * validityCost M p) ≤
      (8 * Real.sqrt (2 * M : ℕ) + 16) * Real.sqrt (n : ℝ) := by
  rw [lowPreparation, relabel_expectation]
  have hnorm := (lowRaw hM).gram_data.2.2.1 x
  simp only [Preparation.labelKernel_diag] at hnorm
  calc
    _ ≤ ∑ s, (lowRaw hM).prob x s *
        ((8 * Real.sqrt (2 * M : ℕ) + 16) * Real.sqrt (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left (lowOutput_validityCost_le s)
        ((lowRaw hM).prob_nonneg x s)
    _ = _ := by rw [← Finset.sum_mul, hnorm, one_mul]

end MonoidProduct.Infix

