/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.QuotientLastFinder
import MonoidProduct.Jones.QuotientProductRecovery
import MonoidProduct.Dyck.M2.InputwiseExactification

/-!
# Exact duals from the physical quotient preparations

The bounded-error verifiers already constructed here satisfy the inputwise
Boolean exactification theorem. Their exact validity factors are conclusions,
not oracle assumptions. Canonical finder outputs also admit exact equality
checks and exact-output duals by relabeling their actual measured outcomes.
-/

namespace MonoidProduct.Jones.QuotientSearch
open Matrix QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.Stock.PreparationOutput
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {I S O R : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R]

/-- Classical relabeling can only increase the probability of the image of
a specified output; this does not assume injectivity of the label map. -/
theorem relabel_prob_ge (P : Preparation I S O) (f : O → R) (x : I → S) (o : O) :
    P.prob x o ≤ (P.relabel f).prob x (f o) := by
  rw [relabel_prob]
  have h := Finset.single_le_sum
    (s := (Finset.univ : Finset O)) (a := o)
    (f := fun p => if f p = f o then P.prob x p else 0)
    (fun p _ => by split_ifs <;> first | exact P.prob_nonneg x p | exact le_rfl)
    (Finset.mem_univ o)
  simpa only [ite_true] using h

/-- Total equality test for a proposed value of an exact semantic output. -/
def outputValid (f : (I → S) → O) (o : O) (x : I → S) : Bool := decide (f x = o)

/-- A sufficiently accurate finite preparation supplies exact Boolean duals
for equality to every proposed output. The verifier is just its measured
output relabeled by equality, not an additional oracle hypothesis. -/
theorem outputValid_hasDual (P : Preparation I S O) (f : (I → S) → O)
    (hs : ∀ x, (15 / 16 : ℝ) ≤ P.prob x (f x)) {c : ℝ}
    (hc : ∀ x, P.cost x ≤ c) (o : O) : HasDual (outputValid f o) (8 * c) := by
  apply MonoidProduct.M2.hasDual_of_booleanPreparation
    (P.relabel (fun r => decide (r = o))) (outputValid f o)
  · intro x
    exact (hs x).trans (relabel_prob_ge P (fun r => decide (r = o)) x (f x))
  · exact hc

/-- Exact-output dual extraction from a uniformly accurate physical preparation.
Only its proved measured success and expected-cost cap are used. -/
theorem hasDual_of_accuratePreparation (P : Preparation I S O) (f : (I → S) → O)
    (hs : ∀ x, (15 / 16 : ℝ) ≤ P.prob x (f x)) {c : ℝ}
    (hc : ∀ x, P.cost x ≤ c) : HasDual f (40 * c) := by
  let valid := outputValid f
  let budget : O → ℝ := fun _ => 8 * c
  have hsuccess (x : I → S) : (1 / 2 : ℝ) ≤
      ∑ o, if valid o x = true then P.prob x o else 0 := by
    simp only [valid, outputValid, decide_eq_true_eq]
    rw [Finset.sum_eq_single (f x)]
    · simp only [ite_true]
      exact (by norm_num : (1 / 2 : ℝ) ≤ 15 / 16).trans (hs x)
    · intro o _ ho
      simp [Ne.symm ho]
    · simp
  have hbudget (x : I → S) :
      (2 * P.cost x + ∑ o, P.prob x o * budget o) / (1 / 2 : ℝ) ≤ 20 * c := by
    simp only [budget, ← Finset.sum_mul, P.sum_prob, one_mul]
    have h := hc x
    linarith
  have h := hasDual_of_valid_preparation P f valid budget (by norm_num) hsuccess
    (outputValid_hasDual P f hs hc)
    (fun o x y hx hy => (of_decide_eq_true hx).trans (of_decide_eq_true hy).symm)
    hbudget
  convert h using 1
  ring

variable {Q M : Type} [MonoidWithZero Q] [Fintype Q] [DecidableEq Q] [Nontrivial Q]
  [Monoid M] [Fintype M] [DecidableEq M] {letter : S → Q}

/-- Exact inputwise minimality factors, with load charged to the actual
expected cost of the depth-one three-product verifier on that same input. -/
theorem minimalValid_gram (F : BlockFamily letter) {n : ℕ} (a b : Fin (n + 1)) :
    ∃ G : Matrix (GramIdxOn (Fin n → S) (Fin n)) (GramIdxOn (Fin n → S) (Fin n)) ℝ,
      G.PosSemidef ∧ gramROn id G = dualTargetOn (minimalValid (letter := letter) a b) ∧
      ∀ side x, gramCostOn G side x ≤ 8 * (checkMinimal F a b 1).cost x := by
  apply MonoidProduct.M2.exists_inputwiseBooleanGram
  intro x
  have h := checkMinimal_correct F a b 1 x
  norm_num at h ⊢
  linarith

/-- Total exact minimality dual at literal physical root-span cost. -/
theorem minimalValid_hasDual (F : BlockFamily letter) {n : ℕ} (a b : Fin (n + 1)) :
    HasDual (minimalValid (letter := letter) a b)
      (48 * F.coefficient * Real.sqrt ((b.val - a.val : ℕ) : ℝ)) := by
  have h := MonoidProduct.M2.hasDual_of_booleanPreparation (checkMinimal F a b 1)
    (minimalValid (letter := letter) a b)
    (fun x => by have h := checkMinimal_correct F a b 1 x; norm_num at h ⊢; linarith)
    (fun x => checkMinimal_cost F a b 1 x)
  convert h using 1
  norm_num
  ring

/-- Exact inputwise factors for arbitrary proposed minimal hull/value labels.
Correctness is total, not conditional on the proposed label being valid. -/
theorem productLabelValid_gram (φ : M →* Q) (L : NonzeroLift φ) (read : S → M)
    (F : BlockFamily (φ ∘ read)) {n : ℕ} (a b : Fin (n + 1)) (v : M) :
    ∃ G : Matrix (GramIdxOn (Fin n → S) (Fin n)) (GramIdxOn (Fin n → S) (Fin n)) ℝ,
      G.PosSemidef ∧ gramROn id G = dualTargetOn (productLabelValid φ read a b v) ∧
      ∀ side x, gramCostOn G side x ≤ 8 * (checkProductLabel φ L read F a b v 1).cost x := by
  apply MonoidProduct.M2.exists_inputwiseBooleanGram
  intro x
  have h := checkProductLabel_correct φ L read F a b v 1 x
  norm_num at h ⊢
  exact h

/-- Exact total labeled-hull validity dual, obtained from the actual verifier
at depth one. The endpoint read is included in the literal span coefficient. -/
theorem productLabelValid_hasDual (φ : M →* Q) (L : NonzeroLift φ) (read : S → M)
    (F : BlockFamily (φ ∘ read)) {n : ℕ} (a b : Fin (n + 1)) (v : M) :
    HasDual (productLabelValid φ read a b v)
      ((64 * F.coefficient + 8) * Real.sqrt ((b.val - a.val : ℕ) : ℝ)) := by
  have h := MonoidProduct.M2.hasDual_of_booleanPreparation
    (checkProductLabel φ L read F a b v 1) (productLabelValid φ read a b v)
    (fun x => by
      have h := checkProductLabel_correct φ L read F a b v 1 x
      norm_num at h ⊢
      exact h)
    (fun x => checkProductLabel_cost_root φ L read F a b v 1 x)
  convert h using 1
  norm_num
  ring

/-- Exact total equality verification for a canonical first-hull output,
including NONE and malformed proposed boundaries. -/
theorem firstSpec_valid_hasDual (F : BlockFamily letter) {n : ℕ} (J : Window)
    (hhi : J.hi ≤ n) (o : Option (BoundaryPair n)) :
    HasDual (outputValid (firstSpec (letter := letter) J hhi) o)
      (4224 * F.coefficient * Real.sqrt (J.length : ℝ)) := by
  have h := outputValid_hasDual (findFirst F J hhi 0) (firstSpec (letter := letter) J hhi)
    (fun x => by have h := findFirst_correct F J hhi 0 x; norm_num at h ⊢; linarith)
    (fun x => findFirst_cost F J hhi 0 x) o
  convert h using 1
  norm_num
  ring

/-- Exact total equality verification for a canonical last-hull output. -/
theorem lastSpec_valid_hasDual (F : BlockFamily letter) {n : ℕ} (J : Window)
    (hhi : J.hi ≤ n) (o : Option (BoundaryPair n)) :
    HasDual (outputValid (lastSpec (letter := letter) J hhi) o)
      (4224 * F.coefficient * Real.sqrt (J.length : ℝ)) := by
  have h := outputValid_hasDual (findLast F J hhi 0) (lastSpec (letter := letter) J hhi)
    (fun x => by have h := findLast_correct F J hhi 0 x; norm_num at h ⊢; linarith)
    (fun x => findLast_cost F J hhi 0 x) o
  convert h using 1
  norm_num
  ring

/-- The canonical first minimal interval has an exact-output root-span dual,
conditional only on the explicit lower quotient product preparation. -/
theorem firstSpec_hasDual (F : BlockFamily letter) {n : ℕ} (J : Window) (hhi : J.hi ≤ n) :
    HasDual (firstSpec (letter := letter) J hhi)
      (21120 * F.coefficient * Real.sqrt (J.length : ℝ)) := by
  have h := hasDual_of_accuratePreparation (findFirst F J hhi 0)
    (firstSpec (letter := letter) J hhi)
    (fun x => by have h := findFirst_correct F J hhi 0 x; norm_num at h ⊢; linarith)
    (fun x => findFirst_cost F J hhi 0 x)
  convert h using 1
  norm_num
  ring

/-- The same exact-output root-span dual for the canonical last minimal interval. -/
theorem lastSpec_hasDual (F : BlockFamily letter) {n : ℕ} (J : Window) (hhi : J.hi ≤ n) :
    HasDual (lastSpec (letter := letter) J hhi)
      (21120 * F.coefficient * Real.sqrt (J.length : ℝ)) := by
  have h := hasDual_of_accuratePreparation (findLast F J hhi 0) (lastSpec (letter := letter) J hhi)
    (fun x => by have h := findLast_correct F J hhi 0 x; norm_num at h ⊢; linarith)
    (fun x => findLast_cost F J hhi 0 x)
  convert h using 1
  norm_num
  ring

end MonoidProduct.Jones.QuotientSearch
