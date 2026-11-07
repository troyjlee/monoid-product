import MonoidProduct.Infix.CappedQueryAdaptive
import MonoidProduct.Infix.VerifiedSearchIndexed

/-!
# Concrete physical marked-search preparation

The actual physical-alphabet search trials produce PSD label and query kernels
with the proved input-dependent expected stopped cost. No expected-time
algorithm-to-adversary assumption is required: finite retained histories and
query factors are constructed by `Preparation.firstOf`.
-/

namespace MonoidProduct.Infix.CappedQueryVerifiedSearch

open QuantumQueryComplexity
open CappedQueryStopped
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {I S O : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O]

/-- The scalar search analysis and retained-history construction use exactly the
same operational stopped expectation. -/
theorem stoppedCost_eq (x : I → S) (ts : List (OTrial I S O)) :
    Preparation.stoppedCost x ts = VerifiedSearch.stoppedCost x ts := by
  induction ts with
  | nil => rfl
  | cons T ts ih =>
    simp only [Preparation.stoppedCost, VerifiedSearch.stoppedCost, ih]

/-- Actual physical marked-search preparation, including its complete finite history
and explicit query factors. The predicate can depend on the position and symbol. -/
noncomputable def search {n : ℕ} (hn : 0 < n) (p : Fin n → S → Bool) :
    Preparation (Fin n) S (Option (Fin n)) :=
  Preparation.firstOf (VerifiedSearch.Indexed.searchTrials hn p)

/-- Prepared search has exactly the established physical search output distribution. -/
theorem search_prob {n : ℕ} (hn : 0 < n) (p : Fin n → S → Bool)
    (x : Fin n → S) (o : Option (Fin n)) :
    (search hn p).prob x o = (VerifiedSearch.Indexed.indexedSearch hn p).pr x o :=
  Preparation.firstOf_prob _ x o

/-- The preparation cost is the actual search's stopped expected cost. -/
theorem search_cost {n : ℕ} (hn : 0 < n) (p : Fin n → S → Bool) (x : Fin n → S) :
    (search hn p).cost x =
      VerifiedSearch.stoppedCost x (VerifiedSearch.Indexed.searchTrials hn p) := by
  rw [search, Preparation.firstOf_cost, stoppedCost_eq]

/-- Fully proved physical-query preparation cost for `r` marked positions. -/
theorem search_cost_le {n : ℕ} (hn : 0 < n) (p : Fin n → S → Bool) (x : Fin n → S) :
    (search hn p).cost x ≤
      4096 * Real.sqrt ((n : ℝ) / ((markedCount (fun i => p i (x i)) : ℝ) + 1)) := by
  rw [search_cost]
  exact VerifiedSearch.Indexed.searchTrials_expected hn p x

/-- No invalid position has positive output mass in the prepared search. -/
theorem search_verified {n : ℕ} (hn : 0 < n) (p : Fin n → S → Bool)
    (x : Fin n → S) (i : Fin n) (hi : p i (x i) = false) :
    (search hn p).prob x (some i) = 0 := by
  rw [search_prob]
  exact VerifiedSearch.Indexed.indexedSearch_verified hn p x i hi

/-- The prepared search is exactly uniform on marked positions conditional on return. -/
theorem search_uniform {n : ℕ} (hn : 0 < n) (p : Fin n → S → Bool)
    (x : Fin n → S) (i : Fin n) (hi : p i (x i) = true) :
    (markedCount (fun i => p i (x i)) : ℝ) *
      (search hn p).prob x (some i) = 1 - (search hn p).prob x none := by
  simp only [search_prob]
  exact VerifiedSearch.Indexed.indexedSearch_uniform hn p x i hi

/-- The prepared search inherits the proved polynomial failure tail. -/
theorem search_failure {n : ℕ} (hn : 0 < n) (p : Fin n → S → Bool)
    (x : Fin n → S) (hr : 0 < markedCount (fun i => p i (x i))) :
    (search hn p).prob x none ≤
      1 / (6561 * ((markedCount (fun i => p i (x i)) : ℝ) + 1) ^ 2) := by
  rw [search_prob]
  exact VerifiedSearch.Indexed.indexedSearch_failure hn p x hr

/-- Concrete PSD query and label kernels, with the physical marked-search
input-dependent load bound, ready to pass to Gram purification. -/
theorem search_gram_data {n : ℕ} (hn : 0 < n) (p : Fin n → S → Bool) :
    let P := search hn p
    P.queryKernel.PosSemidef ∧ (∀ o, (P.labelKernel o).PosSemidef) ∧
    (∀ x, ∑ o, P.labelKernel o x x = 1) ∧
    (∀ x y, gramROn (fun x : Fin n → S => x) P.queryKernel x y =
      1 - ∑ o, P.labelKernel o x y) ∧
    (∀ b x, gramCostOn P.queryKernel b x ≤
      8192 * Real.sqrt ((n : ℝ) /
        ((markedCount (fun i => p i (x i)) : ℝ) + 1))) := by
  dsimp only
  obtain ⟨hG, hC, hnrm, hcon, hload⟩ := (search hn p).gram_data
  refine ⟨hG, hC, hnrm, hcon, ?_⟩
  intro b x
  have hc := search_cost_le hn p x
  have hl := hload b x
  linarith

end MonoidProduct.Infix.CappedQueryVerifiedSearch
