import MonoidProduct.Stock.ChanOptimizer
import MonoidProduct.Stock.ChanRecurrence

/-!
# Strict-record charging for the actual ideal child scan

The incumbent may start above all child values, and equal optima are never
counted as calls. The scan's recursive-call count is bounded pointwise by the
proved strict-record statistic for the sampled permutation.
-/

namespace MonoidProduct.Stock.Chan

open QuantumQueryComplexity
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {ι N A : Type} [Fintype ι] [DecidableEq ι] [LinearOrder A]

/-- Number of recursive calls in an error-free threshold scan, as a real charge. -/
def scanCalls (value : N → A) : List N → A → ℝ
  | [], _ => 0
  | node :: rest, v => if v < value node then 1 + scanCalls value rest (value node)
      else scanCalls value rest v

/-- Scan call counts are nonnegative. -/
theorem scanCalls_nonneg (value : N → A) (xs : List N) (v : A) : 0 ≤ scanCalls value xs v := by
  induction xs generalizing v with
  | nil => rfl
  | cons node rest ih =>
      unfold scanCalls
      split_ifs
      · exact add_nonneg zero_le_one (ih _)
      · exact ih _

/-- Replacing child identifiers by their physical subproblem names preserves
the exact threshold-driven recursive-call count. -/
theorem scanCalls_map (value : N → A) (child : ι → N) (xs : List ι) (v : A) :
    scanCalls value (xs.map child) v = scanCalls (fun i => value (child i)) xs v := by
  induction xs generalizing v with
  | nil => rfl
  | cons i rest ih => simp [scanCalls, ih]

/-- If the current incumbent dominates every already processed child, the
remaining recursive calls are bounded by the global strict-record indicators. -/
theorem scanCalls_le_records (value : ι → A) (e : Order ι) (xs : List ι) (v : A)
    (hs : xs.Pairwise (fun i j => e i < e j))
    (hp : ∀ i, i ∉ xs → value i ≤ v) :
    scanCalls value xs v ≤ (xs.map (fun i => if isRecord e value i then (1 : ℝ) else 0)).sum := by
  induction xs generalizing v with
  | nil => simp [scanCalls]
  | cons node rest ih =>
      obtain ⟨hn, hr⟩ := List.pairwise_cons.mp hs
      have hprior (i : ι) (hi : e i < e node) : value i ≤ v := by
        apply hp i
        intro hm
        rcases List.mem_cons.mp hm with he | hm
        · subst i
          exact (lt_irrefl _ hi)
        · exact (not_lt_of_gt (hn i hm)) hi
      by_cases h : v < value node
      · have hrec : isRecord e value node = true :=
          (isRecord_eq_true_iff value e node).mpr (fun i hi => (hprior i hi).trans_lt h)
        have hp' : ∀ i, i ∉ rest → value i ≤ value node := by
          intro i hi
          by_cases he : i = node
          · simpa [he]
          · exact (hp i (by simpa [he] using hi)).trans h.le
        simpa [scanCalls, h, hrec] using add_le_add_left (ih (value node) hr hp') 1
      · have hp' : ∀ i, i ∉ rest → value i ≤ v := by
          intro i hi
          by_cases he : i = node
          · simpa [he] using le_of_not_gt h
          · exact hp i (by simpa [he] using hi)
        simp only [scanCalls, ite_eq_right h, List.map_cons, List.sum_cons]
        calc
          _ ≤ (rest.map (fun i => if isRecord e value i then (1 : ℝ) else 0)).sum := ih v hr hp'
          _ ≤ _ := le_add_of_nonneg_left (by split_ifs <;> norm_num)

/-- For every sampled order, the actual ideal scan calls only strict records.
An arbitrary starting incumbent can only reduce the charge. -/
theorem scanCalls_order_le (value : ι → A) (e : Order ι) (v : A) :
    scanCalls value (List.ofFn e.symm) v ≤ recordCharge value (fun _ => 1) e := by
  have hs : (List.ofFn e.symm).Pairwise (fun i j => e i < e j) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    simpa using hij
  have hp : ∀ i : ι, i ∉ List.ofFn e.symm → value i ≤ v := by
    intro i hi
    exact False.elim (hi (List.mem_ofFn.mpr ⟨e i, by simp⟩))
  have h := scanCalls_le_records value e (List.ofFn e.symm) v hs hp
  simpa [List.map_ofFn, List.sum_ofFn, Function.comp_def, recordCharge] using h

/-- The expected number of actual ideal recursive calls is bounded by `H_b`,
for every starting incumbent. This is the Chan strict-record step, including ties. -/
theorem expected_scanCalls_le (value : ι → A) (v : A) :
    expectedCost orderWeight (fun e : Order ι => scanCalls value (List.ofFn e.symm) v)
      ≤ branchingHarmonic (Fintype.card ι) := by
  calc
    _ ≤ expectedCost orderWeight (recordCharge value (fun _ => 1)) :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
        (scanCalls_order_le value e v) (orderWeight_nonneg e)
    _ ≤ branchingHarmonic (Fintype.card ι) := expected_recordCalls_le value

end MonoidProduct.Stock.Chan
