import MonoidProduct.Dyck.M2.EligibleSeparatorDefs
import MonoidProduct.Dyck.M2.EligibleEnumerationCorrectness

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Total low-count eligible-reset checking

The routine checks genuine enumerated active starts using actual physical
successor preparations. Incorrect or incomplete enumeration is accounted for
by an explicit error event, not assumed impossible.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

/-- Relabeling cannot reduce the probability of an individual original outcome. -/
theorem relabel_prob_ge {I S O R : Type} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Preparation I S O) (f : O → R) (x : I → S) (o : O) :
    P.prob x o ≤ (P.relabel f).prob x (f o) := by
  rw [relabel_prob]
  simpa using Finset.single_le_sum
    (fun a (_ : a ∈ Finset.univ) => show 0 ≤ if f a = f o then P.prob x a else 0 by
      split_ifs; exact P.prob_nonneg x a; exact le_rfl) (Finset.mem_univ o)

/-- Whether the reported separator output is a same-sign pair. -/
def EligibleLabel.isPair {n : ℕ} : EligibleLabel n → Bool
  | .pair _ _ _ => true
  | _ => false

/-- Actual reset truth at a fixed physical start, with a sentinel giving false. -/
noncomputable def resetAt {n : ℕ} (x : Fin n → LazyLetter) (i : Fin n) : Bool :=
  if h : nextCoordinate x i < n then
    (classifyEligible i ⟨nextCoordinate x i, h⟩ (x i) (x ⟨nextCoordinate x i, h⟩)).isPair
  else false

/-- Bounded-error test of a reset at a physical coordinate. -/
noncomputable def checkReset {n : ℕ} (i : Fin n) : Preparation (Fin n) LazyLetter Bool :=
  (eligibleAfterPivot i).relabel EligibleLabel.isPair

/-- Each test's expected work is at its real physical outgoing-gap scale. -/
theorem checkReset_cost {n : ℕ} (i : Fin n) (x : Fin n → LazyLetter) :
    (checkReset i).cost x ≤ 56623116 * Real.sqrt (successorDistance x i : ℝ) + 2 :=
  eligibleAfterPivot_cost i x

/-- One physical reset test has total error at most `1/6561`, including absence
of a successor. No nearest-successor oracle is supplied to the routine. -/
theorem checkReset_correct {n : ℕ} (i : Fin n) (x : Fin n → LazyLetter) :
    1 - (1 / 6561 : ℝ) ≤ (checkReset i).prob x (resetAt x i) := by
  have hs := nextCoordinate_spec x i
  by_cases hn : nextCoordinate x i < n
  · let j : Fin n := ⟨nextCoordinate x i, hn⟩
    let o := classifyEligible i j (x i) (x j)
    have hP := physicalSuccessor_correct i j x rfl
    have hQ : 1 - (0 : ℝ) ≤ (classifyPreparation i j).prob x o := by
      simp [classifyPreparation_prob, o]
    have h := bind_correct_of_label (physicalSuccessor i)
      (fun a => match a with | none => Preparation.pure .fail | some j => classifyPreparation i j)
      x (some j) o (by norm_num : (0 : ℝ) ≤ 0) hP hQ
    have hr := relabel_prob_ge (eligibleAfterPivot i) EligibleLabel.isPair x o
    have he : resetAt x i = o.isPair := by simp [resetAt, hn, o, j]
    rw [he]
    change _ ≤ ((eligibleAfterPivot i).relabel EligibleLabel.isPair).prob x o.isPair
    simp only [sub_zero] at h
    exact h.trans hr
  · have he : nextCoordinate x i = n := by omega
    have hP : 1 - (0 : ℝ) ≤ (physicalSuccessor i).prob x none := by
      rw [physicalSuccessor_empty i x he]; norm_num
    have hQ : 1 - (0 : ℝ) ≤ (Preparation.pure (EligibleLabel.fail (n := n))).prob x .fail := by
      simp [pure_prob]
    have h := bind_correct_of_label (physicalSuccessor i)
      (fun a => match a with | none => Preparation.pure .fail | some j => classifyPreparation i j)
      x none .fail (by norm_num : (0 : ℝ) ≤ 0) hP hQ
    have hr := relabel_prob_ge (eligibleAfterPivot i) EligibleLabel.isPair x .fail
    have heq : resetAt x i = false := by simp [resetAt, hn]
    rw [heq]
    change _ ≤ ((eligibleAfterPivot i).relabel EligibleLabel.isPair).prob x false
    change (eligibleAfterPivot i).prob x .fail ≤
      ((eligibleAfterPivot i).relabel EligibleLabel.isPair).prob x false at hr
    change 1 - (0 : ℝ) - 0 ≤ (eligibleAfterPivot i).prob x .fail at h
    linarith

/-- OR of the actual reset truth at each coordinate in a finite list. -/
noncomputable def listResetTruth {n : ℕ} (x : Fin n → LazyLetter) (xs : List (Fin n)) : Bool :=
  xs.any (resetAt x)

/-- A finite list of physical reset tests, retaining all independent work. -/
noncomputable def checkResetList {n : ℕ} : List (Fin n) → Preparation (Fin n) LazyLetter Bool
  | [] => Preparation.pure false
  | i :: xs => (checkReset i).bind fun b => (checkResetList xs).relabel (fun c => b || c)

/-- Explicit summable error accounting over the bounded list. -/
theorem checkResetList_correct {n : ℕ} (xs : List (Fin n)) (x : Fin n → LazyLetter) :
    1 - (xs.length : ℝ) / 6561 ≤ (checkResetList xs).prob x (listResetTruth x xs) := by
  induction xs with
  | nil => simp [checkResetList, listResetTruth, pure_prob]
  | cons i xs ih =>
    have hQ := ih.trans (relabel_prob_ge (checkResetList xs) (fun c => resetAt x i || c)
      x (listResetTruth x xs))
    have h := bind_correct_of_label (checkReset i)
      (fun b => (checkResetList xs).relabel (fun c => b || c)) x (resetAt x i)
      (resetAt x i || listResetTruth x xs) (by positivity : (0 : ℝ) ≤ xs.length / 6561)
      (checkReset_correct i x) hQ
    simp only [checkResetList, listResetTruth, List.any_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_div, sub_add_eq_sub_sub] at h ⊢
    linarith

/-- All list checks are charged, including work after previous errors. -/
theorem checkResetList_cost {n : ℕ} (xs : List (Fin n)) (x : Fin n → LazyLetter) :
    (checkResetList xs).cost x ≤
      (xs.map (fun i => 56623116 * Real.sqrt (successorDistance x i : ℝ) + 2)).sum := by
  induction xs with
  | nil => simp [checkResetList, Preparation.pure]
  | cons i xs ih =>
    have h := bind_cost_le (checkReset i)
      (fun b => (checkResetList xs).relabel (fun c => b || c)) x
      (checkReset_cost i x) (fun _ => ih)
    simpa only [checkResetList, List.map_cons, List.sum_cons] using h

end MonoidProduct.M2
