/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.MinimalCollect

/-!
# The repeated first-interval search

`square-root-products-and-optimization.tex`, proof of `jt:bounded-count`: at most `k` calls of the
constructed first-minimal-interval finder (`findFirst`), each on the suffix starting just after
the last start found.

* `collect F depth k lo`: the preparation; it computes `collectSpec letter x k lo`
  (`collect_correct`, error at most `k · 5 (1/8)^(depth+3)`), with expected cost at most
  `k · 33 C (depth + 16) √n` on every input (`collect_cost`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.QuotientSearch

open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

variable {S Q : Type} [Fintype S] [DecidableEq S]
  [MonoidWithZero Q] [Fintype Q] [DecidableEq Q] [Nontrivial Q]
  {letter : S → Q}

/-- Relabelling a preparation does not lower the probability of the image of a label. -/
private theorem prob_le_relabel_prob {I O R : Type} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Preparation I S O) (f : O → R) (x : I → S) (o : O) :
    P.prob x o ≤ (P.relabel f).prob x (f o) := by
  rw [relabel_prob]
  simpa using Finset.single_le_sum
    (fun a (_ : a ∈ Finset.univ) => show 0 ≤ if f a = f o then P.prob x a else 0 by
      split_ifs
      · exact P.prob_nonneg x a
      · exact le_rfl) (Finset.mem_univ o)

/-- At most `k` first-interval searches, each restarted just after the last start found. -/
noncomputable def collect (F : BlockFamily letter) {n : ℕ} (depth : ℕ) :
    ℕ → ℕ → Preparation (Fin n) S (Option (Finset (BoundaryPair n)))
  | 0, _ => Preparation.pure none
  | k + 1, lo =>
    (findFirst F ⟨lo, n⟩ le_rfl depth).bind fun r =>
      match r with
      | none => Preparation.pure (some ∅)
      | some e => (collect F depth k (e.1.val + 1)).relabel (Option.map (insert e))

/-- **The repeated search computes its exact specification**, with error at most
`k · 5 (1/8)^(depth+3)`. -/
theorem collect_correct (F : BlockFamily letter) {n : ℕ} (depth k lo : ℕ) (x : Fin n → S) :
    1 - k * (5 * (1 / 8 : ℝ) ^ (depth + 3)) ≤
      (collect F depth k lo).prob x (collectSpec letter x k lo) := by
  induction k generalizing lo with
  | zero =>
    simp [collect, collectSpec, pure_prob]
  | succ k ih =>
    have hε : (0 : ℝ) ≤ k * (5 * (1 / 8 : ℝ) ^ (depth + 3)) := by positivity
    have hP := findFirst_correct F ⟨lo, n⟩ le_rfl depth x
    rw [collect, collectSpec]
    cases hs : firstSpec (letter := letter) ⟨lo, n⟩ le_rfl x with
    | none =>
      rw [hs] at hP
      have h := bind_correct_of_label _ (fun r => match r with
          | none => Preparation.pure (some ∅)
          | some e => (collect F depth k (e.1.val + 1)).relabel (Option.map (insert e)))
        x none (some ∅) le_rfl hP (by simp [pure_prob])
      simp only at h ⊢
      push_cast
      linarith
    | some e =>
      rw [hs] at hP
      have hQ : 1 - k * (5 * (1 / 8 : ℝ) ^ (depth + 3)) ≤
          ((collect F depth k (e.1.val + 1)).relabel (Option.map (insert e))).prob x
            ((collectSpec letter x k (e.1.val + 1)).map (insert e)) :=
        (ih (e.1.val + 1)).trans (prob_le_relabel_prob _ _ x _)
      have h := bind_correct_of_label _ (fun r => match r with
          | none => Preparation.pure (some ∅)
          | some e => (collect F depth k (e.1.val + 1)).relabel (Option.map (insert e)))
        x (some e) _ hε hP hQ
      simp only at h ⊢
      push_cast
      linarith

/-- The expected cost of the repeated search on every input. -/
theorem collect_cost (F : BlockFamily letter) {n : ℕ} (depth k lo : ℕ) (x : Fin n → S) :
    (collect F depth k lo).cost x ≤ k * (33 * F.coefficient * (depth + 16) * Real.sqrt n) := by
  have hC := F.nonneg
  induction k generalizing lo with
  | zero =>
    simp only [collect, CharP.cast_eq_zero, zero_mul]
    exact le_rfl
  | succ k ih =>
    rw [collect]
    have hP := findFirst_cost F ⟨lo, n⟩ le_rfl depth x
    have hsq : Real.sqrt ((Window.length ⟨lo, n⟩ : ℕ) : ℝ) ≤ Real.sqrt n :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n lo)
    have hP' : (findFirst F ⟨lo, n⟩ le_rfl depth).cost x ≤
        33 * F.coefficient * (depth + 16) * Real.sqrt n :=
      hP.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    have hk : (0 : ℝ) ≤ k * (33 * F.coefficient * (depth + 16) * Real.sqrt n) := by positivity
    have h := bind_cost_le _ (fun r => match r with
        | none => Preparation.pure (some ∅)
        | some e => (collect F depth k (e.1.val + 1)).relabel (Option.map (insert e)))
      x hP' (D := k * (33 * F.coefficient * (depth + 16) * Real.sqrt n)) (by
        intro r
        cases r with
        | none => exact hk
        | some e => exact ih (e.1.val + 1))
    push_cast
    linarith

end MonoidProduct.Jones.QuotientSearch
