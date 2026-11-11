import MonoidProduct.Tropical.ContextualDeletion
set_option linter.style.header false

/-!
# Threshold, boundary and hypothesis checks for contextual deletion
-/

namespace MonoidProduct.Tropical.DeletionChecks
open Deletion

-- Diagonal entries remain present, even for coincident selected endpoints.
example {k : ℕ} (M : TMat k) (p : Fin k) : boundaryDelete p p M p p = M p p := by simp

-- An already missing interior entry creates no finiteness assumption.
example (x y : Trop) (τ : ℝ) : x + (⊥ : Trop) + y ≤ (τ : Trop) := by simp

private def oneEdge {k : ℕ} (a b : Fin k) (w : Trop) : TMat k := fun i j =>
  if i = j then 0 else if i = a ∧ j = b then w else ⊥

private theorem oneEdge_utri {k : ℕ} (a b : Fin k) (w : Trop) (hab : a < b) :
    IsUtri (oneEdge a b w) := by
  constructor
  · intro i; simp [oneEdge]
  · intro i j hji
    have hij : i ≠ j := ne_of_gt hji
    have hnot : ¬ (i = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩
      exact (not_lt_of_ge hab.le) hji
    simp [oneEdge, hij, hnot]

-- The small-top-entry premise cannot be dropped, even in dimension two.
example : IsUtri (oneEdge (0 : Fin 2) 1 1) := oneEdge_utri _ _ _ (by decide)

example : (0 : Trop) < tmul (tmul (tone 2) (oneEdge (0 : Fin 2) 1 1)) (tone 2) 0 1 ∧
    ¬ (0 : Trop) < tmul (tmul (tone 2)
      (boundaryDelete 0 1 (oneEdge (0 : Fin 2) 1 1))) (tone 2) 0 1 := by
  norm_num [tone_tmul, tmul_tone, oneEdge, boundaryDelete]

-- Without the interior domination premise, two contexts can expose a deleted
-- entry even though the top entry itself was missing and below the threshold.
private abbrev middle : TMat 4 := oneEdge 1 2 1
private abbrev leftContext : TMat 4 := oneEdge 0 1 0
private abbrev rightContext : TMat 4 := oneEdge 2 3 0

example : IsUtri middle ∧ IsUtri leftContext ∧ IsUtri rightContext :=
  ⟨oneEdge_utri _ _ _ (by decide), oneEdge_utri _ _ _ (by decide),
    oneEdge_utri _ _ _ (by decide)⟩

example : middle 0 3 ≤ (0 : Trop) := by simp [middle, oneEdge]

example : (0 : Trop) < tmul (tmul leftContext middle) rightContext 0 3 := by
  have h := context_term_le leftContext middle rightContext 0 3 1 2
  norm_num [leftContext, middle, rightContext, oneEdge] at h
  exact lt_of_lt_of_le (by norm_num) h

private theorem middle_deleted : boundaryDelete 0 3 middle = tone 4 := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [boundaryDelete, middle, oneEdge, tone]

example : ¬ (0 : Trop) < tmul (tmul leftContext (boundaryDelete 0 3 middle))
    rightContext 0 3 := by
  rw [middle_deleted, tmul_tone]
  have hbot : tmul leftContext rightContext 0 3 = ⊥ := by
    apply (Finset.sup_eq_bot_iff _ _).mpr
    intro i _
    fin_cases i <;> norm_num [leftContext, rightContext, oneEdge]
  simp [hbot]

-- A concrete negative threshold and negative matrix entries satisfy the
-- hypotheses. The theorem applies to arbitrary contexts, not just identities.
private def negativeExample : TMat 4 := fun i j =>
  if i = j then 0 else if i = 0 ∧ j = 2 then ((-3 : ℝ) : Trop)
  else if i = 1 ∧ j = 3 then ((-4 : ℝ) : Trop)
  else if i = 1 ∧ j = 2 then ((-5 : ℝ) : Trop)
  else if i = 0 ∧ j = 3 then ((-3 : ℝ) : Trop) else ⊥

private theorem negativeExample_utri : IsUtri negativeExample := by
  constructor
  · intro i; simp [negativeExample]
  · intro i j hji
    fin_cases i <;> fin_cases j <;>
      norm_num [negativeExample, ← WithBot.coe_add, WithBot.coe_le_coe] at *

example {L N : TMat 4} (hL : IsUtri L) (hN : IsUtri N) :
    ((-2 : ℝ) : Trop) < tmul (tmul L (boundaryDelete 0 3 negativeExample)) N 0 3 ↔
      ((-2 : ℝ) : Trop) < tmul (tmul L negativeExample) N 0 3 := by
  apply boundaryDelete_context_gt_iff hL negativeExample_utri hN 0 3 (-2)
  · norm_num [negativeExample]
  · intro i j h0i hij hj3
    fin_cases i <;> fin_cases j <;>
      norm_num [negativeExample, ← WithBot.coe_add, WithBot.coe_le_coe] at *

end MonoidProduct.Tropical.DeletionChecks
