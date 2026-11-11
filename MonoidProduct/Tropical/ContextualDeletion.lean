import MonoidProduct.Tropical.Mask
import Mathlib.Tactic
set_option linter.style.header false

/-!
# Simultaneous deletion in two unitriangular contexts

A unitriangular matrix with a small top entry and the stated interior
inequalities can be replaced by its boundary entries and diagonal without
changing a strict threshold test in any left and right unitriangular contexts.
All interior entries are deleted at once. Missing entries are treated as bottom.
-/

namespace MonoidProduct.Tropical.Deletion

variable {k : ℕ}

/-- Retain the diagonal, row `p` except its entry in column `t`, and column
`t` except its entry in row `p`. Replace all other entries by bottom. -/
def boundaryDelete (p t : Fin k) (M : TMat k) : TMat k := fun i j =>
  if i = j ∨ (i = p ∧ j ≠ t) ∨ (j = t ∧ i ≠ p) then M i j else ⊥

/-- Deletion can only decrease a matrix entry. -/
theorem boundaryDelete_le (p t : Fin k) (M : TMat k) : boundaryDelete p t M ≤ M := by
  intro i j
  unfold boundaryDelete
  split_ifs <;> simp

/-- Diagonal entries are retained. -/
@[simp] theorem boundaryDelete_diag (p t : Fin k) (M : TMat k) (i : Fin k) :
    boundaryDelete p t M i i = M i i := by simp [boundaryDelete]

/-- The selected first row is retained away from the deleted top entry. -/
theorem boundaryDelete_row (p t : Fin k) (M : TMat k) (j : Fin k) (hjt : j ≠ t) :
    boundaryDelete p t M p j = M p j := by simp [boundaryDelete, hjt]

/-- The selected last column is retained away from the deleted top entry. -/
theorem boundaryDelete_col (p t : Fin k) (M : TMat k) (i : Fin k) (hip : i ≠ p) :
    boundaryDelete p t M i t = M i t := by simp [boundaryDelete, hip]

/-- The top entry between distinct selected endpoints is deleted. -/
theorem boundaryDelete_top (p t : Fin k) (M : TMat k) (hpt : p ≠ t) :
    boundaryDelete p t M p t = ⊥ := by simp [boundaryDelete, hpt]

/-- Strict interior entries are deleted simultaneously. -/
theorem boundaryDelete_interior (p t : Fin k) (M : TMat k) (i j : Fin k)
    (hij : i ≠ j) (hip : i ≠ p) (hjt : j ≠ t) :
    boundaryDelete p t M i j = ⊥ := by simp [boundaryDelete, hij, hip, hjt]

/-- Boundary deletion preserves unitriangularity. -/
theorem isUtri_boundaryDelete (p t : Fin k) {M : TMat k} (hM : IsUtri M) :
    IsUtri (boundaryDelete p t M) where
  diag i := by rw [boundaryDelete_diag, hM.diag]
  below i j hji := by
    unfold boundaryDelete
    split_ifs
    · exact hM.below i j hji
    · rfl

/-- A fixed intermediate pair gives a lower bound on the contextual entry. -/
theorem context_term_le (L M N : TMat k) (p t i j : Fin k) :
    L p i + M i j + N j t ≤ tmul (tmul L M) N p t := by
  apply le_trans (add_le_add
    (Finset.le_sup (f := fun v => L p v + M v j) (Finset.mem_univ i)) le_rfl)
  exact Finset.le_sup (f := fun v => tmul L M p v + N v t) (Finset.mem_univ j)

/-- An upper bound on the contextual entry is equivalent to the same upper
bound on every expanded contribution. This holds for arbitrary matrices. -/
theorem context_le_iff (L M N : TMat k) (p t : Fin k) (z : Trop) :
    tmul (tmul L M) N p t ≤ z ↔ ∀ i j, L p i + M i j + N j t ≤ z := by
  constructor
  · intro h i j
    exact (context_term_le L M N p t i j).trans h
  · intro h
    apply Finset.sup_le
    intro j _
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
      (⟨p, Finset.mem_univ p⟩ : (Finset.univ : Finset (Fin k)).Nonempty)
      (fun i => L p i + M i j)
    change (Finset.univ.sup fun i => L p i + M i j) + N j t ≤ z
    rw [hi]
    exact h i j

/-- If neither retained boundary path exceeds the threshold, the deletion
inequality forces the interior contribution below it as well. Missing entries
are allowed; only the threshold is required to be a finite real number. -/
theorem interior_term_le (x a y r c : Trop) (τ : ℝ)
    (hdom : a + (τ : Trop) ≤ r + c)
    (hrow : r + y ≤ (τ : Trop)) (hcol : x + c ≤ (τ : Trop)) :
    x + a + y ≤ (τ : Trop) := by
  cases x using WithBot.recBotCoe <;> cases a using WithBot.recBotCoe <;>
    cases y using WithBot.recBotCoe <;> cases r using WithBot.recBotCoe <;>
    cases c using WithBot.recBotCoe <;>
    norm_num [← WithBot.coe_add, WithBot.coe_le_coe] at *
  all_goals linarith

/-- **Simultaneous contextual deletion** (`lem:ut-delete`), in non-strict
threshold form. The top entry is below the finite threshold; every strict
interior entry obeys the displayed deletion inequality. Then replacing all
interior entries and the top entry at once preserves the threshold predicate
in every pair of unitriangular contexts. The endpoints need not be the extreme
states of the ambient matrix. -/
theorem boundaryDelete_context_le_iff {L M N : TMat k}
    (hL : IsUtri L) (hM : IsUtri M) (hN : IsUtri N)
    (p t : Fin k) (τ : ℝ) (htop : M p t ≤ (τ : Trop))
    (hdom : ∀ i j, p < i → i < j → j < t →
      M i j + (τ : Trop) ≤ M p j + M i t) :
    tmul (tmul L (boundaryDelete p t M)) N p t ≤ (τ : Trop) ↔
      tmul (tmul L M) N p t ≤ (τ : Trop) := by
  constructor
  · intro hdel
    apply (context_le_iff L M N p t (τ : Trop)).mpr
    intro i j
    by_cases hpi : p ≤ i
    case neg =>
      rw [hL.below p i (not_le.mp hpi), WithBot.bot_add, WithBot.bot_add]
      exact bot_le
    by_cases hij : i ≤ j
    case neg =>
      rw [hM.below i j (not_le.mp hij), WithBot.add_bot, WithBot.bot_add]
      exact bot_le
    by_cases hjt : j ≤ t
    case neg =>
      rw [hN.below j t (not_le.mp hjt), WithBot.add_bot]
      exact bot_le
    have hbound := (context_le_iff L (boundaryDelete p t M) N p t (τ : Trop)).mp hdel
    by_cases hip : i = p
    · subst i
      by_cases hjeq : j = t
      · subst j
        simpa [hL.diag, hN.diag] using htop
      · simpa [boundaryDelete_row p t M j hjeq] using hbound p j
    by_cases hjeq : j = t
    · subst j
      simpa [boundaryDelete_col p t M i hip] using hbound i t
    by_cases hieq : i = j
    · subst j
      simpa using hbound i i
    apply interior_term_le (L p i) (M i j) (N j t) (M p j) (M i t) τ
    · exact hdom i j (lt_of_le_of_ne hpi (Ne.symm hip))
        (lt_of_le_of_ne hij hieq) (lt_of_le_of_ne hjt hjeq)
    · simpa [boundaryDelete_row p t M j hjeq, hL.diag] using hbound p j
    · simpa [boundaryDelete_col p t M i hip, hN.diag] using hbound i t
  · intro hfull
    exact (tmul_mono (tmul_mono le_rfl (boundaryDelete_le p t M)) le_rfl p t).trans hfull

/-- **Simultaneous contextual deletion** (`lem:ut-delete`), for the strict
threshold decision used by the algorithm. No entry of a context is assumed
finite, and no pure-letter or query-algorithm premise is required. -/
theorem boundaryDelete_context_gt_iff {L M N : TMat k}
    (hL : IsUtri L) (hM : IsUtri M) (hN : IsUtri N)
    (p t : Fin k) (τ : ℝ) (htop : M p t ≤ (τ : Trop))
    (hdom : ∀ i j, p < i → i < j → j < t →
      M i j + (τ : Trop) ≤ M p j + M i t) :
    (τ : Trop) < tmul (tmul L (boundaryDelete p t M)) N p t ↔
      (τ : Trop) < tmul (tmul L M) N p t := by
  simpa only [not_le] using not_congr
    (boundaryDelete_context_le_iff hL hM hN p t τ htop hdom)

end MonoidProduct.Tropical.Deletion
