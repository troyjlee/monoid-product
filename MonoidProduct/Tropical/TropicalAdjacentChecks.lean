import MonoidProduct.Tropical.TropicalAdjacent
set_option linter.style.header false

/-! Boundary, equality and necessary-hypothesis checks for tropical crosses. -/

namespace MonoidProduct.Tropical.AdjacentChecks
open Adjacent

example {T : Type*} (r c : Fin 0 → T → Trop) (τ : ℝ) : ¬ HasCross r c τ := by
  rintro ⟨i, _, _, _, _⟩
  exact i.elim0

example {T : Type*} (r c : Fin 1 → T → Trop) (τ : ℝ) : ¬ HasAdjacentCross r c τ := by
  rintro ⟨i, j, _, hij, _⟩
  have hi := i.isLt
  have hj := j.isLt
  omega

-- Weak self-saturation, including equality, is sufficient.
example {n : ℕ} {T : Type*} :
    HasCross (fun _ : Fin n => fun _ : T => (0 : Trop)) (fun _ _ => 0) 0 ↔
      HasAdjacentCross (fun _ : Fin n => fun _ : T => (0 : Trop)) (fun _ _ => 0) 0 := by
  apply hasCross_iff_hasAdjacentCross
  intro i t
  simp

-- Finiteness is a consequence of self-saturation, not an extra assumption.
example {n : ℕ} {T : Type*} {r c : Fin n → T → Trop} {τ : ℝ}
    (i : Fin n) (t : T) (hbot : r i t = ⊥) :
    ¬ (∀ j u, (τ : Trop) ≤ r j u + c j u) := by
  intro hself
  exact (self_finite hself i t).1 hbot

private def badRow (i : Fin 3) (_ : Unit) : Trop := if i = 0 then 0 else ((-10 : ℝ) : Trop)
private def badCol (i : Fin 3) (_ : Unit) : Trop := if i = 2 then 1 else ((-10 : ℝ) : Trop)

-- Without self-saturation a nonadjacent cross can be the only positive one.
example : HasCross badRow badCol 0 ∧ ¬ HasAdjacentCross badRow badCol 0 := by
  constructor
  · refine ⟨0, 2, (), by decide, ?_⟩
    norm_num [badRow, badCol]
  · rintro ⟨i, j, _, hij, hgt⟩
    fin_cases i <;> fin_cases j <;>
      norm_num [badRow, badCol, ← WithBot.coe_add] at *
    rw [show (1 : Trop) = ((1 : ℝ) : Trop) from rfl, ← WithBot.coe_add] at hgt
    have hreal := WithBot.coe_lt_coe.mp hgt
    norm_num at hreal

end MonoidProduct.Tropical.AdjacentChecks
