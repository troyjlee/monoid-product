import MonoidProduct.Dyck.M2.GramCoordinatePullback

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact transport of label-indexed finite Gram kernels -/
namespace MonoidProduct.M2
open Matrix
open scoped Matrix

variable {X Y P Q : Type} [Fintype X] [Fintype Y] [Fintype P] [Fintype Q] [DecidableEq Q]

/-- Pull back inputs and push a finite label family to a public output alphabet. -/
noncomputable def pushLabelGram (r : X → Y) (f : P → Q)
    (C : P → Matrix Y Y ℝ) (q : Q) : Matrix X X ℝ :=
  ∑ p, if f p = q then (C p).submatrix r r else 0

/-- Every transported label kernel is positive semidefinite. -/
theorem pushLabelGram_posSemidef (r : X → Y) (f : P → Q) (C : P → Matrix Y Y ℝ)
    (hC : ∀ p, (C p).PosSemidef) (q : Q) : (pushLabelGram r f C q).PosSemidef := by
  classical
  apply Matrix.posSemidef_sum
  intro p _
  split_ifs
  · exact (hC p).submatrix r
  · exact Matrix.PosSemidef.zero

/-- Pointwise formula for the transported label kernel. -/
theorem pushLabelGram_apply (r : X → Y) (f : P → Q) (C : P → Matrix Y Y ℝ)
    (q : Q) (x y : X) :
    pushLabelGram r f C q x y = ∑ p, if f p = q then C p (r x) (r y) else 0 := by
  simp only [pushLabelGram, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> rfl

/-- Summing all transported labels preserves the complete Gram kernel exactly. -/
theorem sum_pushLabelGram (r : X → Y) (f : P → Q) (C : P → Matrix Y Y ℝ) (x y : X) :
    (∑ q, pushLabelGram r f C q x y) = ∑ p, C p (r x) (r y) := by
  simp only [pushLabelGram_apply]
  rw [Finset.sum_comm]
  simp

/-- Injective label maps preserve each original label kernel individually. -/
theorem pushLabelGram_injective (r : X → Y) (f : P → Q) (hf : Function.Injective f)
    (C : P → Matrix Y Y ℝ) (p : P) (x y : X) :
    pushLabelGram r f C (f p) x y = C p (r x) (r y) := by
  classical
  rw [pushLabelGram_apply]
  simp [hf.eq_iff]

/-- A nonzero transported overlap originates in a genuine original label. -/
theorem pushLabelGram_nonzero (r : X → Y) (f : P → Q) (C : P → Matrix Y Y ℝ)
    (q : Q) (x y : X) (h : pushLabelGram r f C q x y ≠ 0) :
    ∃ p, f p = q ∧ C p (r x) (r y) ≠ 0 := by
  rw [pushLabelGram_apply] at h
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hp with he
  · exact ⟨p, he, hp⟩
  · exact (hp rfl).elim

/-- Arbitrary label weights transport by composition with the public label map. -/
theorem pushLabelGram_weighted_sum (r : X → Y) (f : P → Q) (C : P → Matrix Y Y ℝ)
    (x y : X) (w : Q → ℝ) :
    (∑ q, w q * pushLabelGram r f C q x y) = ∑ p, w (f p) * C p (r x) (r y) := by
  simp only [pushLabelGram_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end MonoidProduct.M2
