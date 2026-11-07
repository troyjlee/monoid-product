import MonoidProduct.Stock.ColoredChildren
import MonoidProduct.Stock.PreparationOutput

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! Converting checked finite query Grams to the oriented families used by the
physical-length induction, including an explicit read-all base family. -/
namespace MonoidProduct.ColoredInversion
open Matrix QuantumQueryComplexity
open MonoidProduct.Infix
open scoped Matrix

variable {V : Type} [Fintype V] [LinearOrder V] {n : ℕ}

/-- A PSD oriented query Gram yields one finite vector family with exactly its
inputwise positive/negative side loads, without a multiplicative loss. -/
theorem exists_coloredFamily_of_gram
    {G : Matrix (GramIdxOn (CWord n V) (Fin n)) (GramIdxOn (CWord n V) (Fin n)) ℝ}
    (hG : G.PosSemidef)
    (hfactor : ∀ x y, CIP n x = true → CIP n y = false → gramROn id G x y = 1) :
    ∃ F : ColoredFamily n V, F.Feasible ∧
      ∀ x, F.load x = if CIP n x then gramCostOn G false x else gramCostOn G true x := by
  obtain ⟨d, u, v, hfactor', hu, hv⟩ := Purification.exists_kernel_vectors
    (id : CWord n V → Fin n → CRecord V) hG
  let F : ColoredFamily n V :=
    ⟨Fin d, inferInstance, fun x i a => if CIP n x then u x i a else v x i a⟩
  refine ⟨F, ?_, ?_⟩
  · intro x y hx hy
    simpa only [F, filteredSum, hx, hy, ite_true, Bool.false_eq_true, ite_false, id_eq]
      using (hfactor' x y).trans (hfactor x y hx hy)
  · intro x
    cases hx : CIP n x
    · simpa only [F, ColoredFamily.load, hx, Bool.false_eq_true, ite_false] using hv x
    · simpa only [F, ColoredFamily.load, hx, ite_true] using hu x

/-- Every exact Boolean dual supplies a feasible one-family object at the same
uniform cost, for use at the base of the recursive construction. -/
theorem exists_coloredFamily_of_hasDual {c : ℝ} (h : HasDual (CIP n (V := V)) c) :
    ∃ F : ColoredFamily n V, F.Feasible ∧ ∀ x, F.load x ≤ c := by
  obtain ⟨G, hG, hfactor, hcost⟩ := Stock.PreparationOutput.exists_validityGram (CIP n) h
  obtain ⟨F, hF, hload⟩ := exists_coloredFamily_of_gram hG (by
    intro x y hx hy
    rw [hfactor, hx, hy]
    norm_num)
  refine ⟨F, hF, fun x => ?_⟩
  rw [hload]
  split_ifs <;> exact hcost _ x

/-- Reading every record gives an unconditional finite base family of cost at
most twice physical length, including zero length. -/
theorem exists_readAllColoredFamily (n : ℕ) :
    ∃ F : ColoredFamily n V, F.Feasible ∧ ∀ x, F.load x ≤ 2 * n := by
  apply exists_coloredFamily_of_hasDual
  simpa only [Fintype.card_fin] using hasDual_two_mul_card (CIP n (V := V))

end MonoidProduct.ColoredInversion
