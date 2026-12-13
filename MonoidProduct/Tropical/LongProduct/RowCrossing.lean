import MonoidProduct.Tropical.LongProduct.RowArithmetic
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# Crossing a state cut for an entire family of terminal columns
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {X I σ J : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype σ] [DecidableEq σ] [Fintype J] [DecidableEq J] [Nonempty J]
  {read : X → I → σ} {h H p q : ℕ} {R C : ℝ}

private lemma scalar_mix (u : Fin q → Trop) (A : TMat q)
    (v : J → Fin q → Trop) (z : J → Trop) :
    (univ.sup fun j => scalar u A (v j) + z j) =
      scalar u A (fun i => univ.sup fun j => v j i + z j) := by
  have e (j : J) := scalar_row u A (v j)
  rw [scalar_row u A (fun i => univ.sup fun j => v j i + z j)]
  simp only [e, sup_plus, plus_sup]
  rw [Finset.sup_comm]
  simp [add_assoc]

/-- Terminal-column mixing commutes with every public time mask. -/
lemma mix_scores (W : X → Slot h → UTrop (p + q)) (u : Fin p → Trop)
    (v : J → Fin q → Trop) (M : Finset (Slot h)) (x : X) (z : J → Trop) :
    score (masked (scores W u v) M x) z =
      M.sup (candidate h u (fun i => univ.sup fun j => v j i + z j) (W x)) := by
  unfold score masked scores
  simp only [sup_plus]
  rw [Finset.sup_comm]
  apply Finset.sup_congr rfl
  intro i _
  simp only [candidate_factor]
  exact scalar_mix _ _ v z

/-- An arbitrary mask of crossing times can be tested for all columns
at square-root cost in their count. -/
theorem masks_of_rows (hl : RowBudget I σ H p (R * C))
    (hr : RowBudget I σ H q (R * C)) (hr0 : 1 ≤ R) (hc : 1 ≤ C)
    (hi : Function.Injective read) (hh : h ≤ H) {W : X → Slot h → UTrop (p + q)}
    (hw : LocalTree read W) (u : Fin p → Trop) (v : J → Fin q → Trop) :
    MaskBudget read (scores W u v) (probeCost h (Fintype.card J) R C) := by
  intro M c
  have hr' : 0 < R := by linarith
  have hc' : 0 < C := by linarith
  have ht (z : J → Trop) (t : Trop) :
      TestTree 0 (2 * (R * C)) 1 h read
        (fun x => decide (t < score (masked (scores W u v) M x) z)) := by
    let f := fun i => univ.sup fun j => v j i + z j
    have he : (fun x => decide (t < score (masked (scores W u v) M x) z)) =
        fun x => detect u f (fun i => i ∈ M) t (W x) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp [mix_scores, detect, f, Finset.lt_sup_iff]
    rw [he]
    exact detect_with (by positivity) (cut_of_rows hl hr) hi hh hw u f _ t
  have hz := tree_improvements (masked (scores W u v) M) c
    (by positivity) (by norm_num) ht
  simpa [testCost, probeCost, duration] using hz

/-- Crossings with a common starting row. The number of columns can
be one for a scalar or q for a complete right block of a row. -/
theorem vector_crossing (hl : RowBudget I σ H p (R * C)) (hr : RowBudget I σ H q (R * C))
    (hs : ScalarBudget I σ H q C) (hr0 : 1 ≤ R) (hc : 1 ≤ C)
    (hj : Fintype.card J ≤ 2 ^ H) (hR : √(Fintype.card J : ℝ) ≤ R)
    (hi : Function.Injective read) (hh : h ≤ H) {W : X → Slot h → UTrop (p + q)}
    (hw : LocalTree read W) (u : Fin p → Trop) (v : J → Fin q → Trop) :
    HasDualOn read (fun x j => scalar u (across p q (node h (W x))) (v j))
      (duration h * √(Fintype.card J : ℝ) * (R * C) * rowFactor H) := by
  have hr' : 0 < R := by linarith
  have hc' : 0 < C := by linarith
  have ht := duration_pos h
  have hm := masks_of_rows hl hr hr0 hc hi hh hw u v
  have hv := lists_of_rows hl hs (by positivity) hc'.le hi hh hw u v (rounds H)
  have hx := batched_maxima (L := H) hi
    (by rw [card_slot]; exact Nat.pow_le_pow_right (by decide) hh)
    (by unfold rounds; omega) (row_rounds hh hj)
    (by unfold probeCost; positivity) (by unfold listCost prefixCost; positivity) hm hv
  apply (hx.mono (row_arithmetic hh hr0 hc hR)).ofEq
  intro x
  funext j
  exact candidate_max h u (v j) (W x)

end MonoidProduct.Tropical.LongProduct
