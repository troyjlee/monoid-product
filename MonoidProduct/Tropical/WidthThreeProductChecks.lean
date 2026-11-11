import MonoidProduct.Tropical.WidthThreeProduct

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! Regression checks for the actual pure width-three product formula:
empty and singleton inputs, missing transitions, negative weights, strict
ordering rather than same-position reuse, and genuine path witnesses. -/

namespace MonoidProduct.WidthThreeProductChecks

example (A B : Fin 0 → Trop) : widthThreePairValue A B = ⊥ := by simp
example (A B : Fin 1 → Trop) : widthThreePairValue A B = ⊥ := by simp

-- Large fields at the same position cannot be reused as two transitions.
example : widthThreePairValue (fun i : Fin 2 => if i = 0 then 1 else 100)
    (fun i : Fin 2 => if i = 0 then 100 else 1) = 2 := by
  rw [widthThreePairValue_two]
  norm_num

-- Missing terms absorb, and there is no default zero competing with negatives.
example : widthThreePairValue (fun _ : Fin 2 => ⊥) (fun _ => 100) = ⊥ := by
  rw [widthThreePairValue_two]
  simp

example : widthThreePairValue (fun _ : Fin 2 => ((-7 : ℝ) : Trop))
    (fun _ => ((-5 : ℝ) : Trop)) = ((-12 : ℝ) : Trop) := by
  rw [widthThreePairValue_two]
  rw [← WithBot.coe_add]
  norm_num

private def step (a b : Trop) : TMat 3 := fun s t =>
  if s = t then 0 else if s = 0 ∧ t = 1 then a else if s = 1 ∧ t = 2 then b else ⊥

private theorem step_pure (a b : Trop) : IsPure (step a b) where
  diag s := by simp [step]
  below s t h := by
    fin_cases s <;> fin_cases t <;> simp_all [step]
  skip s t h := by
    fin_cases s <;> fin_cases t <;> simp_all [step]

example : linProd (fun _ : Unit => step 100 100) 0 (fun i => i.elim0) 0 2 = ⊥ := by
  rw [linProd_pure_widthThree_top_eq (fun _ => step_pure 100 100)]
  simp

example : linProd (fun _ : Unit => step 100 100) 1 (fun _ => ()) 0 2 = ⊥ := by
  rw [linProd_pure_widthThree_top_eq (fun _ => step_pure 100 100)]
  simp

-- Both finite transitions are needed, on different letters.
example : linProd (fun _ : Unit => step 100 100) 2 (fun _ => ()) 0 2 = 200 := by
  rw [linProd_pure_widthThree_top_eq (fun _ => step_pure 100 100), widthThreePairValue_two]
  norm_num [step]

example : linProd (fun _ : Unit => step 100 ⊥) 2 (fun _ => ()) 0 2 = ⊥ := by
  rw [linProd_pure_widthThree_top_eq (fun _ => step_pure 100 ⊥), widthThreePairValue_two]
  simp [step]

example : tpathStrict (widthThreePairPath (0 : Fin 4) 3) = {0, 3} :=
  tpathStrict_widthThreePairPath (by decide)

example : widthThreePairPath (0 : Fin 4) 3 ∈ tpathPure 4 0 2 :=
  widthThreePairPath_mem (by decide)

example : tpathWeight (fun _ : Unit => step 2 3) (fun _ : Fin 4 => ())
    (widthThreePairPath (0 : Fin 4) 3) = 5 := by
  rw [tpathWeight_widthThreePairPath (fun _ => (step_pure 2 3).toIsUtri) _ (by decide)]
  norm_num [step]

end MonoidProduct.WidthThreeProductChecks

#print axioms MonoidProduct.linProd_pure_widthThree_top_eq
#print axioms MonoidProduct.exists_widthThreePairValue_eq
#print axioms MonoidProduct.exists_pure_widthThree_optimal_pair_path
#print axioms MonoidProduct.widthThree_matrix_eq_iff
#print axioms MonoidProduct.pure_widthThree_top_eq_bot_iff
