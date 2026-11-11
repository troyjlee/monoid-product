import MonoidProduct.Tropical.NeighborBlocks
set_option linter.style.header false

/-! A positive adjacent witness with every individual block top missing. -/

namespace MonoidProduct.Tropical.NeighborChecks
open Deletion

private def flatStep : TMat 4 := fun i j =>
  if i ≤ j ∧ j.val ≤ i.val + 1 then 0 else ⊥

private theorem flatStep_pure : IsPure flatStep where
  diag i := by simp [flatStep]
  below i j h := by simp [flatStep, not_le.mpr h]
  skip i j h := by simp [flatStep, not_le.mpr h]

private theorem univ_four : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide

private noncomputable def block : TMat 4 :=
  linProd (fun _ : Unit => flatStep) 2 (fun _ => ())

private theorem block_saturated : ((-1 : ℝ) : Trop) < switchingBound block 0 3 1 2 := by
  norm_num [block, switchingBound, switchingValue, linProd_succ,
    linProd_zero, tone_tmul, tmul, univ_four, flatStep, tone]

private theorem block_top_missing : block 0 3 = ⊥ := by
  norm_num [block, linProd_succ, linProd_zero, tone_tmul, tmul, univ_four, flatStep, tone]

-- Two length-two saturated pure blocks each have no full path. Their
-- neighboring cross supplies a genuine positive path in the concatenation.
example : ((-1 : ℝ) : Trop) < linProd (fun _ : Fin 2 => block) 2 id 0 3 ∧
    (∀ a : Fin 2, ¬ ((-1 : ℝ) : Trop) < (fun _ : Fin 2 => block) a 0 3) ∧
    (∃ a b : Fin 2, ∃ t : Fin 4, a.val + 1 = b.val ∧ 0 < t ∧ t < 3 ∧
      ((-1 : ℝ) : Trop) < (fun _ : Fin 2 => block) a 0 t +
        (fun _ : Fin 2 => block) b t 3) := by
  have heq := pure_blocks_gt_iff_neighbor (k := 0) (s := 2)
    (letter := fun _ : Unit => flatStep) (fun _ => flatStep_pure)
    (fun _ => 2) (fun _ _ => ()) (-1) (fun _ => block_saturated)
  change (((-1 : ℝ) : Trop) < linProd (fun _ : Fin 2 => block) 2 id 0 3 ↔
    (∃ a : Fin 2, ((-1 : ℝ) : Trop) < block 0 3) ∨
    (∃ a b : Fin 2, ∃ t : Fin 4, a.val + 1 = b.val ∧ 0 < t ∧ t < 3 ∧
      ((-1 : ℝ) : Trop) < block 0 t + block t 3)) at heq
  have hedge : ∃ a b : Fin 2, ∃ t : Fin 4, a.val + 1 = b.val ∧ 0 < t ∧ t < 3 ∧
      ((-1 : ℝ) : Trop) < block 0 t + block t 3 := by
    refine ⟨0, 1, 1, rfl, by decide, by decide, ?_⟩
    norm_num [block, linProd_succ, linProd_zero, tone_tmul, tmul, univ_four, flatStep, tone]
  exact ⟨heq.mpr (Or.inr hedge), by intro a; simp [block_top_missing], hedge⟩

end MonoidProduct.Tropical.NeighborChecks
