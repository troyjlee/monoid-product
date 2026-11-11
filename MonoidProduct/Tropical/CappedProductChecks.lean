import MonoidProduct.Tropical.CappedProductPaths
set_option linter.style.header false

/-! Boundary cases and axiom audits for full-top capped products. -/

namespace MonoidProduct.Tropical.CappedProduct

-- Equality with the threshold is discarded; strict inequality is retained.
example : capValue 2 (2 : Trop) = ⊥ := capValue_of_le le_rfl
example : capValue 2 (3 : Trop) = (3 : Trop) :=
  capValue_of_gt (WithBot.coe_lt_coe.mpr (show (2 : ℝ) < 3 by norm_num))
example : capValue (-2) ((-1 : ℝ) : Trop) = ((-1 : ℝ) : Trop) := by
  norm_num [capValue]

-- Even negative thresholds do not delete the diagonal of the identity.
example : cap (-1) (tone 2) 0 0 = 0 := by simp [tone]
example : cap (-1) (tone 2) 0 1 = ⊥ := by simp [tone]

-- The core finite-word theorem does not require a finite alphabet.
example {k n : ℕ} {letter : ℝ → TMat (k + 2)}
    (hL : ∀ a, IsUtri (letter a)) (τ : ℝ) (x : Fin n → ℝ) :
    cappedLinProd τ letter n x = cap τ (linProd letter n x) :=
  cappedLinProd_eq_cap hL τ n x

private def leftStep : TMat 3 := fun i j =>
  if i = j then 0 else if i = 0 ∧ j = 1 then 2 else ⊥

private def rightStep : TMat 3 := fun i j =>
  if i = j then 0 else if i = 1 ∧ j = 2 then 3 else ⊥

private theorem leftStep_isUtri : IsUtri leftStep where
  diag i := by simp [leftStep]
  below i j hji := by
    have hij : i ≠ j := ne_of_gt hji
    have hnot : ¬ (i = 0 ∧ j = 1) := by rintro ⟨rfl, rfl⟩; norm_num at hji
    simp [leftStep, hij, hnot]

private theorem rightStep_isUtri : IsUtri rightStep where
  diag i := by simp [rightStep]
  below i j hji := by
    have hij : i ≠ j := ne_of_gt hji
    have hnot : ¬ (i = 1 ∧ j = 2) := by rintro ⟨rfl, rfl⟩; norm_num at hji
    simp [rightStep, hij, hnot]

private theorem univ_three : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide

-- Neither factor has a full-top path, but their proper entries create one.
example : leftStep 0 2 = ⊥ ∧ rightStep 0 2 = ⊥ := by
  simp [leftStep, rightStep]
example : mul 4 (cap 4 leftStep) (cap 4 rightStep) 0 2 = (5 : Trop) := by
  change cap 4 (tmul (cap 4 leftStep) (cap 4 rightStep)) 0 2 = (5 : Trop)
  rw [← cap_tmul 4 leftStep_isUtri rightStep_isUtri]
  have hprod : tmul leftStep rightStep 0 2 = (5 : Trop) := by
    norm_num [tmul, univ_three, leftStep, rightStep]
  change capValue 4 (tmul leftStep rightStep 0 2) = (5 : Trop)
  rw [hprod]
  exact capValue_of_gt (WithBot.coe_lt_coe.mpr (show (4 : ℝ) < 5 by norm_num))

-- Capping an INTERNAL entry would be unsound: this is why cap only uses
-- the two extreme states of the ambient matrix.
example :
    tmul (fun i j => if i = 0 ∧ j = 1 then capValue 4 (leftStep i j)
      else leftStep i j) rightStep 0 2 = ⊥ ∧
    tmul leftStep rightStep 0 2 = (5 : Trop) := by
  have hc : capValue 4 (2 : Trop) = ⊥ :=
    capValue_of_le (WithBot.coe_le_coe.mpr (show (2 : ℝ) ≤ 4 by norm_num))
  norm_num [tmul, univ_three, leftStep, rightStep, hc]

#print axioms cap_idempotent
#print axioms isUtri_cap
#print axioms cap_tone
#print axioms cap_proper
#print axioms cap_top_gt_iff
#print axioms cap_top_of_gt
#print axioms cap_top_of_le
#print axioms tmul_cap_proper
#print axioms cap_tmul
#print axioms mul_assoc
#print axioms cappedLinProd_eq_cap
#print axioms isUtri_cappedLinProd
#print axioms cappedLinProd_proper
#print axioms cappedLinProd_top_gt_iff
#print axioms cappedLinProd_top_ne_bot_iff
#print axioms cappedLinProd_top_of_gt
#print axioms cappedLinProd_exists_original_path

end MonoidProduct.Tropical.CappedProduct
