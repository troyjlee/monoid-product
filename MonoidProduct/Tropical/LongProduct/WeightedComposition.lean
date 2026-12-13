import QuantumQueryComplexity.Composition.Main
import Mathlib.Tactic
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Adversary composition with different Boolean functions at the vertices

The inner functions have a common address type but may have different
adversary values. This permits shorter recursion on the line side of a
bipartite graph. We use the library's norm identity for a family of
matrices, and approximate the individual suprema from below.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Matrix
open scoped Matrix.Norms.L2Operator

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {f : (α → Bool) → Bool} {g : α → (β → Bool) → Bool}
  {Γ : Matrix (α → Bool) (α → Bool) ℝ} {D : ℝ}

private lemma masked_norm {M : α → Matrix (β → Bool) (β → Bool) ℝ}
    (hf : IsAdvMatrix f Γ) (hm : ∀ i, IsAdvMatrix (g i) (M i))
    (hD : 0 < D) (hq : ∀ i j, D * ‖Γ ⊙ advD i‖ * ‖M i ⊙ advD j‖ ≤ ‖M i‖)
    (p : α) (q : β) :
    ‖compose g Γ M ⊙ advD (p, q)‖ ≤ (∏ i, ‖M i‖) / D := by
  rw [compose_hadamard_advD g Γ M hm p q]
  have hs : ∀ i, IsAdvMatrix (g i) (Function.update M p (M p ⊙ advD q) i) := by
    intro i
    by_cases hip : i = p
    · rw [hip, Function.update_self]
      exact (hm p).hadamard_advD q
    · rw [Function.update_of_ne hip]
      exact hm i
  refine (norm_compose_le (hf.isHermitian.hadamard (advD_isHermitian p)) hs).trans ?_
  rw [← mul_prod_erase _ _ (mem_univ p), Function.update_self,
    ← mul_prod_erase univ (fun i => ‖M i‖) (mem_univ p)]
  have he : (∏ i ∈ univ.erase p, ‖Function.update M p (M p ⊙ advD q) i‖) =
      ∏ i ∈ univ.erase p, ‖M i‖ :=
    prod_congr rfl fun _ hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [he, le_div_iff₀ hD]
  calc
    _ = (D * ‖Γ ⊙ advD p‖ * ‖M p ⊙ advD q‖) * ∏ i ∈ univ.erase p, ‖M i‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hq p q) (prod_nonneg fun _ _ => norm_nonneg _)

private lemma strict_compose (hf : IsAdvMatrix f Γ) (hD : 0 < D)
    (hg : ∀ i, D * ‖Γ ⊙ advD i‖ < advPM (g i)) :
    D * ‖Γ‖ ≤ advPM (composeFunFam f g) := by
  have hx (i : α) : ∃ M, IsAdvMatrix (g i) M ∧ (∀ q, ‖M ⊙ advD q‖ ≤ 1) ∧
      D * ‖Γ ⊙ advD i‖ < ‖M‖ := by
    by_contra! h
    exact (hg i).not_ge (advPM_le h)
  choose M hm hq hl using hx
  have hm0 (i : α) : 0 < ‖M i‖ := lt_of_le_of_lt (by positivity) (hl i)
  have hp : 0 < ∏ i, ‖M i‖ := prod_pos fun i _ => hm0 i
  have hb (i : α) (j : β) : D * ‖Γ ⊙ advD i‖ * ‖M i ⊙ advD j‖ ≤ ‖M i‖ := by
    simpa using mul_le_mul (hl i).le (hq i j) (norm_nonneg _) (hm0 i).le
  have hc : ∀ p : α × β, ‖compose g Γ M ⊙ advD p‖ ≤ (∏ i, ‖M i‖) / D :=
    fun p => masked_norm hf hm hD hb p.1 p.2
  have h := norm_div_le_advPM (isAdvMatrix_compose hf hm) hc (div_pos hp hD)
  rw [norm_compose hf.isHermitian hm] at h
  exact le_trans (le_of_eq (by field_simp)) h

/-- Weighted composition in witness form. An outer witness of norm L
with masks of norm at most wᵢ yields D L if the i-th inner adversary
value is at least D wᵢ. No maximizer is assumed to exist. -/
theorem weighted_composition (hf : IsAdvMatrix f Γ) {w : α → ℝ} (hw : ∀ i, 0 < w i)
    (hm : ∀ i, ‖Γ ⊙ advD i‖ ≤ w i) (hg : ∀ i, D * w i ≤ advPM (g i)) :
    D * ‖Γ‖ ≤ advPM (composeFunFam f g) := by
  by_contra! h
  have hn := advPM_nonneg (composeFunFam f g)
  have hp : 0 < ‖Γ‖ := by
    by_contra! he
    rw [le_antisymm he (norm_nonneg _), mul_zero] at h
    exact hn.not_gt h
  obtain ⟨d, hd, hd'⟩ := exists_between ((div_lt_iff₀ hp).mpr h)
  have hd0 := lt_of_le_of_lt (div_nonneg hn hp.le) hd
  apply ((div_lt_iff₀ hp).mp hd).not_ge
  exact strict_compose hf hd0 fun i =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hm i) hd0.le)
      (lt_of_lt_of_le (mul_lt_mul_of_pos_right hd' (hw i)) (hg i))

end MonoidProduct.Tropical.LongProduct
