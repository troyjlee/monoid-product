import MonoidProduct.Tropical.LongProduct.Counting
import MonoidProduct.Tropical.UtriChainQuery
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# Unconditional query bounds in the same product model

Use the library's uniform exponential upper bound for unrestricted
unitriangular letters. The counting construction supplies the lower bound
even if we restrict the alphabet to at most k matrices.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity LocalQuery.UtriChainQuery Real
open scoped Classical

variable {k n : ℕ}

/-- The direct-reading and chain upper bounds with UTrop output. -/
theorem product_upper (F : Finset (UTrop k)) (n : ℕ) :
    (qQuery (product F n) (1 / 3) : ℝ) ≤
      min (n : ℝ) (32768 * prefactor * exponentialBase ^ k * √(n : ℝ)) := by
  refine le_min ?_ ?_
  · have hd : ∀ x y, id x = id y → product F n x = product F n y :=
      fun _ _ hxy => congrArg _ hxy
    have hr := qQueryOn_le_card hd (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Fintype.card_fin] at hr
    exact_mod_cast hr
  let L (a : ↥F) := a.val.val
  have hL (a : ↥F) : IsUtri (L a) := a.val.property
  have he (x : Fin n → ↥F) : (product F n x).val = linProd L n x :=
    UTrop.val_prod_ofFn L _ x fun _ => rfl
  have hd : HasDualOn id (product F n)
      (2 * prefactor * exponentialBase ^ k * √(n : ℝ)) := by
    apply (full_hasDual hL n).hasDualOn.ofKer
    intro x y
    rw [← he x, ← he y]
    exact Subtype.ext_iff.symm
  have hp := prefactor_nonneg
  have hb := exponentialBase_pos
  exact (qQueryOn_third_le_of_hasDualOn_hom hd (by positivity)).trans_eq (by ring)

/-- For this alphabet the full product has both an unconditional lower
bound and an unconditional upper bound, with the same error guarantee. -/
theorem long_product_bounds (hk : 12 ≤ k) (hn : k ^ 3 ≤ n) :
    ∃ F : Finset (UTrop k), F.card ≤ k ∧
      √((n : ℝ) * k ^ 3) / 20000 ≤ (qQuery (product F n) (1 / 3) : ℝ) ∧
      (qQuery (product F n) (1 / 3) : ℝ) ≤
        min (n : ℝ) (32768 * prefactor * exponentialBase ^ k * √(n : ℝ)) := by
  obtain ⟨F, hF, -, hq⟩ := long_counting_qQuery hk hn
  exact ⟨F, hF, hq, product_upper F n⟩

end MonoidProduct.Tropical.LongProduct
