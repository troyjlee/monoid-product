import MonoidProduct.Dyck.FixedHeight.EventTwoSearchCorrect
import MonoidProduct.Dyck.FixedHeight.EventTwoSearchCost
import MonoidProduct.Dyck.FixedHeight.EventTwoSearchValidity
import MonoidProduct.Stock.PreparationOutput

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional exact first level-two hull dual from its actual preparation -/
namespace MonoidProduct.FixedHeight
open QuantumQueryComplexity MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Stock.PreparationOutput

/-- Length-independent exact-dual coefficient of canonical level-two search. -/
noncomputable def eventTwoSearchDualConstant : ℝ :=
  4*(32*eventTwoSearchConstant+eventTwoSearchValidityConstant)

/-- The physical first-hull dual coefficient is positive. -/
theorem eventTwoSearchDualConstant_pos : 0 < eventTwoSearchDualConstant := by
  unfold eventTwoSearchDualConstant
  positivity [eventTwoSearchConstant_pos,eventTwoSearchValidityConstant_pos]

/-- A single unconditional exact-output dual computes the canonical first signed
level-two hull, or NONE, at root physical-window cost. -/
theorem eventTwoSearchSpec_hasDual {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n) :
    HasDual (eventTwoSearchSpec J hhi) (eventTwoSearchDualConstant*Real.sqrt (J.length:ℝ)) := by
  classical
  let P := eventTwoSearch J hhi 0
  let s : Option (SourceHull n) → ℝ := fun _ => eventTwoSearchValidityConstant*Real.sqrt (J.length:ℝ)
  have hs (x : Word n) : (1/2:ℝ) ≤
      ∑ o, if eventTwoSearchValid J hhi o x = true then P.prob x o else 0 := by
    simp only [eventTwoSearchValid,decide_eq_true_eq]
    rw [Finset.sum_eq_single (eventTwoSearchSpec J hhi x)]
    · have h := eventTwoSearch_correct J hhi 0 x
      norm_num at h
      simp only [if_pos rfl]
      exact (by norm_num : (1/2:ℝ) ≤ 507/512).trans h
    · intro o _ ho
      simp [Ne.symm ho]
    · simp
  have hb (x : Word n) : (2*P.cost x+∑ o, P.prob x o*s o)/(1/2:ℝ) ≤
      2*(32*eventTwoSearchConstant+eventTwoSearchValidityConstant)*Real.sqrt (J.length:ℝ) := by
    have hc := eventTwoSearch_cost J hhi 0 x
    simp only [s,← Finset.sum_mul,P.sum_prob,one_mul]
    dsimp [P] at *
    norm_num at hc ⊢
    linarith
  have h := hasDual_of_valid_preparation P (eventTwoSearchSpec J hhi)
    (eventTwoSearchValid J hhi) s (by norm_num : (0:ℝ)<1/2) hs
    (eventTwoSearchValid_hasDual J hhi)
    (fun o x y hx hy => (of_decide_eq_true hx).trans (of_decide_eq_true hy).symm) hb
  convert h using 1
  unfold eventTwoSearchDualConstant
  ring

end MonoidProduct.FixedHeight
