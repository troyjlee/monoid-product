import MonoidProduct.Dyck.FixedHeight.GeneralEventSearchCorrect
import MonoidProduct.Dyck.FixedHeight.GeneralEventSearchCost
import MonoidProduct.Dyck.FixedHeight.GeneralFinalValidityFinder
import MonoidProduct.Stock.PreparationOutput

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Lower-height conditional exact first level-q hull dual from its actual preparation -/
namespace MonoidProduct.FixedHeight.GeneralTerminal
variable {q : ℕ}
open QuantumQueryComplexity MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Stock.PreparationOutput

/-- Length-independent exact-dual coefficient of canonical level-q search. -/
noncomputable def finderDualConstant (F : NativeBlockFamily q) (D : LowerProductDual q) : ℝ :=
  4*(32*generalEventSearchConstant F+eventSearchValidityConstant D)

/-- The physical first-hull dual coefficient is positive. -/
theorem finderDualConstant_pos (F : NativeBlockFamily q) (D : LowerProductDual q) : 0 < finderDualConstant F D := by
  unfold finderDualConstant
  positivity [generalEventSearchConstant_pos F,eventSearchValidityConstant_pos D]

/-- A single lower-height conditional exact-output dual computes the canonical first signed
level-q hull, or NONE, at root physical-window cost. -/
theorem finderSpec_hasDual (F : NativeBlockFamily q) (D : LowerProductDual q) {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n) :
    HasDual (generalEventSearchSpec q J hhi) (finderDualConstant F D*Real.sqrt (J.length:ℝ)) := by
  classical
  let P := generalEventSearch F J hhi 0
  let s : Option (SourceHull n) → ℝ := fun _ => eventSearchValidityConstant D*Real.sqrt (J.length:ℝ)
  have hs (x : Word n) : (1/2:ℝ) ≤
      ∑ o, if eventSearchValid q J hhi o x = true then P.prob x o else 0 := by
    simp only [eventSearchValid,decide_eq_true_eq]
    rw [Finset.sum_eq_single (generalEventSearchSpec q J hhi x)]
    · have h := generalEventSearch_correct F J hhi 0 x
      norm_num at h
      simp only [if_pos rfl]
      exact (by norm_num : (1/2:ℝ) ≤ 507/512).trans h
    · intro o _ ho
      simp [Ne.symm ho]
    · simp
  have hb (x : Word n) : (2*P.cost x+∑ o, P.prob x o*s o)/(1/2:ℝ) ≤
      2*(32*generalEventSearchConstant F+eventSearchValidityConstant D)*Real.sqrt (J.length:ℝ) := by
    have hc := generalEventSearch_cost F J hhi 0 x
    simp only [s,← Finset.sum_mul,P.sum_prob,one_mul]
    dsimp [P] at *
    norm_num at hc ⊢
    linarith
  have h := hasDual_of_valid_preparation P (generalEventSearchSpec q J hhi)
    (eventSearchValid q J hhi) s (by norm_num : (0:ℝ)<1/2) hs
    (eventSearchValid_hasDual D J hhi)
    (fun o x y hx hy => (of_decide_eq_true hx).trans (of_decide_eq_true hy).symm) hb
  convert h using 1
  unfold finderDualConstant
  ring

end MonoidProduct.FixedHeight.GeneralTerminal
