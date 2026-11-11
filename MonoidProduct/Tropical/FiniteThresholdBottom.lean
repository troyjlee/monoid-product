import MonoidProduct.Tropical.PaidThresholdAllLengths

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Missing-value tests from uniform real threshold factors
A finite input domain has a public lower floor for all its finite output values.
The floor depends on the whole specified function, never on the queried input.
This nonuniform finite-alphabet construction introduces neither a numerical
search nor a promise-membership query, and makes no preprocessing-time claim.
-/
namespace MonoidProduct.Tropical.FiniteThresholdBottom
open QuantumQueryComplexity ExactHistory
open scoped BigOperators
variable {X I S : Type} [Fintype X] [Fintype I] [DecidableEq S]

/-- An input-independent strict lower floor for a function's finite values.
Bottom outputs contribute zero to this finite public sum. -/
noncomputable def lowerFloor (f : X → Trop) : ℝ :=
  -(∑ x, |WithBot.unbotD 0 (f x)|) - 1

/-- Every finite output is strictly above the chosen public real floor. -/
theorem lowerFloor_lt (f : X → Trop) (x : X) (hx : f x ≠ ⊥) :
    (lowerFloor f : Trop) < f x := by
  classical
  have hs : |WithBot.unbotD 0 (f x)| ≤ ∑ y, |WithBot.unbotD 0 (f y)| :=
    Finset.single_le_sum (fun y _ => abs_nonneg (WithBot.unbotD 0 (f y))) (Finset.mem_univ x)
  cases he : f x using WithBot.recBotCoe with
  | bot => exact (hx he).elim
  | coe a =>
      simp only [he, WithBot.unbotD_coe] at hs
      apply WithBot.coe_lt_coe.mpr
      unfold lowerFloor
      linarith [neg_abs_le a]

/-- Testing at the public real floor is exactly finite-output existence. -/
theorem lowerFloor_iff (f : X → Trop) (x : X) :
    (lowerFloor f : Trop) < f x ↔ (⊥ : Trop) < f x := by
  constructor
  · intro h
    exact lt_of_le_of_lt bot_le h
  · intro h
    exact lowerFloor_lt f x (ne_of_gt h)

open Classical in
/-- Uniform real-threshold factors extend to every tropical incumbent, including
bottom, without any output-mask cost or input-dependent threshold advice. -/
theorem profile (read : X → I → S) (f : X → Trop) (c : X → ℝ)
    (realTests : ∀ τ : ℝ, HasProfile read (fun x => decide ((τ : Trop) < f x)) c)
    (t : Trop) : HasProfile read (fun x => decide (t < f x)) c := by
  classical
  cases t using WithBot.recBotCoe with
  | bot =>
      apply (realTests (lowerFloor f)).ofKer
      intro x y
      simp only [lowerFloor_iff]
  | coe a => exact realTests a

variable [Fintype S] [DecidableEq X] {n : ℕ} {letter : S → TMat 4}

open Classical in
/-- The actual width-four strict comparison against any tropical incumbent has
the proved square-root profile, including finite-path existence at bottom. -/
theorem widthFour_profile (hL : ∀ s, IsPure (letter s))
    (read : X → Fin n → S) (t : Trop) :
    HasProfile read (fun x => decide (t < linProd letter n (read x) 0 3))
      (fun _ => LocalQuery.PaidThresholdAllLengths.dualConstant * Real.sqrt n) := by
  apply profile read (fun x => linProd letter n (read x) 0 3)
  intro τ
  exact LocalQuery.PaidThresholdAllLengths.profile hL read τ

open Classical in
/-- Uniform full-word factors for the incumbent test used by the actual scalar
optimizer. The finite-input floor is fixed before the oracle is queried. -/
theorem widthFour_hasDual (hL : ∀ s, IsPure (letter s)) (n : ℕ) (t : Trop) :
    HasDual (fun x : Fin n → S => decide (t < linProd letter n x 0 3))
      (LocalQuery.PaidThresholdAllLengths.dualConstant * Real.sqrt n) := by
  exact HasDual.of_hasDualOn_id ((widthFour_profile hL id t).hasDualOn (fun _ => le_rfl))

end MonoidProduct.Tropical.FiniteThresholdBottom
