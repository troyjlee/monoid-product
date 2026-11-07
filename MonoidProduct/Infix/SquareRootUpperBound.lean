import MonoidProduct.Infix.ConcreteSeparatorCost
import MonoidProduct.Infix.ConcreteSeparatorProgress
import MonoidProduct.Infix.SquareRootReduction
import Mathlib.Analysis.Asymptotics.Defs

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Unconditional square-root quantum query bounds

Theorem `infix-sqrt` of constant.tex, Section 3.5, is proved here with an explicit
(nonoptimized) constant. The capped verified separator, weighted validity
charge, purification, concrete child factors, and strong-induction profile have
all been constructed. No separator, recursive-factor, or infix-bound premise
remains in the exported clean-infix and monoid-product theorems.
-/
namespace MonoidProduct.Infix
open QuantumQueryComplexity

/-- All local estimates for the actual finite separator, with fixed constants. -/
theorem concrete_separator_bounds {n : ℕ} (hn : 0 < n) :
    SeparatorBounds 128 (ConcreteSeparator.procedure hn) 10000000000 (1 / 4) (1 / 4) where
  success := ConcreteSeparatorProgress.procedure_success hn
  budget := ConcreteSeparator.procedure_budget hn
  no_small_split := ConcreteSeparator.no_small_split hn
  progress := ConcreteSeparatorProgress.procedure_progress hn

/-- Explicit clean-infix dual coefficient from the proved separator and profile.
This large coefficient is chosen for transparency, not optimized constants. -/
def infixSqrtConstant : ℝ := 16040000000002

/-- The complete clean-infix square-root dual, for every physical input length. -/
theorem hasDual_inf_sqrt (n : ℕ) :
    HasDual (inf n) (infixSqrtConstant * Real.sqrt (n : ℝ)) := by
  have h := hasDual_inf_sqrt_of_preparations 128 10000000000 (1 / 4) (1 / 4)
    (by omega) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hn => ⟨ConcreteSeparator.procedure hn, concrete_separator_bounds hn⟩) n
  norm_num [infixSqrtConstant] at h ⊢
  exact h

/-- Uniform square-root dual for every fixed finite Rees monoid. -/
theorem hasDual_wordProd_rees_sqrt {I Λ : Type} [Fintype I] [DecidableEq I]
    [Fintype Λ] [DecidableEq Λ] (P : Λ → I → Bool) (n : ℕ) :
    HasDual (fun w : Fin n → Rees1 P => wordProd (id : Rees1 P → Rees1 P) w)
      ((8 * (numZero P : ℝ) * infixSqrtConstant + 48) * Real.sqrt (n : ℝ)) :=
  hasDual_wordProd_rees_sqrt_of_infix n infixSqrtConstant (by norm_num [infixSqrtConstant])
    (hasDual_inf_sqrt (2 * n))

/-- Uniform extraction gives a native one-third-error quantum square-root bound
for every fixed finite Rees monoid, including the empty word. -/
theorem rees_qQuery_sqrt {I Λ : Type} [Fintype I] [DecidableEq I]
    [Fintype Λ] [DecidableEq Λ] (P : Λ → I → Bool) (n : ℕ) :
    (qQuery (fun w : Fin n → Rees1 P => wordProd (id : Rees1 P → Rees1 P) w)
      (1 / 3) : ℝ) ≤
      (8192 * (49 + 8 * (numZero P : ℝ) * infixSqrtConstant)) * Real.sqrt (n : ℝ) :=
  rees_qQuery_sqrt_of_infix n infixSqrtConstant (by norm_num [infixSqrtConstant])
    (hasDual_inf_sqrt (2 * n))

/-- Unconditional `O(√n)` quantum query upper bound for `A₂¹`. -/
theorem A2_qQuery_sqrt (n : ℕ) :
    (qQuery (fun w : Fin n → A2 => wordProd (id : A2 → A2) w) (1 / 3) : ℝ) ≤
      (8192 * (49 + 8 * infixSqrtConstant)) * Real.sqrt (n : ℝ) :=
  A2_qQuery_sqrt_of_infix n infixSqrtConstant (by norm_num [infixSqrtConstant])
    (hasDual_inf_sqrt (2 * n))

/-- Unconditional `O(√n)` quantum query upper bound for `B₂¹`. -/
theorem B2_qQuery_sqrt (n : ℕ) :
    (qQuery (fun w : Fin n → B2 => wordProd (id : B2 → B2) w) (1 / 3) : ℝ) ≤
      (8192 * (49 + 16 * infixSqrtConstant)) * Real.sqrt (n : ℝ) :=
  B2_qQuery_sqrt_of_infix n infixSqrtConstant (by norm_num [infixSqrtConstant])
    (hasDual_inf_sqrt (2 * n))

/-- The already formalized lower bound and new upper bound give an unconditional
square-root sandwich for `A₂¹`, valid at every length. -/
theorem A2_qQuery_sqrt_sandwich (n : ℕ) :
    (7 / 1376 : ℝ) * Real.sqrt n ≤
        (qQuery (fun w : Fin n → A2 => wordProd (id : A2 → A2) w) (1 / 3) : ℝ) ∧
      (qQuery (fun w : Fin n → A2 => wordProd (id : A2 → A2) w) (1 / 3) : ℝ) ≤
        (8192 * (49 + 8 * infixSqrtConstant)) * Real.sqrt n :=
  ⟨A2_qQuery_lower n, A2_qQuery_sqrt n⟩

/-- The already formalized lower bound and new upper bound give an unconditional
square-root sandwich for `B₂¹`, valid at every length. -/
theorem B2_qQuery_sqrt_sandwich (n : ℕ) :
    (7 / 1376 : ℝ) * Real.sqrt n ≤
        (qQuery (fun w : Fin n → B2 => wordProd (id : B2 → B2) w) (1 / 3) : ℝ) ∧
      (qQuery (fun w : Fin n → B2 => wordProd (id : B2 → B2) w) (1 / 3) : ℝ) ≤
        (8192 * (49 + 16 * infixSqrtConstant)) * Real.sqrt n :=
  ⟨B2_qQuery_lower n, B2_qQuery_sqrt n⟩

/-- The requested asymptotic statement for the native `A₂¹` query complexity. -/
theorem A2_qQuery_isBigO_sqrt :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (qQuery (fun w : Fin n → A2 => wordProd (id : A2 → A2) w) (1 / 3) : ℝ))
      (fun n : ℕ => Real.sqrt (n : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (8192 * (49 + 8 * infixSqrtConstant))
  apply Filter.Eventually.of_forall
  intro n
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_nonneg (Real.sqrt_nonneg _)] using A2_qQuery_sqrt n

/-- The requested asymptotic statement for the native `B₂¹` query complexity. -/
theorem B2_qQuery_isBigO_sqrt :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (qQuery (fun w : Fin n → B2 => wordProd (id : B2 → B2) w) (1 / 3) : ℝ))
      (fun n : ℕ => Real.sqrt (n : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (8192 * (49 + 16 * infixSqrtConstant))
  apply Filter.Eventually.of_forall
  intro n
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_nonneg (Real.sqrt_nonneg _)] using B2_qQuery_sqrt n

end MonoidProduct.Infix
