import MonoidProduct.Tropical.PaidRootComposition
import MonoidProduct.Tropical.PaidRecursiveProfile

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Actual width-four strict threshold factors and bounded-error query extraction. -/
namespace MonoidProduct.Tropical.LocalQuery.PaidWidthFourThreshold
open QuantumQueryComplexity DyadicNode ExactHistory PaidRootComposition
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  {L : ℕ} {letter : S → TMat 4}

/-- Explicit dyadic threshold coefficient, including paid root discovery,
physical-path recursion, and the final factor-two output mask. -/
noncomputable def dualConstant : ℝ := 81894400328 * WidthThree.fullDualConstant

/-- The explicit width-four threshold coefficient is nonnegative. -/
theorem dualConstant_nonneg : 0 ≤ dualConstant := by
  unfold dualConstant
  exact mul_nonneg (by norm_num) WidthThree.fullDualConstant_nonneg

/-- Every pure width-four word has actual strict-threshold factors with a
square-root pointwise profile. Root discovery supplies all promises required by
the physical-path recursion; no local-factor or recursive-profile premise remains. -/
theorem profile (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) :
    HasProfile read (fun x => threshold letter τ (read x))
      (fun _ => dualConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  classical
  have hK := WidthThree.fullDualConstant_nonneg
  have hp := threshold_profile hL read τ
    (fun _ => 40947200000 * WidthThree.fullDualConstant *
      Real.sqrt ((2 ^ L : ℕ) : ℝ)) (fun _ => by positivity)
    (fun a hn q hq => PaidRecursiveProfile.root_profile hL
      (fun x : Fiber read τ a => read x.val) τ (positive hL read τ a hn)
      q (last hL read τ a q hq))
  exact hp.mono (fun _ => le_of_eq (by unfold dualConstant; ring))

/-- Uniform finite dual factors for the strict full-word width-four threshold,
on any finite original input promise and the unchanged original query oracle. -/
theorem hasDualOn (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) :
    HasDualOn read (fun x => threshold letter τ (read x))
      (dualConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ)) :=
  (profile hL read τ).hasDualOn (fun _ => le_rfl)

/-- Native bounded-error quantum queries for the pure width-four strict
threshold, with no alphabet-cardinality term and no recursive premise. -/
theorem qQueryOn_upper (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) :
    (qQueryOn read (fun x => threshold letter τ (read x)) (1 / 3) : ℝ) ≤
      uniformExtractionConstant *
        (1 + dualConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ)) :=
  qQueryOn_third_le_of_hasDualOn_uniform (hasDualOn hL read τ)
    (mul_nonneg dualConstant_nonneg (Real.sqrt_nonneg _))

end MonoidProduct.Tropical.LocalQuery.PaidWidthFourThreshold
