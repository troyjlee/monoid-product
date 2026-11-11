import MonoidProduct.Tropical.ParametricRootComposition
import MonoidProduct.Tropical.ParametricRecursiveProfile

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Actual arbitrary-width strict threshold factors and bounded-error query extraction. -/
namespace MonoidProduct.Tropical.LocalQuery.ParametricThresholdDyadic
open QuantumQueryComplexity DyadicNode ExactHistory ParametricRootComposition
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  {L k : ℕ} (H : WidthParametricPayload.SmallerOutput S k)
  (D : WidthParametricPayload.PathReadout H) {letter : S → TMat (k + 4)}

/-- Explicit dyadic threshold coefficient, including paid root discovery,
physical-path recursion, and the final factor-two output mask. -/
noncomputable def dualConstant : ℝ := 81894400328 * H.coefficient

/-- The explicit arbitrary-width threshold coefficient is nonnegative. -/
theorem dualConstant_nonneg : 0 ≤ dualConstant H := by
  unfold dualConstant
  exact mul_nonneg (by norm_num) H.nonneg

include D

/-- Every pure arbitrary-width word has actual strict-threshold factors with a
square-root pointwise profile. Root discovery supplies all promises required by
the physical-path recursion; no local-factor or recursive-profile premise remains. -/
theorem profile (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) :
    HasProfile read (fun x => threshold letter τ (read x))
      (fun _ => dualConstant H * Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  classical
  have hK := H.nonneg
  have hp := threshold_profile D hL read τ
    (fun _ => 40947200000 * H.coefficient *
      Real.sqrt ((2 ^ L : ℕ) : ℝ)) (fun _ => by positivity)
    (fun a hn q hq => ParametricRecursiveProfile.root_profile H hL
      (fun x : Fiber D read τ a => read x.val) τ (positive D hL read τ a hn)
      q (last D hL read τ a q hq))
  exact hp.mono (fun _ => le_of_eq (by unfold dualConstant; ring))

/-- Uniform finite dual factors for the strict full-word arbitrary-width threshold,
on any finite original input promise and the unchanged original query oracle. -/
theorem hasDualOn (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) :
    HasDualOn read (fun x => threshold letter τ (read x))
      (dualConstant H * Real.sqrt ((2 ^ L : ℕ) : ℝ)) :=
  (profile H D hL read τ).hasDualOn (fun _ => le_rfl)

/-- Native bounded-error quantum queries for the pure arbitrary-width strict
threshold, with no alphabet-cardinality term and no recursive premise. -/
theorem qQueryOn_upper (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) :
    (qQueryOn read (fun x => threshold letter τ (read x)) (1 / 3) : ℝ) ≤
      uniformExtractionConstant *
        (1 + dualConstant H * Real.sqrt ((2 ^ L : ℕ) : ℝ)) :=
  qQueryOn_third_le_of_hasDualOn_uniform (hasDualOn H D hL read τ)
    (mul_nonneg (dualConstant_nonneg H) (Real.sqrt_nonneg _))

end MonoidProduct.Tropical.LocalQuery.ParametricThresholdDyadic
