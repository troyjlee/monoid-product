import MonoidProduct.Tropical.PaidThresholdPadding
import MonoidProduct.Tropical.PaidWidthFourThreshold
import QuantumQueryComplexity.Quantum.TreeSearch

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Unconditional original-oracle width-four threshold bounds at every length.
The dyadic theorem is instantiated with public identity letters; all artificial
positions are then removed from the dual vectors before quantum extraction. -/
namespace MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths
open QuantumQueryComplexity ExactHistory PaidThresholdPadding
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  {letter : S → TMat 4} {n : ℕ}

/-- Explicit length-independent coefficient for arbitrary-length dual factors. -/
noncomputable def dualConstant : ℝ := 2 * PaidWidthFourThreshold.dualConstant

/-- The arbitrary-length dual coefficient is nonnegative. -/
theorem dualConstant_nonneg : 0 ≤ dualConstant :=
  mul_nonneg (by norm_num) PaidWidthFourThreshold.dualConstant_nonneg

/-- Every pure width-four threshold has square-root-cost finite dual factors,
including the empty word. No generic width theorem or recursive premise is used. -/
theorem hasDual (hL : ∀ s, IsPure (letter s)) (τ : ℝ) (n : ℕ) :
    HasDual (threshold letter τ (n := n)) (dualConstant * Real.sqrt n) := by
  apply hasDual_all_lengths letter τ PaidWidthFourThreshold.dualConstant
    PaidWidthFourThreshold.dualConstant_nonneg
  intro L
  exact HasDual.of_hasDualOn_id
    (PaidWidthFourThreshold.hasDualOn (pure_optLetter hL) id τ)

/-- Original-input promises inherit a constant exact profile on precisely their
original word oracle; padded identity positions have already been discarded. -/
theorem profile (hL : ∀ s, IsPure (letter s))
    (read : X → Fin n → S) (τ : ℝ) :
    HasProfile read (fun x => threshold letter τ (read x))
      (fun _ => dualConstant * Real.sqrt n) :=
  HasProfile.of_hasDualOn ((hasDual hL τ n).hasDualOn.comap read)

/-- The uniform original-oracle dual bound for every finite input promise. -/
theorem hasDualOn (hL : ∀ s, IsPure (letter s))
    (read : X → Fin n → S) (τ : ℝ) :
    HasDualOn read (fun x => threshold letter τ (read x))
      (dualConstant * Real.sqrt n) :=
  (profile hL read τ).hasDualOn (fun _ => le_rfl)

/-- Homogeneous bounded-error quantum query bound for the actual global strict
width-four threshold at every word length, with no alphabet-size factor. -/
theorem qQueryOn_upper (hL : ∀ s, IsPure (letter s))
    (read : X → Fin n → S) (τ : ℝ) :
    (qQueryOn read (fun x => threshold letter τ (read x)) (1 / 3) : ℝ) ≤
      (16384 * dualConstant) * Real.sqrt n := by
  have hh := qQueryOn_third_le_of_hasDualOn_hom (hasDualOn hL read τ)
    (mul_nonneg dualConstant_nonneg (Real.sqrt_nonneg _))
  simpa only [mul_assoc] using hh

/-- The empty-word query complexity is exactly zero, even on an arbitrary
finite promise and without a purity assumption. -/
theorem qQueryOn_zero (letter : S → TMat 4) (read : X → Fin 0 → S) (τ : ℝ) :
    qQueryOn read (fun x => threshold letter τ (read x)) (1 / 3) = 0 := by
  apply qQueryOn_eq_zero_of_const read _ (by norm_num)
  intro x y
  rw [threshold_zero, threshold_zero]

end MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths
