import MonoidProduct.Dyck.M2.EligibleCodeWindow
import MonoidProduct.Dyck.M2.PhysicalSuccessor
import MonoidProduct.Infix.SquareRootUpperBound

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Square-root duals for total eligible-reset detection

The detector is valid on every input, including words with arbitrary blockers.
The public eligibility set only changes the known local letter maps. Virtual
queries use the physical word once, and shared-input composition charges cost
two even when its three slots refer to the same physical input coordinate.
-/

namespace MonoidProduct.M2
open QuantumQueryComplexity

/-- A virtual slot reads at most one physical input coordinate. -/
theorem windowCode_coord_hasDual (n : ℕ) (J : Window) (S : Finset ℕ) (b : Bool)
    (q : Fin (3 * J.length)) :
    HasDual (fun x : Fin n → LazyLetter => windowCode J S b (extendWord x) q) 2 := by
  unfold windowCode eligibleWord eligibleCodeAt
  by_cases hq : J.lo + q.val / 3 < n
  · simp only [extendWord, dite_eq_left hq]
    exact hasDual_ofCoord (⟨J.lo + q.val / 3, hq⟩ : Fin n) (fun a =>
      eligibleBlock (decide (q.val / 3 ∈ localEligible J S)) b a
        ⟨q.val % 3, Nat.mod_lt _ (by omega)⟩)
  · simp only [extendWord, dite_eq_right hq]
    exact (hasDual_const (fun _ _ => rfl)).mono (by norm_num)

/-- One signed reset detector from any clean-infix dual. -/
theorem windowSigned_hasDual_of_infix (n : ℕ) (J : Window) (S : Finset ℕ) (b : Bool)
    {c : ℝ} (h : HasDual (Infix.inf (3 * J.length)) c) :
    HasDual (fun x : Fin n → LazyLetter =>
      Infix.inf (3 * J.length) (windowCode J S b (extendWord x))) (2 * c) := by
  exact (h.weighted_const (c₀ := 2) (by norm_num)).composeShared
    (fun _ => by norm_num) (windowCode_coord_hasDual n J S b)

/-- Both signs together: a total detector for eligible physical resets. -/
theorem windowReset_hasDual_of_infix (n : ℕ) (J : Window) (S : Finset ℕ)
    {c : ℝ} (h : HasDual (Infix.inf (3 * J.length)) c) :
    HasDual (fun x : Fin n → LazyLetter => windowResetTest J S (extendWord x)) (8 * c) := by
  have hg := HasDual.combine (fun z : Bool → Bool => z false || z true)
    (c := fun _ => 2 * c) (fun _ => mul_nonneg (by norm_num) h.nonneg)
    (windowSigned_hasDual_of_infix n J S · h)
  convert hg using 1 <;> simp [windowResetTest] <;> ring

private theorem triple_sqrt_le (L : ℕ) :
    Real.sqrt ((3 * L : ℕ) : ℝ) ≤ 2 * Real.sqrt (L : ℝ) := by
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) L)
  have ht := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (3 * L))
  push_cast at ht ⊢
  nlinarith [Real.sqrt_nonneg (L : ℝ), Real.sqrt_nonneg (3 * (L : ℝ))]

/-- A conditional square-root bound, with physical rather than eligible length. -/
theorem windowReset_hasDual_sqrt_of_infix (n : ℕ) (J : Window) (S : Finset ℕ)
    (A : ℝ) (hA : 0 ≤ A)
    (h : HasDual (Infix.inf (3 * J.length)) (A * Real.sqrt ((3 * J.length : ℕ) : ℝ))) :
    HasDual (fun x : Fin n → LazyLetter => windowResetTest J S (extendWord x))
      ((16 * A) * Real.sqrt (J.length : ℝ)) := by
  apply (windowReset_hasDual_of_infix n J S h).mono
  have := mul_le_mul_of_nonneg_left (triple_sqrt_le J.length) hA
  nlinarith

/-- Explicit constant for total eligible-reset detection. -/
def eligibleResetSqrtConstant : ℝ := 16 * Infix.infixSqrtConstant

/-- Unconditional square-root dual for detecting any eligible reset. -/
theorem windowReset_hasDual_sqrt (n : ℕ) (J : Window) (S : Finset ℕ) :
    HasDual (fun x : Fin n → LazyLetter => windowResetTest J S (extendWord x))
      (eligibleResetSqrtConstant * Real.sqrt (J.length : ℝ)) := by
  exact windowReset_hasDual_sqrt_of_infix n J S Infix.infixSqrtConstant
    (by norm_num [Infix.infixSqrtConstant]) (Infix.hasDual_inf_sqrt _)

/-- Native bounded-error query bound for the total detector. -/
theorem windowReset_qQuery_sqrt (n : ℕ) (J : Window) (S : Finset ℕ) :
    (qQuery (fun x : Fin n → LazyLetter => windowResetTest J S (extendWord x)) (1 / 3) : ℝ) ≤
      uniformExtractionConstant * (1 + eligibleResetSqrtConstant * Real.sqrt (J.length : ℝ)) := by
  exact qQueryOn_third_le_of_hasDualOn_uniform (windowReset_hasDual_sqrt n J S).hasDualOn
    (by unfold eligibleResetSqrtConstant Infix.infixSqrtConstant; positivity)

end MonoidProduct.M2
