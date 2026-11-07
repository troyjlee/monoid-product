import MonoidProduct.Dyck.FixedHeight.M3BoundedTerminalDual
import MonoidProduct.Dyck.M2.ResetTerminalPreparation

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Native finite preparations for the unconditional capped M₃ evaluator -/
namespace MonoidProduct.FixedHeight
open QuantumQueryComplexity MonoidProduct.Infix.CappedQueryStopped

/-- Empty or reversed hosts contain no level-two event and have identity product. -/
theorem boundedTerminalProduct_empty {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n)
    (hJ : J.hi ≤ J.lo) (x : Word n) : boundedTerminalProduct M J hhi x =
      if 0 < M then some 1 else none := by
  have hc : levelTwoCount (M2.extendWord x) J = 0 := by
    apply (levelTwoCount_zero_iff _ _).mpr
    rintro ⟨e,he,hlo,hhi'⟩
    have := event_start_le_finish he
    omega
  rw [boundedTerminalProduct_eq,hc,physicalProduct_empty _ _ _ hJ]

/-- Uniform native-query multiplier for a fixed public count cap. -/
noncomputable def boundedTerminalPreparationConstant (M : ℕ) : ℝ :=
  8192*(1+boundedTerminalConstant M)

/-- Native physical capped evaluation succeeds on every input, including overflow,
and has root cost even at physical length zero. -/
theorem exists_boundedTerminalPreparation {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n) :
    ∃ P : Preparation (Fin n) M2.LazyLetter (Option (DyckNF 3)),
      (∀ x, P.cost x ≤ boundedTerminalPreparationConstant M*Real.sqrt (J.length:ℝ)) ∧
      ∀ x, 1-(1/16:ℝ) ≤ P.prob x (boundedTerminalProduct M J hhi x) := by
  classical
  by_cases hL : J.length = 0
  · have hJ : J.hi ≤ J.lo := by dsimp [M2.Window.length] at hL; omega
    refine ⟨Preparation.pure (if 0<M then some 1 else none),?_,?_⟩
    · intro x
      change 0 ≤ _
      simp [hL]
    · intro x
      rw [boundedTerminalProduct_empty M J hhi hJ x,Preparation.pure_prob,if_pos rfl]
      norm_num
  · have hs : 1 ≤ Real.sqrt (J.length:ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hL))
    have h := boundedTerminalProduct_hasDual M J hhi
    obtain ⟨P,hcost,hcorrect⟩ := M2.exists_lazy_preparation_of_hasDual h.nonneg h
    refine ⟨P,fun x => (hcost x).trans ?_,hcorrect⟩
    unfold boundedTerminalPreparationConstant
    nlinarith

/-- The selected native finite capped M₃ evaluator. -/
noncomputable def boundedTerminalPreparation {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n) :
    Preparation (Fin n) M2.LazyLetter (Option (DyckNF 3)) :=
  (exists_boundedTerminalPreparation M J hhi).choose

/-- All physical inputs satisfy the fixed-cap root-query estimate. -/
theorem boundedTerminalPreparation_cost {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n)
    (x : Word n) : (boundedTerminalPreparation M J hhi).cost x ≤
      boundedTerminalPreparationConstant M*Real.sqrt (J.length:ℝ) :=
  (exists_boundedTerminalPreparation M J hhi).choose_spec.1 x

/-- The native evaluator returns the exact capped value with probability at least 15/16. -/
theorem boundedTerminalPreparation_correct {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n)
    (x : Word n) : 1-(1/16:ℝ) ≤
      (boundedTerminalPreparation M J hhi).prob x (boundedTerminalProduct M J hhi x) :=
  (exists_boundedTerminalPreparation M J hhi).choose_spec.2 x

/-- Every input below the fixed event cap gets its actual complete M₃ product. -/
theorem boundedTerminalPreparation_small {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n)
    (x : Word n) (hsmall : levelTwoCount (M2.extendWord x) J < M) :
    1-(1/16:ℝ) ≤ (boundedTerminalPreparation M J hhi).prob x
      (some (physicalProduct 3 (M2.extendWord x) J)) := by
  simpa only [boundedTerminalProduct_eq,if_pos hsmall] using
    boundedTerminalPreparation_correct M J hhi x

end MonoidProduct.FixedHeight
