import MonoidProduct.Dyck.FixedHeight.GeneralTerminalDual
import MonoidProduct.Dyck.M2.ResetTerminalPreparation

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Native finite preparations for the lower-height conditional capped M_(q+1) evaluator -/
namespace MonoidProduct.FixedHeight.GeneralTerminal
variable {q : ℕ}
open QuantumQueryComplexity MonoidProduct.Infix.CappedQueryStopped

/-- Empty or reversed hosts contain no level-q event and have identity product. -/
theorem boundedTerminalProduct_empty (hq : 0 < q) {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n)
    (hJ : J.hi ≤ J.lo) (x : Word n) : boundedTerminalProduct q M J hhi x =
      if 0 < M then some 1 else none := by
  have hc : eventLevelCount q (M2.extendWord x) J = 0 := by
    apply (eventLevelCount_zero_iff (q := q) _ _).mpr
    rintro ⟨e,he,hlo,hhi'⟩
    have := event_start_le_finish he
    omega
  rw [boundedTerminalProduct_eq hq,hc,physicalProduct_empty _ _ _ hJ]

/-- Uniform native-query multiplier for a fixed public count cap. -/
noncomputable def boundedTerminalPreparationConstant (F : NativeBlockFamily q) (D : LowerProductDual q) (M : ℕ) : ℝ :=
  8192*(1+boundedTerminalConstant F D M)

/-- Native physical capped evaluation succeeds on every input, including overflow,
and has root cost even at physical length zero. -/
theorem exists_boundedTerminalPreparation (hq : 0 < q) (F : NativeBlockFamily q) (D : LowerProductDual q) {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n) :
    ∃ P : Preparation (Fin n) M2.LazyLetter (Option (DyckNF (q+1))),
      (∀ x, P.cost x ≤ boundedTerminalPreparationConstant F D M*Real.sqrt (J.length:ℝ)) ∧
      ∀ x, 1-(1/16:ℝ) ≤ P.prob x (boundedTerminalProduct q M J hhi x) := by
  classical
  by_cases hL : J.length = 0
  · have hJ : J.hi ≤ J.lo := by dsimp [M2.Window.length] at hL; omega
    refine ⟨Preparation.pure (if 0<M then some 1 else none),?_,?_⟩
    · intro x
      change 0 ≤ _
      simp [hL]
    · intro x
      rw [boundedTerminalProduct_empty hq M J hhi hJ x,Preparation.pure_prob,if_pos rfl]
      norm_num
  · have hs : 1 ≤ Real.sqrt (J.length:ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hL))
    have h := boundedTerminalProduct_hasDual F D M J hhi
    obtain ⟨P,hcost,hcorrect⟩ := M2.exists_lazy_preparation_of_hasDual h.nonneg h
    refine ⟨P,fun x => (hcost x).trans ?_,hcorrect⟩
    unfold boundedTerminalPreparationConstant
    nlinarith

/-- The selected native finite capped M_(q+1) evaluator. -/
noncomputable def boundedTerminalPreparation (hq : 0 < q) (F : NativeBlockFamily q) (D : LowerProductDual q) {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n) :
    Preparation (Fin n) M2.LazyLetter (Option (DyckNF (q+1))) :=
  (exists_boundedTerminalPreparation hq F D M J hhi).choose

/-- All physical inputs satisfy the fixed-cap root-query estimate. -/
theorem boundedTerminalPreparation_cost (hq : 0 < q) (F : NativeBlockFamily q) (D : LowerProductDual q) {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n)
    (x : Word n) : (boundedTerminalPreparation hq F D M J hhi).cost x ≤
      boundedTerminalPreparationConstant F D M*Real.sqrt (J.length:ℝ) :=
  (exists_boundedTerminalPreparation hq F D M J hhi).choose_spec.1 x

/-- The native evaluator returns the exact capped value with probability at least 15/16. -/
theorem boundedTerminalPreparation_correct (hq : 0 < q) (F : NativeBlockFamily q) (D : LowerProductDual q) {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n)
    (x : Word n) : 1-(1/16:ℝ) ≤
      (boundedTerminalPreparation hq F D M J hhi).prob x (boundedTerminalProduct q M J hhi x) :=
  (exists_boundedTerminalPreparation hq F D M J hhi).choose_spec.2 x

/-- Every input below the fixed event cap gets its actual complete M_(q+1) product. -/
theorem boundedTerminalPreparation_small (hq : 0 < q) (F : NativeBlockFamily q) (D : LowerProductDual q) {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n)
    (x : Word n) (hsmall : eventLevelCount q (M2.extendWord x) J < M) :
    1-(1/16:ℝ) ≤ (boundedTerminalPreparation hq F D M J hhi).prob x
      (some (physicalProduct (q+1) (M2.extendWord x) J)) := by
  simpa only [boundedTerminalProduct_eq hq,if_pos hsmall] using
    boundedTerminalPreparation_correct hq F D M J hhi x

/-- The capped recursion coefficient is linear in its lower-height resources;
the exponential depends only on the public count cap, not on height or length. -/
theorem boundedTerminalConstant_le (F : NativeBlockFamily q) (D : LowerProductDual q) (M : ℕ) :
    boundedTerminalConstant F D M ≤
      (2 * finderDualConstant F D + 8 * D.coefficient) * (5:ℝ)^M := by
  have ha : 0 ≤ 2 * finderDualConstant F D + 8 * D.coefficient := by
    positivity [finderDualConstant_pos F D, D.nonneg]
  induction M with
  | zero => simp only [boundedTerminalConstant, pow_zero, mul_one]; exact ha
  | succ M ih =>
    have hp : (1:ℝ) ≤ 5^M := one_le_pow₀ (by norm_num)
    rw [boundedTerminalConstant, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hp ha]

/-- Fixing the terminal count cap at at most 512 gives an absolute multiplier
of the lower native and dual coefficients. No height-dependent cap is used. -/
theorem boundedTerminalConstant_le_fixed (F : NativeBlockFamily q) (D : LowerProductDual q)
    (M : ℕ) (hM : M ≤ 512) :
    boundedTerminalConstant F D M ≤
      (10600 * (F.coefficient + D.coefficient + 1)) * (5:ℝ)^512 := by
  apply (boundedTerminalConstant_le F D M).trans
  have hcoef : 2 * finderDualConstant F D + 8 * D.coefficient ≤
      10600 * (F.coefficient + D.coefficient + 1) := by
    unfold finderDualConstant generalEventSearchConstant eventSearchValidityConstant eventValidityConstant
    nlinarith [F.nonneg, D.nonneg]
  exact mul_le_mul hcoef (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) hM)
    (by positivity) (by positivity [F.nonneg,D.nonneg])

/-- Native terminal cost is linear in lower-height resources at every fixed cap
up to 512, with a completely explicit absolute multiplier. -/
theorem boundedTerminalPreparationConstant_le_fixed (F : NativeBlockFamily q)
    (D : LowerProductDual q) (M : ℕ) (hM : M ≤ 512) :
    boundedTerminalPreparationConstant F D M ≤
      (8192 * 10601 * (5:ℝ)^512) * (F.coefficient + D.coefficient + 1) := by
  have h := boundedTerminalConstant_le_fixed F D M hM
  have hp : (1:ℝ) ≤ 5^512 := one_le_pow₀ (by norm_num)
  have hc : 1 ≤ F.coefficient + D.coefficient + 1 := by linarith [F.nonneg,D.nonneg]
  have hh := mul_le_mul hp hc (by norm_num : (0:ℝ) ≤ 1) (by positivity)
  unfold boundedTerminalPreparationConstant
  calc
    _ ≤ 8192 * ((5:ℝ)^512 * (F.coefficient + D.coefficient + 1) +
        10600 * (F.coefficient + D.coefficient + 1) * (5:ℝ)^512) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (by simpa only [one_mul] using hh) h
    _ = _ := by ring

end MonoidProduct.FixedHeight.GeneralTerminal
