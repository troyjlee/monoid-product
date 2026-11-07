import MonoidProduct.Infix.CappedQueryAdaptive
import MonoidProduct.Infix.CappedQueryRestriction

/-!
# Probability and cost tools for certified adaptive preparations

These elementary rules retain the concrete `Preparation` object and its exact
conditional probability and expected-cost laws.
-/
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.ColoredInversion

open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

variable {I S O R : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R]

/-- Every positive-probability adaptive output has a positive-probability first
label and a positive-probability continuation output. -/
theorem bind_support (P : Preparation I S O) (Q : O → Preparation I S R)
    (x : I → S) (r : R) (hr : 0 < (P.bind Q).prob x r) :
    ∃ o, 0 < P.prob x o ∧ 0 < (Q o).prob x r := by
  rw [bind_prob] at hr
  obtain ⟨o, _, ho⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun o _ => mul_nonneg (P.prob_nonneg x o) ((Q o).prob_nonneg x r))).mp hr
  have hP := P.prob_nonneg x o
  have hQ := (Q o).prob_nonneg x r
  refine ⟨o, ?_, ?_⟩ <;> nlinarith

/-- A single known good intermediate label suffices for the usual additive
error bound, with no independence assumption beyond the adaptive law. -/
theorem bind_correct_of_label (P : Preparation I S O) (Q : O → Preparation I S R)
    (x : I → S) (o : O) (r : R) {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hP : 1 - ε ≤ P.prob x o) (hQ : 1 - δ ≤ (Q o).prob x r) :
    1 - ε - δ ≤ (P.bind Q).prob x r := by
  rw [bind_prob]
  have hterm : P.prob x o * (Q o).prob x r ≤
      ∑ a, P.prob x a * (Q a).prob x r :=
    Finset.single_le_sum (fun a _ => mul_nonneg (P.prob_nonneg x a) ((Q a).prob_nonneg x r))
      (Finset.mem_univ o)
  have hp := P.prob_nonneg x o
  have hp' := P.prob_le_one x o
  have hm₁ := mul_nonneg hp (sub_nonneg.mpr hQ)
  have hm₂ := mul_nonneg hδ (sub_nonneg.mpr hp')
  nlinarith

/-- Uniform continuation caps add to the first preparation's cap. -/
theorem bind_cost_le (P : Preparation I S O) (Q : O → Preparation I S R)
    (x : I → S) {C D : ℝ} (hP : P.cost x ≤ C) (hQ : ∀ o, (Q o).cost x ≤ D) :
    (P.bind Q).cost x ≤ C + D := by
  rw [bind_cost]
  have hs : (∑ o, P.prob x o * (Q o).cost x) ≤ ∑ o, P.prob x o * D :=
    Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hQ o) (P.prob_nonneg x o)
  rw [← Finset.sum_mul, P.sum_prob, one_mul] at hs
  linarith

/-- Positive-probability deterministic returns equal the selected label. -/
theorem pure_support (o r : O) (x : I → S) (h : 0 < (Preparation.pure o).prob x r) : o = r := by
  rw [pure_prob] at h
  split_ifs at h with he
  · exact he
  · linarith

/-- Each balanced binary-search child contracts square-root size by a fixed
factor, even when an odd interval is rounded upward. -/
theorem sqrt_three_quarters_le {u w : ℕ} (h : 4 * u ≤ 3 * w) :
    Real.sqrt (u : ℝ) ≤ (7 / 8 : ℝ) * Real.sqrt w := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hr : (4 : ℝ) * u ≤ 3 * w := by exact_mod_cast h
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  nlinarith [Nat.cast_nonneg w (α := ℝ)]

/-- A positive-probability relabeled outcome comes from an actual supported label. -/
theorem relabel_support (P : Preparation I S O) (f : O → R)
    (x : I → S) (r : R) (hr : 0 < (P.relabel f).prob x r) :
    ∃ o, 0 < P.prob x o ∧ f o = r := by
  rw [relabel_prob] at hr
  obtain ⟨o, _, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr.ne'
  split_ifs at ho with he
  · exact ⟨o, lt_of_le_of_ne (P.prob_nonneg x o) (Ne.symm ho), he⟩
  · exact (ho rfl).elim

/-- Expected value of a finite readout under its actual measured law. -/
def prepExpectation (P : Preparation I S O) (x : I → S) (f : O → ℝ) : ℝ :=
  ∑ o, P.prob x o * f o

/-- Adaptive expectation obeys the exact conditional expectation identity. -/
theorem prepExpectation_bind (P : Preparation I S O) (Q : O → Preparation I S R)
    (x : I → S) (f : R → ℝ) :
    prepExpectation (P.bind Q) x f =
      ∑ o, P.prob x o * prepExpectation (Q o) x f := by
  simp only [prepExpectation, bind_prob, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- Relabeling pushes the expected readout through the label map. -/
theorem prepExpectation_relabel (P : Preparation I S O) (g : O → R)
    (x : I → S) (f : R → ℝ) :
    prepExpectation (P.relabel g) x f = prepExpectation P x (f ∘ g) := by
  simp only [prepExpectation, relabel_prob, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- A deterministic output has its deterministic expected value. -/
theorem prepExpectation_pure (o : O) (x : I → S) (f : O → ℝ) :
    prepExpectation (Preparation.pure o) x f = f o := by
  simp [prepExpectation, pure_prob]

/-- A pointwise bound only needs to hold on positive-probability outcomes. -/
theorem prepExpectation_le_of_support (P : Preparation I S O) (x : I → S)
    (f : O → ℝ) (c : ℝ) (hc : ∀ o, 0 < P.prob x o → f o ≤ c) :
    prepExpectation P x f ≤ c := by
  have hs : prepExpectation P x f ≤ ∑ o, P.prob x o * c := by
    apply Finset.sum_le_sum
    intro o _
    by_cases ho : P.prob x o = 0
    · simp only [ho, zero_mul, le_refl]
    · exact mul_le_mul_of_nonneg_left (hc o (lt_of_le_of_ne (P.prob_nonneg x o) (Ne.symm ho)))
        (P.prob_nonneg x o)
  rw [← Finset.sum_mul, P.sum_prob, one_mul] at hs
  exact hs

/-- A good continuation on every supported `some` label loses only the initial
`none` probability; its continuation on `none` may be arbitrary. -/
theorem bind_prob_ge_except_none {T : Type} [Fintype T] [DecidableEq T]
    (P : Preparation I S (Option T)) (Q : Option T → Preparation I S R)
    (x : I → S) (r : R) (g : ℝ)
    (hgood : ∀ o, 0 < P.prob x (some o) → g ≤ (Q (some o)).prob x r) :
    g * (1 - P.prob x none) ≤ (P.bind Q).prob x r := by
  rw [bind_prob, Fintype.sum_option]
  have hs := P.sum_prob x
  rw [Fintype.sum_option] at hs
  have hsum : (∑ o, P.prob x (some o) * g) ≤
      ∑ o, P.prob x (some o) * (Q (some o)).prob x r := by
    apply Finset.sum_le_sum
    intro o _
    by_cases ho : P.prob x (some o) = 0
    · simp only [ho, zero_mul, le_refl]
    · exact mul_le_mul_of_nonneg_left
        (hgood o (lt_of_le_of_ne (P.prob_nonneg x (some o)) (Ne.symm ho)))
        (P.prob_nonneg x (some o))
  rw [← Finset.sum_mul] at hsum
  have hn := mul_nonneg (P.prob_nonneg x none) ((Q none).prob_nonneg x r)
  have he : (∑ o, P.prob x (some o)) = 1 - P.prob x none := by linarith
  rw [he] at hsum
  nlinarith

end MonoidProduct.ColoredInversion
