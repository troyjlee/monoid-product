import MonoidProduct.Infix.SeparatorValidity
import MonoidProduct.Infix.SeparatorRecursion
import MonoidProduct.Infix.CappedQueryAdaptive

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# From an operational separator to the recursive Gram data

A concrete finite retained-history preparation only needs its local probability
and expected-cost estimates. This file discharges every Gram, validity, and
purification obligation and passes the result to the well-founded recursion.
The inequalities in `SeparatorBounds` are proved for the assembled procedure
in `ConcreteSeparatorCost` and `ConcreteSeparatorProgress`, then discharged in
`SquareRootUpperBound`. They are ordinary explicit hypotheses of this reusable interface.
-/
namespace MonoidProduct.Infix
open QuantumQueryComplexity Purification CappedQueryStopped
open scoped Matrix

/-- The valid-output probability of a concrete separator preparation. -/
noncomputable def validMass {n : ℕ} (M : ℕ)
    (P : Preparation (Fin n) (Fin 3) (SeparatorLabel n)) (x : Word n) : ℝ :=
  ∑ p, if p.Valid M x then P.prob x p else 0

/-- Valid mass lies in the unit interval. -/
theorem validMass_mem_Icc {n : ℕ} (M : ℕ)
    (P : Preparation (Fin n) (Fin 3) (SeparatorLabel n)) (x : Word n) :
    0 ≤ validMass M P x ∧ validMass M P x ≤ 1 := by
  have hnorm := P.gram_data.2.2.1 x
  simp only [P.labelKernel_diag] at hnorm
  constructor
  · exact Finset.sum_nonneg (fun p _ => by split_ifs; exact P.prob_nonneg x p; exact le_rfl)
  · apply le_trans (Finset.sum_le_sum fun p _ => ?_) hnorm.le
    split_ifs
    · exact le_rfl
    · exact P.prob_nonneg x p

/-- Exactly the local operational estimates required of a separator. -/
structure SeparatorBounds {n : ℕ} (M : ℕ)
    (P : Preparation (Fin n) (Fin 3) (SeparatorLabel n)) (C δ g : ℝ) : Prop where
  /-- Uniform constant probability of a label whose verifier accepts. -/
  success : ∀ x, δ ≤ validMass M P x
  /-- Preparation and probability-weighted validity costs, together. -/
  budget : ∀ x, 2 * P.cost x + ∑ p, P.prob x p * validityCost M p ≤
    C * Real.sqrt ((n : ℝ) / ((twoCount x : ℝ) + 1))
  /-- The low-count branch cannot return any split, even erroneously. -/
  no_small_split : ∀ x, twoCount x < M → ∀ k, P.prob x (.SPLIT k) = 0
  /-- A constant unconditional probability of valid terminal or balanced output. -/
  progress : ∀ x, M ≤ twoCount x →
    g ≤ ∑ p, if p.Valid M x ∧ ProgressLabel x p then P.prob x p else 0

/-- Native preparation factors, exact validity duals, and geometric purification
construct the full local data used by the recursion. -/
theorem separatorData_of_preparation {n M : ℕ} (hM : 0 < M)
    (P : Preparation (Fin n) (Fin 3) (SeparatorLabel n)) {C δ g : ℝ}
    (hδ : 0 < δ) (h : SeparatorBounds M P C δ g) :
    Nonempty (SeparatorGramData n M (C / δ) g) := by
  classical
  let v : SeparatorLabel n → Word n → Bool := fun p x => decide (p.Valid M x)
  choose V hV hVR hVS using fun p => exists_validityGram (hasDual_labelValid hM p)
  have hdata := P.gram_data
  have hnorm := hdata.2.2.1
  have hvdiag (x : Word n) : labelGram P.labelKernel v true x x = validMass M P x := by
    simp only [labelGram, Matrix.sum_apply, restrictKernel, Matrix.of_apply,
      and_self, v, decide_eq_true_eq, Preparation.labelKernel_diag, validMass]
  have hsuccess (x : Word n) : δ ≤ labelGram P.labelKernel v true x x := by
    rw [hvdiag]
    exact h.success x
  have hbad (x : Word n) : labelGram P.labelKernel v false x x < 1 := by
    have he := labelGram_diag_add P.labelKernel v x
    rw [hnorm x] at he
    linarith [hsuccess x]
  obtain ⟨_, hunit, H, hH, hHR, hHS⟩ := purify_labels id v
    hdata.1 hdata.2.1 hV hδ hnorm hsuccess hdata.2.2.2.1
    hdata.2.2.2.2 hVR (fun p b x => hVS p b x)
  refine ⟨{
    mass := purifiedLabel P.labelKernel v
    prep := H
    mass_psd := purifiedLabel_posSemidef hdata.2.1 v hbad
    prep_psd := hH
    normalized := ?_
    supported := ?_
    prep_factor := ?_
    prep_load := ?_
    no_small_split := ?_
    progress := ?_
  }⟩
  · intro x
    have he := congrFun₂ (sum_purifiedLabel P.labelKernel v) x x
    simpa only [Matrix.sum_apply, hunit x] using he
  · intro p x y hne
    constructor
    · by_contra hx
      apply hne
      exact purifiedLabel_invalid P.labelKernel v p x y (by simp [v, hx])
    · by_contra hy
      apply hne
      simp [purifiedLabel, restrictKernel, Matrix.hadamard_apply, v, hy]
  · intro x y
    rw [hHR]
    have he := congrFun₂ (sum_purifiedLabel P.labelKernel v) x y
    simpa only [Matrix.sum_apply] using congrArg (fun z : ℝ => 1 - z) he.symm
  · intro b x
    apply (hHS b x).trans
    have he : (2 * P.cost x + ∑ p, P.labelKernel p x x * validityCost M p) / δ ≤
        (C / δ) * Real.sqrt ((n : ℝ) / ((twoCount x : ℝ) + 1)) := by
      simp only [P.labelKernel_diag]
      calc
        _ ≤ (C * Real.sqrt ((n : ℝ) / ((twoCount x : ℝ) + 1))) / δ :=
          div_le_div_of_nonneg_right (h.budget x) hδ.le
        _ = _ := by ring
    exact he
  · intro x hx k
    rw [purifiedLabel_diag P.labelKernel v hnorm]
    simp only [P.labelKernel_diag, h.no_small_split x hx k, zero_div, ite_self]
  · intro x hx
    apply (h.progress x hx).trans
    apply Finset.sum_le_sum
    intro p _
    rw [purifiedLabel_diag P.labelKernel v hnorm, hvdiag]
    simp only [P.labelKernel_diag]
    by_cases hv : p.Valid M x <;> by_cases hp : ProgressLabel x p
    · simp only [hv, hp, true_and, ite_true, v, decide_true]
      exact progress_mass_le_conditioned (P.prob_nonneg x p)
        (lt_of_lt_of_le hδ (h.success x)) (validMass_mem_Icc M P x).2
    · simp [hp]
    · simp [hv, hp, v]
    · simp [hp]

/-- End-to-end conditional interface: local operational separator estimates
suffice for the global square-root infix dual, with an explicit constant. -/
theorem hasDual_inf_sqrt_of_preparations (M : ℕ) (C δ g : ℝ)
    (hM : 128 ≤ M) (hC : 0 ≤ C) (hδ : 0 < δ) (hg : 0 < g)
    (hsep : ∀ n, 0 < n → ∃ P : Preparation (Fin n) (Fin 3) (SeparatorLabel n),
      SeparatorBounds M P C δ g) (n : ℕ) :
    HasDual (inf n) ((100 * (C / δ) / g + C / δ + 2) * Real.sqrt (n : ℝ)) := by
  apply hasDual_inf_sqrt_of_separatorData M (C / δ) g hM
    (div_nonneg hC hδ.le) hg
  intro l hl
  obtain ⟨P, hP⟩ := hsep l hl
  exact separatorData_of_preparation (by omega) P hδ hP

end MonoidProduct.Infix

