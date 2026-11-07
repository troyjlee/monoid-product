import MonoidProduct.Dyck.FixedHeight.M3FinalSamplerCharge

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact M₃ separator Grams from an actual finite physical preparation

This adapter constructs the query and label matrices. Its only remaining
hypotheses are the actual preparation's validity, progress and raw-charge
estimates, which the concrete final sampler must discharge.
-/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix Purification
open MonoidProduct.Infix.CappedQueryStopped
open scoped Matrix Classical

/-- The exact refined validity mass is the actual measured probability of a
true signed level-two hull or a correct bounded-count product terminal. -/
theorem m3FinalValidity_preparation_mass {n : ℕ} (M : ℕ)
    (P : Preparation (Fin n) M2.LazyLetter (M3.HullOutput n)) (x : Word n) :
    labelGram P.labelKernel (m3FinalValidity M) true x x =
      prepEventMass P x (fun o => m3FinalValidity M o x = true) := by
  simp only [labelGram, Matrix.sum_apply, restrictKernel, Matrix.of_apply,
    and_self, Preparation.labelKernel_diag, prepEventMass]
  apply Finset.sum_congr rfl
  intro o _
  by_cases h : m3FinalValidity M o x = true <;> simp [h]

/-- A finite physical procedure with proved raw validity, progress and charge
bounds supplies all local exact data required by the M₃ boundary recursion.
No quantum-query upper bound or recursively feasible family is a premise. -/
theorem exists_m3SeparatorGramData_of_preparation {n : ℕ} (M : ℕ)
    (P : Preparation (Fin n) M2.LazyLetter (M3.HullOutput n))
    (ε C δ g : ℝ) (hδ : 0 < δ)
    (hvalid : ∀ x, δ ≤ prepEventMass P x (fun o => m3FinalValidity M o x = true))
    (hgood : ∀ x, 0 < finiteEventCount 2 x →
      g ≤ prepEventMass P x (fun o => m3FinalValidity M o x = true ∧
        M3.HullProgress (finiteEventCount 2) M x o))
    (hbudget : ∀ x, preparationCharge P x (m3FinalValidityCost M) ≤
      C * Real.sqrt (n : ℝ) * countEnvelope ε (finiteEventCount 2 x)) :
    Nonempty (M3.M3SeparatorGramData (finiteEventCount 2) n M ε (C / δ) g) := by
  let v : M3.HullOutput n → Word n → Bool := m3FinalValidity M
  obtain ⟨V,hV,hVR,hVS⟩ := exists_m3FinalValidityGrams n M
  have hdata := P.gram_data
  have hnorm := hdata.2.2.1
  have hvdiag (x : Word n) : labelGram P.labelKernel v true x x =
      prepEventMass P x (fun o => v o x = true) := m3FinalValidity_preparation_mass M P x
  have hsuccess (x : Word n) : δ ≤ labelGram P.labelKernel v true x x := by
    rw [hvdiag]
    exact hvalid x
  have hbad (x : Word n) : labelGram P.labelKernel v false x x < 1 := by
    have hh := labelGram_diag_add P.labelKernel v x
    rw [hnorm x] at hh
    linarith [hsuccess x]
  obtain ⟨_,hunit,H,hH,hHR,hHS⟩ := purify_labels id v
    hdata.1 hdata.2.1 hV hδ hnorm hsuccess
    hdata.2.2.2.1 hdata.2.2.2.2 hVR (fun o b x => hVS o b x)
  refine ⟨{
    mass := purifiedLabel P.labelKernel v
    prep := H
    mass_psd := purifiedLabel_posSemidef hdata.2.1 v hbad
    prep_psd := hH
    normalized := ?_
    supported := ?_
    prep_factor := ?_
    prep_load := ?_
    progress := ?_
  }⟩
  · intro x
    have hh := congrFun₂ (sum_purifiedLabel P.labelKernel v) x x
    simpa only [Matrix.sum_apply,hunit x] using hh
  · intro o x y hne
    have hx : v o x = true := by
      by_contra h
      exact hne (purifiedLabel_invalid P.labelKernel v o x y
        (Bool.eq_false_of_not_eq_true h))
    have hy : v o y = true := by
      by_contra h
      apply hne
      simp [purifiedLabel,restrictKernel,Matrix.hadamard_apply,Bool.eq_false_of_not_eq_true h]
    exact ⟨m3FinalValidity_sound M o x hx,m3FinalValidity_sound M o y hy⟩
  · intro x y
    rw [hHR]
    have hh := congrFun₂ (sum_purifiedLabel P.labelKernel v) x y
    simpa only [Matrix.sum_apply] using congrArg (fun z : ℝ => 1-z) hh.symm
  · intro side x
    apply (hHS side x).trans
    simp only [Preparation.labelKernel_diag]
    change preparationCharge P x (m3FinalValidityCost M) / δ ≤ _
    have h := div_le_div_of_nonneg_right (hbudget x) hδ.le
    convert h using 1 <;> ring
  · intro x hx
    apply (hgood x hx).trans
    apply Finset.sum_le_sum
    intro o _
    rw [purifiedLabel_diag P.labelKernel v hnorm,hvdiag]
    simp only [Preparation.labelKernel_diag]
    by_cases hv : m3FinalValidity M o x = true <;> by_cases hp : M3.HullProgress (finiteEventCount 2) M x o
    · simp only [v,hv,hp,true_and,ite_true]
      have hden : 0 < prepEventMass P x (fun p => v p x = true) :=
        hδ.trans_le (hvalid x)
      have hle := (prepEventMass_bounds P x (fun p => v p x = true)).2
      apply (le_div_iff₀ hden).mpr
      exact (mul_le_mul_of_nonneg_left hle (P.prob_nonneg x o)).trans_eq (mul_one _)
    · simp [hp]
    · simp [v,hv,hp]
    · simp [hp]

end MonoidProduct.FixedHeight
