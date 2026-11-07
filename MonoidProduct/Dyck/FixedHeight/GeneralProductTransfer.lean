import MonoidProduct.Dyck.FixedHeight.GeneralFinalValidity
import MonoidProduct.Dyck.FixedHeight.PreparationChargeTools
import MonoidProduct.Dyck.FixedHeight.GeneralProductNative

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact M_(q+1) separator Grams from an actual finite physical preparation

This adapter constructs the query and label matrices. Its only remaining
hypotheses are the actual preparation's validity, progress and raw-charge
estimates, which the concrete final sampler must discharge.
-/
namespace MonoidProduct.FixedHeight.GeneralTerminal
variable {q : ℕ}
open MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix Purification
open MonoidProduct.Infix.CappedQueryStopped
open scoped Matrix Classical

/-- The exact refined validity mass is the actual measured probability of a
true signed level-q hull or a correct bounded-count product terminal. -/
theorem finalValidity_preparation_mass {n : ℕ} (M : ℕ)
    (P : Preparation (Fin n) M2.LazyLetter (GeneralBoundary.HullOutput (q+1) n)) (x : Word n) :
    labelGram P.labelKernel (finalValidity q M) true x x =
      prepEventMass P x (fun o => finalValidity q M o x = true) := by
  simp only [labelGram, Matrix.sum_apply, restrictKernel, Matrix.of_apply,
    and_self, Preparation.labelKernel_diag, prepEventMass]
  apply Finset.sum_congr rfl
  intro o _
  by_cases h : finalValidity q M o x = true <;> simp [h]

/-- A finite physical procedure with proved raw validity, progress and charge
bounds supplies all local exact data required by the M_(q+1) boundary recursion.
No quantum-query upper bound or recursively feasible family is a premise. -/
theorem exists_separatorGramData_of_preparation (hq : 0 < q)
    (F : NativeBlockFamily q) (D : LowerProductDual q) {n : ℕ} (M : ℕ)
    (P : Preparation (Fin n) M2.LazyLetter (GeneralBoundary.HullOutput (q+1) n))
    (ε C δ g : ℝ) (hδ : 0 < δ)
    (hvalid : ∀ x, δ ≤ prepEventMass P x (fun o => finalValidity q M o x = true))
    (hgood : ∀ x, 0 < finiteEventCount q x →
      g ≤ prepEventMass P x (fun o => finalValidity q M o x = true ∧
        GeneralBoundary.HullProgress (finiteEventCount q) M x o))
    (hbudget : ∀ x, preparationCharge P x (finalValidityCost F D M) ≤
      C * Real.sqrt (n : ℝ) * countEnvelope ε (finiteEventCount q x)) :
    Nonempty (GeneralBoundary.SeparatorGramData (k := q+1) (finiteEventCount q) n M ε (C / δ) g) := by
  let v : GeneralBoundary.HullOutput (q+1) n → Word n → Bool := finalValidity q M
  obtain ⟨V,hV,hVR,hVS⟩ := exists_finalValidityGrams hq F D n M
  have hdata := P.gram_data
  have hnorm := hdata.2.2.1
  have hvdiag (x : Word n) : labelGram P.labelKernel v true x x =
      prepEventMass P x (fun o => v o x = true) := finalValidity_preparation_mass M P x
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
    exact ⟨finalValidity_sound M o x hx,finalValidity_sound M o y hy⟩
  · intro x y
    rw [hHR]
    have hh := congrFun₂ (sum_purifiedLabel P.labelKernel v) x y
    simpa only [Matrix.sum_apply] using congrArg (fun z : ℝ => 1-z) hh.symm
  · intro side x
    apply (hHS side x).trans
    simp only [Preparation.labelKernel_diag]
    change preparationCharge P x (finalValidityCost F D M) / δ ≤ _
    have h := div_le_div_of_nonneg_right (hbudget x) hδ.le
    convert h using 1 <;> ring
  · intro x hx
    apply (hgood x hx).trans
    apply Finset.sum_le_sum
    intro o _
    rw [purifiedLabel_diag P.labelKernel v hnorm,hvdiag]
    simp only [Preparation.labelKernel_diag]
    by_cases hv : finalValidity q M o x = true <;> by_cases hp : GeneralBoundary.HullProgress (finiteEventCount q) M x o
    · simp only [v,hv,hp,true_and,ite_true]
      have hden : 0 < prepEventMass P x (fun p => v p x = true) :=
        hδ.trans_le (hvalid x)
      have hle := (prepEventMass_bounds P x (fun p => v p x = true)).2
      apply (le_div_iff₀ hden).mpr
      exact (mul_le_mul_of_nonneg_left hle (P.prob_nonneg x o)).trans_eq (mul_one _)
    · simp [hp]
    · simp [v,hv,hp]
    · simp [hp]

/-- Actual finite raw preparations and the explicitly paid bounded potential
produce native arbitrary-monoid product circuits. All probability and charge
obligations remain stated on the actual preparation; no recursive dual is assumed. -/
theorem exists_nativeProduct_of_preparations (hq : 0 < q)
    (F : NativeBlockFamily q) (D : LowerProductDual q)
    (M : ℕ) (ε C δ g α β : ℝ)
    (hε : 0 ≤ ε) (hM : 4 ≤ M) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hg : 0 ≤ g) (hα : β + C / δ ≤ α)
    (hpay : C / δ ≤ g * β * countEnvelopeGain ε M)
    (P : ∀ n, Preparation (Fin n) M2.LazyLetter (GeneralBoundary.HullOutput (q+1) n))
    (hvalid : ∀ n, 0 < n → ∀ x, δ ≤ prepEventMass (P n) x
      (fun o => finalValidity q M o x = true))
    (hgood : ∀ n, 0 < n → ∀ x, 0 < finiteEventCount q x →
      g ≤ prepEventMass (P n) x (fun o => finalValidity q M o x = true ∧
        GeneralBoundary.HullProgress (finiteEventCount q) M x o))
    (hbudget : ∀ n, 0 < n → ∀ x,
      preparationCharge (P n) x (finalValidityCost F D M) ≤
        C * Real.sqrt (n:ℝ) * countEnvelope ε (finiteEventCount q x)) :
    ∀ n, ∃ A : GeneralBoundary.NativeProductCircuit (q+1) n,
      A.Correct (1/3) ∧ (A.queries:ℝ) ≤
        (8192 * (1 + 12 * (q + 2:ℝ)^2 * atomicWidth (q+1) * α)) * Real.sqrt (n:ℝ) := by
  have hC' : 0 ≤ C / δ := div_nonneg hC hδ.le
  have hα0 : 0 ≤ α := by linarith
  have hsep (n : ℕ) (hn : 0 < n) :
      Nonempty (GeneralBoundary.SeparatorGramData (k:=q+1) (finiteEventCount q)
        n M ε (C/δ) g) :=
    exists_separatorGramData_of_preparation hq F D M (P n) ε C δ g hδ
      (hvalid n hn) (hgood n hn) (hbudget n hn)
  have hz := GeneralBoundary.hasDual_lazyZero_sqrt_of_profileData
    M (C/δ) g α β hε hM hβ hC' hg hα hpay hsep
  intro n
  obtain ⟨A, hA, hcap⟩ := GeneralBoundary.exists_nativeProduct_of_lazyZero n α hα0 (hz _)
  refine ⟨A, hA, ?_⟩
  convert hcap using 1 <;> push_cast <;> ring

end MonoidProduct.FixedHeight.GeneralTerminal
