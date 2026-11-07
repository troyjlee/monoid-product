import MonoidProduct.Infix.Purification
import MonoidProduct.Infix.CappedQueryRestriction
import QuantumQueryComplexity.Promise.HasDual
import QuantumQueryComplexity.FirstDiff

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Extracting exact-output duals from capped preparations

A finite adaptive preparation need not first be compiled into a fixed-time
quantum oracle. Exact validity purification, followed by an output-equality
mask, directly yields a full adversary dual. The hypotheses below are explicit
operational success and cost obligations; this file does not assert that a
particular stock procedure satisfies them.
-/

namespace MonoidProduct.Stock.PreparationOutput

open Matrix QuantumQueryComplexity
open MonoidProduct.Infix.Purification MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open scoped BigOperators

variable {I S P O : Type} [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] [Fintype P] [DecidableEq P]
  [Fintype O] [DecidableEq O]

/-- A finite PSD output mask with diagonal two and cross-family entry
`[f x ≠ f y]`. -/
def outputMask (f : (I → S) → O) :
    Matrix (GramIdxOn (I → S) I) (GramIdxOn (I → S) I) ℝ :=
  kernel (fun z => if z.2.2 then psiVec (f z.1) else phiVec (f z.1))

/-- The output mask is a genuine finite Gram matrix. -/
theorem outputMask_posSemidef (f : (I → S) → O) : (outputMask f).PosSemidef :=
  kernel_posSemidef _

/-- Its cross-family entries are exactly the unequal-output indicator. -/
theorem outputMask_cross (f : (I → S) → O) (x y : I → S) (i : I) :
    outputMask f (x, i, false) (y, i, true) = if f x = f y then 0 else 1 := by
  exact sum_phiVec_mul_psiVec (f x) (f y)

/-- Both output-mask diagonal blocks have squared norm two. -/
theorem outputMask_diag (f : (I → S) → O) (x : I → S) (i : I) (b : Bool) :
    outputMask f (x, i, b) (x, i, b) = 2 := by
  cases b
  · exact sum_phiVec_sq (f x)
  · exact sum_psiVec_sq (f x)

/-- Output masking multiplies the filtered kernel by the unequal-output mask. -/
theorem gramROn_outputMask (f : (I → S) → O)
    (G : Matrix (GramIdxOn (I → S) I) (GramIdxOn (I → S) I) ℝ) (x y : I → S) :
    gramROn id (G ⊙ outputMask f) x y =
      gramROn id G x y * (if f x = f y then 0 else 1) := by
  simp only [gramROn_apply, Matrix.hadamard_apply, outputMask_cross, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp_all

/-- Output masking costs exactly a factor of two in either vector family. -/
theorem gramCostOn_outputMask (f : (I → S) → O)
    (G : Matrix (GramIdxOn (I → S) I) (GramIdxOn (I → S) I) ℝ) (b : Bool) (x : I → S) :
    gramCostOn (G ⊙ outputMask f) b x = 2 * gramCostOn G b x := by
  simp only [gramCostOn, Matrix.hadamard_apply, outputMask_diag, ← Finset.sum_mul]
  ring

/-- State-conversion factors whose final states are orthogonal on different
outputs yield a full exact-output dual, including the same-output constraints. -/
theorem hasDual_of_orthogonal_gram (f : (I → S) → O)
    {G : Matrix (GramIdxOn (I → S) I) (GramIdxOn (I → S) I) ℝ}
    {K : Matrix (I → S) (I → S) ℝ} {c : ℝ}
    (hG : G.PosSemidef)
    (hfactor : ∀ x y, gramROn id G x y = 1 - K x y)
    (horthogonal : ∀ x y, f x ≠ f y → K x y = 0)
    (hcost : ∀ b x, gramCostOn G b x ≤ c) : HasDual f (2 * c) := by
  have hR : gramROn id (G ⊙ outputMask f) = dualTargetOn f := by
    ext x y
    rw [gramROn_outputMask, hfactor, dualTargetOn_apply]
    by_cases h : f x = f y
    · simp [h]
    · simp [h, horthogonal x y h]
  obtain ⟨d, Q, hQ⟩ := exists_dualPairOn_of_gram
    (hG.hadamard (outputMask_posSemidef f)) hR
    (fun b x => by rw [gramCostOn_outputMask]; exact mul_le_mul_of_nonneg_left (hcost b x) (by norm_num))
  exact HasDual.of_hasDualOn_id (hasDualOn_of_dualPairOn Q hQ)

/-- Ordinary exact Boolean duals supply PSD validity factors without changing cost. -/
theorem exists_validityGram (v : (I → S) → Bool) {s : ℝ} (hv : HasDual v s) :
    ∃ G : Matrix (GramIdxOn (I → S) I) (GramIdxOn (I → S) I) ℝ,
      G.PosSemidef ∧
      (∀ x y, gramROn id G x y = if v x = v y then 0 else 1) ∧
      (∀ b x, gramCostOn G b x ≤ s) := by
  obtain ⟨K, hK, Q, hQ⟩ := hv
  let := hK
  exact ⟨gramOfDual Q, gramOfDual_posSemidef Q,
    fun x y => congrFun₂ (gramR_gramOfDual Q) x y,
    fun b x => gramCost_gramOfDual_le hQ b x⟩

/-- Valid labels for different exact outputs have zero common good-state overlap. -/
theorem labelGram_orthogonal (f : (I → S) → O)
    (C : P → Matrix (I → S) (I → S) ℝ) (v : P → (I → S) → Bool)
    (hseparate : ∀ p x y, v p x = true → v p y = true → f x = f y)
    (x y : I → S) (hxy : f x ≠ f y) : labelGram C v true x y = 0 := by
  simp only [labelGram, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro p _
  have h : ¬ (v p x = true ∧ v p y = true) := fun hv => hxy (hseparate p x y hv.1 hv.2)
  simp [restrictKernel, h]

/-- A successful finite preparation with inexpensive exact validity checks
has an exact-output adversary dual. The outcome need not be deterministic on
success: only two distinct true outputs must have disjoint valid label sets. -/
theorem hasDual_of_valid_preparation (A : Preparation I S P) (f : (I → S) → O)
    (v : P → (I → S) → Bool) (s : P → ℝ) {δ c : ℝ}
    (hδ : 0 < δ)
    (hsuccess : ∀ x, δ ≤ ∑ p, if v p x = true then A.prob x p else 0)
    (hvalid : ∀ p, HasDual (v p) (s p))
    (hseparate : ∀ p x y, v p x = true → v p y = true → f x = f y)
    (hbudget : ∀ x, (2 * A.cost x + ∑ p, A.prob x p * s p) / δ ≤ c) :
    HasDual f (2 * c) := by
  classical
  choose V hV hVfactor hVload using fun p => exists_validityGram (v p) (hvalid p)
  have hdata := A.gram_data
  have hs (x : I → S) : δ ≤ labelGram A.labelKernel v true x x := by
    convert hsuccess x using 1
    simp only [labelGram, Matrix.sum_apply, restrictKernel, Matrix.of_apply, and_self,
      Preparation.labelKernel_diag]
  obtain ⟨_, _, G, hG, hfactor, hcost⟩ := purify_labels id v
    hdata.1 hdata.2.1 hV hδ hdata.2.2.1 hs hdata.2.2.2.1 hdata.2.2.2.2
    hVfactor hVload
  apply hasDual_of_orthogonal_gram f hG hfactor
  · intro x y hxy
    simp only [purifiedKernel, Matrix.hadamard_apply,
      labelGram_orthogonal f A.labelKernel v hseparate x y hxy, zero_mul]
  · intro b x
    apply (hcost b x).trans
    simpa only [Preparation.labelKernel_diag] using hbudget x

omit [Fintype O] in
/-- The exact-output bridge is uniform in an arbitrary output domain. Only the
finite image on the finite physical input space is used by the output mask. -/
theorem hasDual_of_valid_preparation_arbitrary (A : Preparation I S P)
    (f : (I → S) → O) (v : P → (I → S) → Bool) (s : P → ℝ) {δ c : ℝ}
    (hδ : 0 < δ)
    (hsuccess : ∀ x, δ ≤ ∑ p, if v p x = true then A.prob x p else 0)
    (hvalid : ∀ p, HasDual (v p) (s p))
    (hseparate : ∀ p x y, v p x = true → v p y = true → f x = f y)
    (hbudget : ∀ x, (2 * A.cost x + ∑ p, A.prob x p * s p) / δ ≤ c) :
    HasDual f (2 * c) := by
  classical
  letI : Fintype (Set.range f) := Fintype.ofFinite _
  let g : (I → S) → Set.range f := fun x => ⟨f x, ⟨x, rfl⟩⟩
  have hg : HasDual g (2 * c) := hasDual_of_valid_preparation A g v s hδ hsuccess hvalid
    (fun p x y hx hy => Subtype.ext (hseparate p x y hx hy)) hbudget
  apply HasDual.of_hasDualOn_id
  apply hg.hasDualOn.ofKer
  intro x y
  exact Subtype.ext_iff

end MonoidProduct.Stock.PreparationOutput
