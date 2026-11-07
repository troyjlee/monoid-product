import MonoidProduct.Infix.Purification
import QuantumQueryComplexity.Oriented

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Exact assembly of purified separators and their continuations

This is the finite Gram-matrix composition step in `thm:infix-sqrt`.
Preparation factors and labelwise continuation factors are supplied explicitly.
The theorem proves their exact sum and their probability-weighted cost, with
no error-reduction or simulation constant. It does not supply the separator
algorithm or the recursively constructed child factors.
-/

namespace MonoidProduct.Infix

open Matrix QuantumQueryComplexity Purification
open scoped Matrix

variable {ι σ P : Type} [Fintype ι] [DecidableEq ι]
  [Fintype σ] [DecidableEq σ] [Fintype P]

/-- A finite PSD query Gram matrix satisfying the positive-negative constraint
is an oriented Boolean adversary witness, with no dimension restriction. -/
theorem hasDual_of_oriented_gram (f : (ι → σ) → Bool)
    {H : Matrix (GramIdxOn (ι → σ) ι) (GramIdxOn (ι → σ) ι) ℝ} {c : ℝ}
    (hH : H.PosSemidef) (hc : 0 ≤ c)
    (hfactor : ∀ x y, f x = true → f y = false → gramROn id H x y = 1)
    (hload : ∀ b x, gramCostOn H b x ≤ c) : HasDual f c := by
  obtain ⟨d, u, v, huv, hu, hv⟩ := exists_kernel_vectors (id : (ι → σ) → ι → σ) hH
  have h := hasDual_of_oriented f u v
    (fun x y hx hy => (huv x y).trans (hfactor x y hx hy)) hc hc
    (fun x _ => (hu x).trans_le (hload false x))
    (fun x _ => (hv x).trans_le (hload true x))
  simpa only [Real.sqrt_mul_self hc] using h

/-- Common terminal labels can have zero overlap, and common split labels
continue with filtered inner product one. These two cases give exactly the
remaining purified-state overlap. -/
theorem separator_assembly_factor (f : (ι → σ) → Bool)
    {G : Matrix (GramIdxOn (ι → σ) ι) (GramIdxOn (ι → σ) ι) ℝ}
    {C : P → Matrix (ι → σ) (ι → σ) ℝ}
    {V : P → Matrix (GramIdxOn (ι → σ) ι) (GramIdxOn (ι → σ) ι) ℝ}
    (hprep : ∀ x y, gramROn id G x y = 1 - ∑ p, C p x y)
    (hcont : ∀ p x y, f x = true → f y = false →
      C p x y ≠ 0 → gramROn id (V p) x y = 1) :
    ∀ x y, f x = true → f y = false →
      gramROn id (correctedGram G C V) x y = 1 := by
  intro x y hx hy
  rw [correctedGram, gramROn_add, Matrix.add_apply, gramROn_sum,
    Matrix.sum_apply, hprep]
  have heq : (∑ p, gramROn id (tensorGram (V p) (C p)) x y) = ∑ p, C p x y := by
    apply Finset.sum_congr rfl
    intro p _
    rw [gramROn_tensorGram, Matrix.hadamard_apply]
    by_cases hp : C p x y = 0
    · simp [hp]
    · rw [hcont p x y hx hy hp, one_mul]
  rw [heq]
  ring

/-- The continuation load is an exact average under the purified first-label
mass. This is an algebraic identity, not a bounded-error subroutine call. -/
theorem separator_assembly_load
    (G : Matrix (GramIdxOn (ι → σ) ι) (GramIdxOn (ι → σ) ι) ℝ)
    (C : P → Matrix (ι → σ) (ι → σ) ℝ)
    (V : P → Matrix (GramIdxOn (ι → σ) ι) (GramIdxOn (ι → σ) ι) ℝ)
    (b : Bool) (x : ι → σ) :
    gramCostOn (correctedGram G C V) b x =
      gramCostOn G b x + ∑ p, C p x x * gramCostOn (V p) b x := by
  simp only [correctedGram, gramCostOn_add, gramCostOn_sum, gramCostOn_tensorGram]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- Compose exact preparation and continuation factors at additive expected
load. The explicit hypotheses are the local factorization and budget obligations
of the separator induction; none is asserted without proof. -/
theorem hasDual_of_separator_grams (f : (ι → σ) → Bool)
    {G : Matrix (GramIdxOn (ι → σ) ι) (GramIdxOn (ι → σ) ι) ℝ}
    {C : P → Matrix (ι → σ) (ι → σ) ℝ}
    {V : P → Matrix (GramIdxOn (ι → σ) ι) (GramIdxOn (ι → σ) ι) ℝ}
    {prep : (ι → σ) → ℝ} {cont : P → (ι → σ) → ℝ} {c : ℝ}
    (hG : G.PosSemidef) (hC : ∀ p, (C p).PosSemidef)
    (hV : ∀ p, (V p).PosSemidef) (hc : 0 ≤ c)
    (hprep : ∀ x y, gramROn id G x y = 1 - ∑ p, C p x y)
    (hcont : ∀ p x y, f x = true → f y = false →
      C p x y ≠ 0 → gramROn id (V p) x y = 1)
    (hprepLoad : ∀ b x, gramCostOn G b x ≤ prep x)
    (hcontLoad : ∀ p b x, gramCostOn (V p) b x ≤ cont p x)
    (hbudget : ∀ x, prep x + ∑ p, C p x x * cont p x ≤ c) : HasDual f c := by
  apply hasDual_of_oriented_gram f (correctedGram_posSemidef hG hC hV) hc
    (separator_assembly_factor f hprep hcont)
  intro b x
  rw [separator_assembly_load]
  apply le_trans _ (hbudget x)
  apply add_le_add (hprepLoad b x)
  apply Finset.sum_le_sum
  intro p _
  exact mul_le_mul_of_nonneg_left (hcontLoad p b x) (hC p).diag_nonneg

end MonoidProduct.Infix
