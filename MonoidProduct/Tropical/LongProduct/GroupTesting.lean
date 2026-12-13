import MonoidProduct.Tropical.LongProduct.GroupKernel
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import QuantumQueryComplexity.Promise.PredictionTreeCompose
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Quantum group testing as a shared-input dual

Integrate the kernel entry by entry and factor the resulting finite Gram
matrices. The continuous parameter never occurs in the workspace of the
dual. The common query oracle may be an arbitrary finite promise.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct.GroupTesting
open QuantumQueryComplexity Finset Real MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private def gram (S : ι → Bool) : Matrix (ι → Bool) (ι → Bool) ℝ :=
  Matrix.of fun A B => ∫ z in (0 : ℝ)..1, kernel S A B z

private lemma integral_sum {α : Type} [Fintype α] (f : α → ℝ → ℝ)
    (hc : ∀ a, Continuous (f a)) :
    (∑ a, ∫ z in (0 : ℝ)..1, f a z) = ∫ z in (0 : ℝ)..1, ∑ a, f a z :=
  (intervalIntegral.integral_finsetSum fun a _ => (hc a).intervalIntegrable _ _).symm

private lemma gram_psd (S : ι → Bool) : (gram S).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext A B
    simp only [Matrix.conjTranspose_apply, star_trivial, gram, Matrix.of_apply]
    exact intervalIntegral.integral_congr (fun z _ => kernel_symm S B A z)
  intro v
  have h (A B : ι → Bool) :
      Continuous (fun z => v A * (kernel S A B z * v B)) :=
    continuous_const.mul ((kernel_continuous S A B).mul continuous_const)
  simp only [dotProduct, Pi.star_apply, star_trivial, Matrix.mulVec, gram, Matrix.of_apply,
    mul_sum, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
  simp_rw [integral_sum (fun B z => v _ * (kernel S _ B z * v B)) (h _)]
  rw [integral_sum _ (fun A => continuous_finsetSum _ (fun B _ => h A B))]
  exact intervalIntegral.integral_nonneg zero_le_one (fun z _ => kernel_psd S z v)

private lemma gram_cost (A : ι → Bool) : ∑ S, gram S A A ≤ 4 * radius ι := by
  simp only [gram, Matrix.of_apply]
  rw [integral_sum _ (fun S => kernel_continuous S A A)]
  have hc := continuous_finsetSum (univ : Finset (ι → Bool))
    (fun S _ => kernel_continuous S A A)
  have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hc.intervalIntegrable 0 1) (intervalIntegrable_const (c := 4 * radius ι))
    (fun z hz => kernel_cost A hz)
  simpa using h

private lemma normalizer (d : ℕ) (hd : d ≠ 0) :
    (∫ z in (0 : ℝ)..1, (d : ℝ) * (2 * z) * off z ^ (d - 1)) = 1 := by
  have h (z : ℝ) : HasDerivAt (fun t => -(off t ^ d))
      ((d : ℝ) * (2 * z) * off z ^ (d - 1)) z := by
    convert ((((hasDerivAt_id' z).pow 2).const_sub 1).pow d).neg using 1
    · rfl
    · simp only [off, Pi.pow_apply]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => h z)
    ((by unfold off; fun_prop : Continuous
      (fun z : ℝ => (d : ℝ) * (2 * z) * off z ^ (d - 1))).intervalIntegrable _ _)]
  simp [off, zero_pow hd]

private lemma gram_mask (A B : ι → Bool) :
    (∑ S, if hit A S = hit B S then 0 else gram S A B) =
      if A = B then 0 else 1 := by
  by_cases he : A = B
  · simp [he]
  rw [ite_eq_right he, ← normalizer (distance A B) (distance_ne he)]
  let f (S : ι → Bool) (z : ℝ) := if hit A S = hit B S then (0 : ℝ) else kernel S A B z
  have hc (S : ι → Bool) : Continuous (f S) := by
    unfold f
    split_ifs
    · exact continuous_const
    · exact kernel_continuous S A B
  refine Eq.trans ?_ ((integral_sum f hc).trans ?_)
  · apply sum_congr rfl
    intro S _
    by_cases hs : hit A S = hit B S <;> simp [f, hs, gram]
  · apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    exact fun _ hz => kernel_mask _ _ hz

/-- Belovs' quantum group testing bound for all subsets. The tensor
factors used for different subset queries may have different ranks. -/
theorem group_testing :
    HasDualOn (hit (ι := ι)) id (4 * radius ι) := by
  classical
  choose m v hv using fun S : ι → Bool =>
    Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (gram_psd S)
  let K := Σ S : ι → Bool, Fin (m S)
  let u (A S : ι → Bool) (k : K) := if k.1 = S then v k.1 k.2 A else 0
  have h (S A B : ι → Bool) : ∑ k, u A S k * u B S k = gram S A B := by
    rw [hv S, Matrix.sum_apply]
    simp only [K, Fintype.sum_sigma, u, Matrix.vecMulVec_apply, star_trivial]
    rw [sum_eq_single S]
    · simp
    · intro T _ hT
      simp [hT]
    · simp
  have hc (A : ι → Bool) : ∑ S, ∑ k, u A S k * u A S k ≤ 4 * radius ι := by
    simp_rw [h]
    exact gram_cost A
  refine ⟨K, inferInstance, ⟨u, u, ?_⟩, hc, hc⟩
  intro A B
  simp_rw [h]
  exact gram_mask A B

/-- Recover all bits from a uniform family of subset OR tests, even if
the tests use overlapping parts of the input. -/
theorem recover {I σ X : Type} [Fintype I] [DecidableEq I] [DecidableEq σ]
    [Fintype X] [DecidableEq X] {read : X → I → σ} (bits : X → ι → Bool)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ S, HasDualOn read (fun x => hit (bits x) S) c) :
    HasDualOn read bits (c * (4 * radius ι)) := by
  obtain ⟨K, inst, Q, hQ⟩ := (group_testing (ι := ι)).comap bits
  exact Q.hasDualOn_composeShared (DualPairOn.isWeightedCostLe_const hc hQ) h

end MonoidProduct.Tropical.LongProduct.GroupTesting
