import QuantumQueryComplexity.Promise.Transport
import QuantumQueryComplexity.Duality.FiniteOutputOn
import Mathlib.Tactic
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Gluing duals on high-probability promises

Use a public seed to define a good subdomain. If every input is good
for at least 15/16 of the seeds, one such subdomain captures most of
the squared mass of a top eigenvector of any adversary matrix. Thus
we can work only on the good subdomains, with no need to implement a
membership test or to specify the answers outside them.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Matrix Finset Real
open scoped Matrix.Norms.L2Operator

variable {X Ω : Type} [Fintype X] [DecidableEq X] [Fintype Ω] [Nonempty Ω]

private def proj (s : Finset X) (u : X → ℝ) (x : X) := if x ∈ s then u x else 0

private lemma submatrix_form (s : Finset X) (A : Matrix X X ℝ) (u v : X → ℝ) :
    proj s u ⬝ᵥ A *ᵥ proj s v =
      (fun x : ↥s => u x) ⬝ᵥ (A.submatrix Subtype.val Subtype.val) *ᵥ (fun x : ↥s => v x) := by
  simp only [dotProduct, Matrix.mulVec, proj, ite_mul, zero_mul, mul_ite, mul_zero,
    Fintype.sum_extend_by_zero, Matrix.submatrix_apply]
  rw [Finset.sum_subtype s (p := fun x => x ∈ s) (fun _ => Iff.rfl)]
  exact sum_congr rfl fun i _ => congrArg (u i * ·)
    (Finset.sum_subtype s (p := fun x => x ∈ s) (fun _ => Iff.rfl) (fun j => A i j * v j))

private lemma submatrix_le (s : Finset X) (A : Matrix X X ℝ) :
    ‖A.submatrix (Subtype.val : ↥s → X) (Subtype.val : ↥s → X)‖ ≤ ‖A‖ := by
  apply l2_opNorm_le_of_forall_dotProduct _ (norm_nonneg _)
  intro u v
  let ext (u : ↥s → ℝ) (x : X) := if h : x ∈ s then u ⟨x, h⟩ else 0
  have he (u : ↥s → ℝ) : (fun x : ↥s => ext u x) = u := by
    funext x
    simp [ext]
  have hm (u : ↥s → ℝ) : proj s (ext u) ⬝ᵥ proj s (ext u) = u ⬝ᵥ u := by
    simp only [dotProduct, proj, ite_mul, zero_mul, mul_ite, mul_zero,
      Fintype.sum_extend_by_zero]
    rw [Finset.sum_subtype s (p := fun x => x ∈ s) (F := inferInstance)
      (fun _ => Iff.rfl)]
    simp [ext]
  have h := abs_dotProduct_mulVec_le A (proj s (ext u)) (proj s (ext v))
  rwa [submatrix_form, he, he, hm, hm] at h

private lemma good_seed (s : Ω → Finset X)
    (hs : ∀ x, 16 * (univ.filter fun i => x ∉ s i).card ≤ Fintype.card Ω)
    (u : X → ℝ) :
    ∃ i, 16 * ((u - proj (s i) u) ⬝ᵥ (u - proj (s i) u)) ≤ u ⬝ᵥ u := by
  by_contra! h
  have hh := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset Ω).Nonempty)
    (fun i _ => h i)
  apply hh.not_ge
  have he (i : Ω) : (u - proj (s i) u) ⬝ᵥ (u - proj (s i) u) =
      ∑ x, if x ∉ s i then u x * u x else 0 := by
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ s i <;> simp [proj, hx]
  simp_rw [he, ← mul_sum]
  rw [sum_comm, sum_const, card_univ, nsmul_eq_mul]
  unfold dotProduct
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs x) (mul_self_nonneg _)

private lemma capture (s : Ω → Finset X)
    (hs : ∀ x, 16 * (univ.filter fun i => x ∉ s i).card ≤ Fintype.card Ω)
    (A : Matrix X X ℝ) (hA : A.IsHermitian) :
    ∃ i, ‖A‖ ≤ 2 * ‖A.submatrix (Subtype.val : ↥(s i) → X) (Subtype.val : ↥(s i) → X)‖ := by
  cases isEmpty_or_nonempty X with
  | inl e =>
    obtain ⟨i⟩ := ‹Nonempty Ω›
    exact ⟨i, by rw [Subsingleton.elim A 0, norm_zero]; positivity⟩
  | inr e =>
    obtain ⟨j, hj⟩ := exists_abs_eigenvalues_eq_norm hA
    let u := (hA.eigenvectorBasis j).ofLp
    have hu : u ≠ 0 := fun he => hA.eigenvectorBasis.orthonormal.ne_zero j
      (WithLp.ofLp_injective 2 he)
    have hpos := lt_of_le_of_ne (dotProduct_self_nonneg u)
      (Ne.symm (mt dotProduct_self_eq_zero.mp hu))
    obtain ⟨i, hi⟩ := good_seed s hs u
    let v := proj (s i) u
    let w : ↥(s i) → ℝ := fun x => u x
    let C := A.submatrix (Subtype.val : ↥(s i) → X) (Subtype.val : ↥(s i) → X)
    have hv : v ⬝ᵥ v = w ⬝ᵥ w := by
      simp only [v, dotProduct, proj, ite_mul, zero_mul, mul_ite, mul_zero,
        Fintype.sum_extend_by_zero]
      refine Eq.trans (sum_congr rfl (g := fun x => u x * u x)
        (fun x hx => ite_eq_left hx)) ?_
      exact Finset.sum_subtype (s i) (p := fun x => x ∈ s i) (F := inferInstance)
        (fun _ => Iff.rfl) (fun x => u x * u x)
    have hw : w ⬝ᵥ w ≤ u ⬝ᵥ u := by
      rw [← hv]
      apply sum_le_sum
      intro x _
      by_cases hx : x ∈ s i <;> simp [v, proj, hx, mul_self_nonneg]
    have hv' : √(v ⬝ᵥ v) ≤ √(u ⬝ᵥ u) := sqrt_le_sqrt (hv.le.trans hw)
    have hd : √((u - v) ⬝ᵥ (u - v)) ≤ √(u ⬝ᵥ u) / 4 := by
      refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow, sq_sqrt hpos.le]
      unfold v
      linarith
    have hnorm : |u ⬝ᵥ A *ᵥ u| = ‖A‖ * (u ⬝ᵥ u) := by
      change |u ⬝ᵥ A *ᵥ (hA.eigenvectorBasis j).ofLp| = _
      rw [hA.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, abs_mul, hj,
        abs_of_nonneg hpos.le]
    have h₁ := (abs_dotProduct_mulVec_le A (u - v) u).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (norm_nonneg _)) (sqrt_nonneg _))
    have h₂ := (abs_dotProduct_mulVec_le A v (u - v)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hv' (norm_nonneg _)) hd (sqrt_nonneg _)
        (by positivity))
    have h₃ : |v ⬝ᵥ A *ᵥ v| ≤ ‖C‖ * (u ⬝ᵥ u) := by
      rw [show v ⬝ᵥ A *ᵥ v = w ⬝ᵥ C *ᵥ w from submatrix_form _ _ _ _]
      apply (abs_dotProduct_mulVec_le C w w).trans
      rw [mul_assoc, mul_self_sqrt (dotProduct_self_nonneg _)]
      exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    have he : u ⬝ᵥ A *ᵥ u = (u - v) ⬝ᵥ A *ᵥ u + v ⬝ᵥ A *ᵥ (u - v) + v ⬝ᵥ A *ᵥ v := by
      rw [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub]
      ring
    rw [he] at hnorm
    refine ⟨i, le_of_mul_le_mul_right ?_ hpos⟩
    change ‖A‖ * (u ⬝ᵥ u) ≤ 2 * ‖C‖ * _
    have hb := (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
    linarith only [hnorm, hb, congrArg (fun x => ‖A‖ * x) (sq_sqrt hpos.le)]

/-- Glue certificates from good input promises. Every input must be
good for at least 15/16 of the public seeds, but a different collection
of good seeds is allowed for every input. The overhead is at most six. -/
theorem public_promises {I σ O : Type} [Fintype I] [DecidableEq I]
    [Fintype σ] [DecidableEq σ] [DecidableEq O] {read : X → I → σ} {f : X → O}
    (hdet : ∀ x y, read x = read y → f x = f y)
    (s : Ω → Finset X)
    (hs : ∀ x, 16 * (univ.filter fun i => x ∉ s i).card ≤ Fintype.card Ω)
    {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ i, HasDualOn (fun x : ↥(s i) => read x.val) (fun x => f x.val) c) :
    HasDualOn read f (6 * c) := by
  rw [show 6 * c = 3 * (2 * c) by ring]
  apply hasDualOn_of_advPMOn_le hdet
  apply advPMOn_le
  intro A hA hq
  obtain ⟨i, hi⟩ := capture s hs A hA.1
  refine hi.trans (mul_le_mul_of_nonneg_left (le_trans ?_
    (advPMOn_le_of_hasDualOn hc (hd i))) (by norm_num))
  apply le_advPMOn (fun x y => hdet x.val y.val)
  · exact ⟨hA.1.submatrix _, fun x y he => hA.2 x.val y.val he⟩
  · intro j
    exact (submatrix_le (s i) (A ⊙ advDOn read j)).trans (hq j)

end MonoidProduct.Tropical.LongProduct
