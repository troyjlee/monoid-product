import MonoidProduct.Tropical.LongProduct.Incidence

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Embedding an adversary on promised pairs into the full Boolean cube

Extend the positive-by-negative matrix by zero and add its transpose.
Disjoint supports give a compression back to the original rectangle,
while the triangle inequality suffices for each filtered norm.
-/

noncomputable section
namespace MonoidProduct.Tropical.WeightedGraph.Lower
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator

open QuantumQueryComplexity

variable {X Y Z I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I]

private def pin (a : X → Z) : Matrix Z X ℝ :=
  Matrix.of fun z x => if z = a x then 1 else 0

private lemma cross_pin (a : X → Z) (b : Y → Z) (x : X) (y : Y) :
    ((pin a)ᵀ * pin b) x y = if a x = b y then 1 else 0 := by
  simp [Matrix.mul_apply, pin, eq_comm]

private lemma pin_isometry {a : X → Z} (ha : Function.Injective a) :
    (pin a)ᵀ * pin a = 1 := by
  ext i j
  simp only [cross_pin, ha.eq_iff, Matrix.one_apply]

private lemma pin_norm {a : X → Z} (ha : Function.Injective a) :
    ‖pin a‖ ≤ 1 := by
  have hi : ‖(1 : Matrix X X ℝ)‖ ≤ 1 := by
    change ‖diagonal (fun _ : X => (1 : ℝ))‖ ≤ 1
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
  rw [← pin_isometry ha, ← conjTranspose_eq_transpose_of_trivial,
    l2_opNorm_conjTranspose_mul_self] at hi
  nlinarith

private lemma tnorm (A : Matrix X Y ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

private def block (a : X → Z) (b : Y → Z) (M : Matrix X Y ℝ) : Matrix Z Z ℝ :=
  pin a * M * (pin b)ᵀ

private def symBlock (a : X → Z) (b : Y → Z) (M : Matrix X Y ℝ) : Matrix Z Z ℝ :=
  block a b M + (block a b M)ᵀ

private lemma block_bound {a : X → Z} {b : Y → Z}
    (ha : Function.Injective a) (hb : Function.Injective b) (M : Matrix X Y ℝ) :
    ‖block a b M‖ ≤ ‖M‖ := by
  have ht := (tnorm (pin b)).le.trans (pin_norm hb)
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ht).trans
    ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (pin_norm ha))))

private lemma block_lower {a : X → Z} {b : Y → Z}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hd : ∀ x y, a x ≠ b y) (M : Matrix X Y ℝ) :
    ‖M‖ ≤ ‖symBlock a b M‖ := by
  have he : (pin a)ᵀ * pin b = 0 := by
    ext x y
    rw [cross_pin, ite_eq_right (hd x y), Matrix.zero_apply]
  have him : (pin a)ᵀ * symBlock a b M * pin b = M := by
    rw [symBlock, block, Matrix.mul_add, transpose_mul, transpose_transpose,
      ← Matrix.mul_assoc _ (pin b), he, Matrix.zero_mul, add_zero, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, pin_isometry ha, Matrix.one_mul, Matrix.mul_assoc, pin_isometry hb,
      Matrix.mul_one]
  have ht := (tnorm (pin a)).le.trans (pin_norm ha)
  calc
    _ = ‖(pin a)ᵀ * symBlock a b M * pin b‖ := by rw [him]
    _ ≤ ‖(pin a)ᵀ * symBlock a b M‖ :=
      (l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (pin_norm hb))
    _ ≤ _ := (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ht)

private lemma block_support (a : X → Z) (b : Y → Z) (M : Matrix X Y ℝ)
    {i j : Z} (h : ∀ x y, i = a x → j = b y → False) :
    block a b M i j = 0 := by
  rw [block, Matrix.mul_apply]
  refine sum_eq_zero fun y _ => ?_
  by_cases hj : j = b y
  · rw [Matrix.mul_apply]
    have hi (x : X) : i ≠ a x := fun he => h x y he hj
    simp [pin, hi]
  · simp [pin, hj]

private lemma filter_block (a : X → Z) (b : Y → Z) (M : Matrix X Y ℝ) (D : Matrix Z Z ℝ) :
    block a b M ⊙ D = block a b (M ⊙ D.submatrix a b) := by
  ext i j
  simp only [block, hadamard_apply, Matrix.mul_apply, Matrix.submatrix_apply, Finset.sum_mul]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases hi : i = a x
  · by_cases hj : j = b y
    · rw [hi,hj]; ring
    · simp [pin,hj]
  · simp [pin,hi]

/-- A rectangular adversary on disjoint positive and negative promises
induces a symmetric adversary on all inputs. Each filter costs at most
twice its rectangular norm. -/
theorem lift_adversary (f : (I → Bool) → Bool) (a : X → I → Bool) (b : Y → I → Bool)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hf : ∀ x, f (a x) = true) (hg : ∀ y, f (b y) = false) (M : Matrix X Y ℝ) :
    ∃ Γ, IsAdvMatrix f Γ ∧ ‖M‖ ≤ ‖Γ‖ ∧ ∀ i : I,
      ‖Γ ⊙ advD i‖ ≤ 2 * ‖M ⊙ (advD i).submatrix a b‖ := by
  have hd : ∀ x y, a x ≠ b y := by
    intro x y he
    have h := hf x
    rw [he,hg] at h
    contradiction
  refine ⟨symBlock a b M, ⟨?_,?_⟩, block_lower ha hb hd M, ?_⟩
  · change (symBlock a b M)ᴴ = _
    rw [conjTranspose_eq_transpose_of_trivial, symBlock, transpose_add, transpose_transpose,
      add_comm]
  · intro x y he
    have h (x y : I → Bool) (hxy : f x = f y) : block a b M x y = 0 := by
      apply block_support
      rintro u v rfl rfl
      rw [hf,hg] at hxy
      contradiction
    rw [symBlock, Matrix.add_apply, transpose_apply, h x y he, h y x he.symm, zero_add]
  · intro i
    have ht : (advD (σ := Bool) i)ᵀ = advD i := by
      ext x y
      simp [advD,eq_comm]
    have hb' := block_bound ha hb (M ⊙ (advD i).submatrix a b)
    have hh : (block a b M)ᵀ ⊙ advD i = (block a b M ⊙ advD i)ᵀ :=
      by rw [transpose_hadamard,ht]
    rw [symBlock, add_hadamard, hh, filter_block, two_mul]
    exact (norm_add_le _ _).trans (add_le_add hb' ((tnorm _).le.trans hb'))

end MonoidProduct.Tropical.WeightedGraph.Lower
