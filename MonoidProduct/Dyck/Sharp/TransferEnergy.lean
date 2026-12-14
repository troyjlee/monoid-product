import MonoidProduct.Dyck.Sharp.Core
import MonoidProduct.Dyck.ExactCount
import QuantumQueryComplexity.Quantum.Plurality

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Query lower bounds from weighted one-sign changes

Put a unit entry on every edge between words with different outputs.
Unit vectors on two disjoint output classes witness a lower bound on
the matrix norm. If one query reads a function of two signs, each row
and column of the masked matrix has at most two unit entries.
-/

namespace MonoidProduct.DyckSharp

open QuantumQueryComplexity Matrix
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

variable {m n h : ℕ}

variable {O σ : Type} [DecidableEq O] [DecidableEq σ]

private def edges (f : Word n → O) : Matrix (Word n) (Word n) ℝ :=
  Matrix.of fun x y => if f x ≠ f y ∧ ∃ i, flip i x = y then 1 else 0

private theorem edges_apply (f : Word n → O) (x y : Word n) :
    edges f x y = if f x ≠ f y ∧ ∃ i, flip i x = y then 1 else 0 := rfl

private theorem edges_symm (f : Word n → O) (x y : Word n) :
    edges f x y = edges f y x := by
  rw [edges_apply, edges_apply]
  refine if_congr (and_congr ne_comm ?_) rfl rfl
  constructor <;> rintro ⟨i, rfl⟩ <;> exact ⟨i, flip_flip _ _⟩

private theorem edges_adv (f : Word n → O) : IsAdvMatrixOn f (edges f) := by
  constructor
  · change (edges f)ᴴ = edges f
    ext x y
    rw [Matrix.conjTranspose_apply, star_trivial, edges_symm f y x]
  · intro x y he
    rw [edges_apply, ite_eq_right (fun h => h.1 he)]

private theorem flip_inj (x : Word n) : Function.Injective (fun i => flip i x) := by
  intro i j e
  by_contra h
  have he : flip i x i = flip j x i := congrFun e i
  rw [flip_same, flip_ne h] at he
  exact (Bool.not_eq_self _).mp he

private theorem energy_le_norm (f : Word n → O) {a b : Vec n}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hna : normSq a = 1) (hnb : normSq b = 1)
    (hsep : ∀ x y, a x ≠ 0 → b y ≠ 0 → f x ≠ f y) :
    energy a b ≤ ‖edges f‖ := by
  have hv (u : Vec n) : u ⬝ᵥ u = normSq u := by simp only [dotProduct, normSq, sq]
  have h := abs_dotProduct_mulVec_le (edges f) a b
  rw [hv a, hv b, hna, hnb, Real.sqrt_one, mul_one, mul_one] at h
  refine le_trans ?_ ((le_abs_self _).trans h)
  rw [energy, Finset.sum_comm]
  change ∑ x, ∑ i, a x * b (flip i x) ≤ ∑ x, a x * ∑ y, edges f x y * b y
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  let s := Finset.univ.image (fun i => flip i x)
  calc
    _ = ∑ y ∈ s, a x * (edges f x y * b y) := by
      rw [Finset.sum_image (flip_inj x).injOn]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hx : a x = 0
      · rw [hx, zero_mul, zero_mul]
      by_cases hy : b (flip i x) = 0
      · rw [hy, mul_zero, mul_zero, mul_zero]
      rw [edges_apply, ite_eq_left (And.intro (hsep x _ hx hy) ⟨i, rfl⟩), one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ =>
        mul_nonneg (ha x) (mul_nonneg ?_ (hb y))
      rw [edges_apply]
      split <;> norm_num

private theorem mask_row (f : Word n → O) (read : Word n → Fin m → σ)
    (j : Fin m) (p q : Fin n)
    (hread : ∀ x y, x p = y p → x q = y q → read x j = read y j)
    (x : Word n) : ∑ y, |(edges f ⊙ advDOn read j) x y| ≤ 2 := by
  calc
    _ ≤ ∑ y : Word n, ((if flip p x = y then (1 : ℝ) else 0) +
        (if flip q x = y then 1 else 0)) := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [hadamard_advDOn_apply, edges_apply]
      by_cases he : read x j = read y j
      · rw [ite_eq_left he]
        split_ifs <;> norm_num
      rw [ite_eq_right he]
      by_cases hf : f x ≠ f y ∧ ∃ i, flip i x = y
      · rw [ite_eq_left hf]
        obtain ⟨i, rfl⟩ := hf.2
        by_cases hp : flip p x = flip i x
        · rw [ite_eq_left hp]
          split_ifs <;> norm_num
        by_cases hq : flip q x = flip i x
        · rw [ite_eq_right hp, ite_eq_left hq]
          norm_num
        have hpi : p ≠ i := fun h => hp (by rw [h])
        have hqi : q ≠ i := fun h => hq (by rw [h])
        exact (he (hread _ _ (flip_ne hpi x).symm (flip_ne hqi x).symm)).elim
      rw [ite_eq_right hf]
      split_ifs <;> norm_num
    _ = 2 := by rw [Finset.sum_add_distrib]; simp; norm_num

private theorem mask_norm (f : Word n → O) (read : Word n → Fin m → σ)
    (hloc : ∀ j, ∃ p q, ∀ x y, x p = y p → x q = y q → read x j = read y j)
    (j : Fin m) : ‖edges f ⊙ advDOn read j‖ ≤ 2 := by
  obtain ⟨p, q, hread⟩ := hloc j
  have hr := mask_row f read j p q hread
  have hs (x y : Word n) :
      (edges f ⊙ advDOn read j) x y = (edges f ⊙ advDOn read j) y x := by
    rw [hadamard_advDOn_apply, hadamard_advDOn_apply, edges_symm f x y]
    exact if_congr eq_comm rfl rfl
  refine l2_opNorm_le_of_rowcol_le (by norm_num) hr fun y => ?_
  rw [Finset.sum_congr rfl fun x _ => by rw [hs x y]]
  exact hr y

/-- Reading a function of at most two signs per query loses a factor at most
two in the adversary witness. The composed output must distinguish the two
supports, but the read map may identify distinct words. -/
theorem energy_le_query [Fintype O] [Nonempty O] [Fintype σ]
    (read : Word n → Fin m → σ) (f : (Fin m → σ) → O)
    (hloc : ∀ j, ∃ p q, ∀ x y, x p = y p → x q = y q → read x j = read y j)
    {a b : Vec n} (ha : 0 ≤ a) (hb : 0 ≤ b) (hna : normSq a = 1) (hnb : normSq b = 1)
    (hsep : ∀ x y, a x ≠ 0 → b y ≠ 0 → f (read x) ≠ f (read y)) :
    7 / 2752 * energy a b ≤ (qQuery f (1 / 3) : ℝ) := by
  let g := fun x => f (read x)
  have hdet : ∀ x y, read x = read y → g x = g y := fun _ _ e => congrArg f e
  have hadv := norm_div_le_advPMOn hdet (edges_adv g) (mask_norm g read hloc) (by norm_num)
  have hq := mul_advPMOn_le_qQueryOn_third_finiteOutput hdet
  have hcomp := qQueryOn_comp_read_le_qQuery read f
    (queryCounts_nonempty (read := (id : (Fin m → σ) → Fin m → σ))
      (fun x y h => congrArg f h) (by norm_num : (0 : ℝ) ≤ 1 / 3))
  refine le_trans ?_ (Nat.cast_le.mpr hcomp)
  change 7 / 2752 * energy a b ≤ (qQueryOn read g (1 / 3) : ℝ)
  linarith [energy_le_norm g ha hb hna hnb hsep]

end
end MonoidProduct.DyckSharp
