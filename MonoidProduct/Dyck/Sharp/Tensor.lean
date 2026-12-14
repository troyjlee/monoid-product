import MonoidProduct.Dyck.Sharp.Bundles

set_option linter.style.header false

/-!
# Concatenating weighted word families

The overlap of tensor products factors. The one-change energy has
two terms, according to which side of the concatenation changes.
-/
namespace MonoidProduct.DyckSharp
noncomputable section
variable {m n : ℕ}

/-- Splitting a word at a fixed position is a bijection. -/
def appEquiv (m n : ℕ) : (Word m × Word n) ≃ Word (m + n) where
  toFun z := wordAppend z.1 z.2
  invFun z := (fun i => z (Fin.castAdd n i), fun i => z (Fin.natAdd m i))
  left_inv z := Prod.ext (funext fun i => wordAppend_apply_left' _ _ i _ rfl)
    (funext fun i => wordAppend_apply_right' _ _ i _ rfl)
  right_inv z := by
    funext i
    induction i using Fin.addCases with
    | left i => exact wordAppend_apply_left' _ _ i _ rfl
    | right i => exact wordAppend_apply_right' _ _ i _ rfl

/-- Split a word at a prescribed position. -/
theorem split_word (z : Word (m + n)) :
    ∃ (x : Word m) (y : Word n), z = wordAppend x y :=
  ⟨_, _, ((appEquiv m n).apply_symm_apply z).symm⟩

/-- Tensor amplitudes factor on a concatenation. -/
@[simp] theorem tensor_apply (a : Vec m) (b : Vec n) (x : Word m) (y : Word n) :
    tensor a b (wordAppend x y) = a x * b y := by
  change a ((appEquiv m n).symm (appEquiv m n (x, y))).1 *
    b ((appEquiv m n).symm (appEquiv m n (x, y))).2 = _
  rw [Equiv.symm_apply_apply]

/-- A tensor product of nonnegative amplitudes is nonnegative. -/
theorem tensor_nonneg {a : Vec m} {b : Vec n} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ tensor a b := fun _ => mul_nonneg (ha _) (hb _)

/-- Self overlap is the squared norm. -/
theorem dot_self (a : Vec n) : dot a a = normSq a := by simp [dot, normSq, sq]

/-- Overlaps are symmetric. -/
theorem dot_comm (a b : Vec n) : dot a b = dot b a := by simp [dot, mul_comm]

/-- Overlap of nonnegative amplitudes is nonnegative. -/
theorem dot_nonneg {a b : Vec n} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ dot a b :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (ha _) (hb _)

/-- Disjoint supports are orthogonal. -/
theorem dot_zero {a b : Vec n} (h : ∀ x, a x ≠ 0 → b x = 0) : dot a b = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : a x = 0
  · rw [hx, zero_mul]
  · rw [h x hx, mul_zero]

/-- Squared norms add for disjoint supports. -/
theorem normSq_add {a b : Vec n} (h : ∀ x, a x ≠ 0 → b x = 0) :
    normSq (a+b) = normSq a + normSq b := by
  unfold normSq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : a x = 0
  · simp [hx]
  · simp [h x hx]

/-- Squared norms scale quadratically. -/
theorem normSq_smul (c : ℝ) (a : Vec n) : normSq (c • a) = c^2 * normSq a := by
  simp [normSq, mul_pow, Finset.mul_sum]

/-- The one-change operator is symmetric because flips are involutions. -/
theorem energy_comm (a b : Vec n) : energy a b = energy b a := by
  refine Finset.sum_congr rfl fun i _ => ?_
  let e : Word n ≃ Word n := ⟨flip i, flip i, flip_flip i, flip_flip i⟩
  exact Fintype.sum_equiv e _ _ fun x => by simp [e, mul_comm]

/-- Additivity in the second family. -/
theorem energy_add_right (a b c : Vec n) :
    energy a (b+c) = energy a b + energy a c := by
  simp [energy, mul_add, Finset.sum_add_distrib]

/-- Additivity in the first family. -/
theorem energy_add_left (a b c : Vec n) :
    energy (a+b) c = energy a c + energy b c := by
  simp [energy, add_mul, Finset.sum_add_distrib]

/-- Homogeneity in the second family. -/
theorem energy_smul_right (a : Vec n) (r : ℝ) (b : Vec n) :
    energy a (r • b) = r * energy a b := by
  simp only [energy, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

/-- Homogeneity in the first family. -/
theorem energy_smul_left (r : ℝ) (a b : Vec n) :
    energy (r • a) b = r * energy a b := by
  simp only [energy, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Additivity in the second family. -/
theorem dot_add_right (a b c : Vec n) :
    dot a (b+c) = dot a b + dot a c := by
  simp [dot, mul_add, Finset.sum_add_distrib]

/-- Additivity in the first family. -/
theorem dot_add_left (a b c : Vec n) :
    dot (a+b) c = dot a c + dot b c := by
  simp [dot, add_mul, Finset.sum_add_distrib]

/-- Homogeneity in the second family. -/
theorem dot_smul_right (a : Vec n) (r : ℝ) (b : Vec n) :
    dot a (r • b) = r * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

/-- Homogeneity in the first family. -/
theorem dot_smul_left (r : ℝ) (a b : Vec n) :
    dot (r • a) b = r * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Sum over all decompositions of a fixed-width word. -/
theorem sum_app (f : Word (m + n) → ℝ) :
    ∑ z, f z = ∑ x : Word m, ∑ y : Word n, f (wordAppend x y) := by
  rw [← (appEquiv m n).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The overlap of two products is the product of their overlaps. -/
theorem dot_tensor (a : Vec m) (b : Vec n) (c : Vec m) (d : Vec n) :
    dot (tensor a b) (tensor c d) = dot a c * dot b d := by
  unfold dot
  rw [sum_app, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [tensor_apply, tensor_apply]
  ring

/-- The squared norm of a tensor product factors. -/
theorem normSq_tensor (a : Vec m) (b : Vec n) :
    normSq (tensor a b) = normSq a * normSq b := by
  rw [← dot_self, dot_tensor, dot_self, dot_self]

private theorem different (i : Fin m) (j : Fin n) : i.castAdd n ≠ j.natAdd m := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- A flip in the left segment. -/
theorem flip_left (x : Word m) (y : Word n) (i : Fin m) :
    flip (Fin.castAdd n i) (wordAppend x y) = wordAppend (flip i x) y := by
  funext k
  induction k using Fin.addCases with
  | left j =>
    by_cases hj : j = i
    · subst j
      rw [flip_same, wordAppend_apply_left' _ _ i _ rfl,
        wordAppend_apply_left' _ _ i _ rfl, flip_same]
    · rw [flip_ne (mt Fin.castAdd_inj.mp hj), wordAppend_apply_left' _ _ j _ rfl,
        wordAppend_apply_left' _ _ j _ rfl, flip_ne hj]
  | right j =>
    rw [flip_ne (different i j).symm, wordAppend_apply_right' _ _ j _ rfl,
      wordAppend_apply_right' _ _ j _ rfl]

/-- A flip in the right segment. -/
theorem flip_right (x : Word m) (y : Word n) (i : Fin n) :
    flip (Fin.natAdd m i) (wordAppend x y) = wordAppend x (flip i y) := by
  funext k
  induction k using Fin.addCases with
  | left j =>
    rw [flip_ne (different j i), wordAppend_apply_left' _ _ j _ rfl,
      wordAppend_apply_left' _ _ j _ rfl]
  | right j =>
    by_cases hj : j = i
    · subst j
      rw [flip_same, wordAppend_apply_right' _ _ i _ rfl,
        wordAppend_apply_right' _ _ i _ rfl, flip_same]
    · rw [flip_ne (mt (Fin.natAdd_inj m).mp hj), wordAppend_apply_right' _ _ j _ rfl,
        wordAppend_apply_right' _ _ j _ rfl, flip_ne hj]

/-- Exactly one of the two segments changes. -/
theorem energy_tensor (a : Vec m) (b : Vec n) (c : Vec m) (d : Vec n) :
    energy (tensor a b) (tensor c d) = energy a c * dot b d + dot a c * energy b d := by
  unfold energy dot
  rw [Fin.sum_univ_add, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_app, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [flip_left, tensor_apply, tensor_apply]
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_app, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [flip_right, tensor_apply, tensor_apply]
    ring

end
end MonoidProduct.DyckSharp
