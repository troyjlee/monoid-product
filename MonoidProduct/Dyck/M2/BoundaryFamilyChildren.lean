import MonoidProduct.Dyck.M2.BoundaryFamily

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Physical fourth-root OR composition at a signed M₂ reset -/
namespace MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix
open scoped Matrix

/-- Coefficient of the left child: both on negative inputs, only the chosen
positive child on positive inputs. -/
noncomputable def boundaryLeftCoefficient {n : ℕ} (A B : Boundary) (p : ResetLabel n)
    (x : M2Word n) : ℝ :=
  if boundaryWordPredicate A B x then
    if boundaryWordPredicate A (some (resetInput p.2.2)) (resetLeftWord x p.1) then
      1 / separatorScale n p.1.val else 0
  else separatorScale n p.1.val

/-- The right child is chosen on a positive input exactly when the left is
negative. This choice is input-dependent but the scale itself is not. -/
noncomputable def boundaryRightCoefficient {n : ℕ} (A B : Boundary) (p : ResetLabel n)
    (x : M2Word n) : ℝ :=
  if boundaryWordPredicate A B x then
    if boundaryWordPredicate A (some (resetInput p.2.2)) (resetLeftWord x p.1) then 0
    else 1 / separatorScale n ((n - (p.2.1.val + 1) : ℕ) : ℝ)
  else separatorScale n ((n - (p.2.1.val + 1) : ℕ) : ℝ)

/-- The explicit continuation family at a separator, with physical coordinate
pullback and orthogonal child workspaces. -/
noncomputable abbrev boundarySplitFamily {n : ℕ} (A B : Boundary) (p : ResetLabel n)
    (L : M2BoundaryFamily p.1.val A (some (resetInput p.2.2)))
    (R : M2BoundaryFamily (n - (p.2.1.val + 1)) (some (resetOutput p.2.2)) B) :
    M2BoundaryFamily n A B where
  dim := L.dim ⊕ R.dim
  fintypeDim := inferInstance
  vec x i := Sum.elim
    (fun a => boundaryLeftCoefficient A B p x * liftFamily (leftEmb p.1) L.vec x i a)
    (fun a => boundaryRightCoefficient A B p x * liftFamily (rightEmb p.2.1) R.vec x i a)

/-- The load splits into the two scaled child loads, without any extra factor. -/
theorem boundarySplitFamily_load {n : ℕ} (A B : Boundary) (p : ResetLabel n)
    (L : M2BoundaryFamily p.1.val A (some (resetInput p.2.2)))
    (R : M2BoundaryFamily (n - (p.2.1.val + 1)) (some (resetOutput p.2.2)) B) (x : M2Word n) :
    (boundarySplitFamily A B p L R).load x =
      boundaryLeftCoefficient A B p x ^ 2 * L.load (resetLeftWord x p.1) +
      boundaryRightCoefficient A B p x ^ 2 * R.load (resetRightWord x p.2.1) := by
  simp only [M2BoundaryFamily.load, boundarySplitFamily, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  simp_rw [show ∀ (c a : ℝ), c * a * (c * a) = c ^ 2 * (a * a) by intros; ring]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    load_liftFamily (leftEmb_injective p.1), load_liftFamily (rightEmb_injective p.2.1)]
  rfl

/-- Filtered continuation cross products split into their two scaled child terms. -/
theorem boundarySplitFamily_filteredSum {n : ℕ} (A B : Boundary) (p : ResetLabel n)
    (L : M2BoundaryFamily p.1.val A (some (resetInput p.2.2)))
    (R : M2BoundaryFamily (n - (p.2.1.val + 1)) (some (resetOutput p.2.2)) B) (x y : M2Word n) :
    filteredSum (boundarySplitFamily A B p L R).vec (boundarySplitFamily A B p L R).vec x y =
      boundaryLeftCoefficient A B p x * boundaryLeftCoefficient A B p y * filteredSum L.vec L.vec
        (resetLeftWord x p.1) (resetLeftWord y p.1) +
      boundaryRightCoefficient A B p x * boundaryRightCoefficient A B p y * filteredSum R.vec R.vec
        (resetRightWord x p.2.1) (resetRightWord y p.2.1) := by
  have hterm (i : Fin n) :
      (if x i = y i then 0 else ∑ a,
        (boundarySplitFamily A B p L R).vec x i a * (boundarySplitFamily A B p L R).vec y i a) =
      boundaryLeftCoefficient A B p x * boundaryLeftCoefficient A B p y *
        (if x i = y i then 0 else ∑ a,
          liftFamily (leftEmb p.1) L.vec x i a * liftFamily (leftEmb p.1) L.vec y i a) +
      boundaryRightCoefficient A B p x * boundaryRightCoefficient A B p y *
        (if x i = y i then 0 else ∑ a,
          liftFamily (rightEmb p.2.1) R.vec x i a * liftFamily (rightEmb p.2.1) R.vec y i a) := by
    split_ifs
    · ring
    · simp only [boundarySplitFamily, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;> ring
  simp only [filteredSum, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  change _ * filteredSum (liftFamily (leftEmb p.1) L.vec) (liftFamily (leftEmb p.1) L.vec) x y +
    _ * filteredSum (liftFamily (rightEmb p.2.1) R.vec) (liftFamily (rightEmb p.2.1) R.vec) x y = _
  rw [filteredSum_liftFamily (leftEmb_injective p.1),
    filteredSum_liftFamily (rightEmb_injective p.2.1)]
  rfl

/-- A common valid signed reset preserves exact oriented child feasibility.
An empty child cannot have opposite outputs, so no zero reciprocal is cancelled. -/
theorem boundarySplitFamily_constraint {n : ℕ} (A B : Boundary) (p : ResetLabel n)
    {L : M2BoundaryFamily p.1.val A (some (resetInput p.2.2))}
    {R : M2BoundaryFamily (n - (p.2.1.val + 1)) (some (resetOutput p.2.2)) B}
    (hL : L.Feasible) (hR : R.Feasible) {x y : M2Word n}
    (hxv : resetLabelValid x p) (hyv : resetLabelValid y p)
    (hx : boundaryWordPredicate A B x = true) (hy : boundaryWordPredicate A B y = false) :
    filteredSum (boundarySplitFamily A B p L R).vec
      (boundarySplitFamily A B p L R).vec x y = 1 := by
  have hcy := (boundaryWord_reset A B y p hyv).symm.trans hy
  obtain ⟨hyl, hyr⟩ := Bool.or_eq_false_iff.mp hcy
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt p.1.isLt
  rw [boundarySplitFamily_filteredSum]
  by_cases hxl : boundaryWordPredicate A (some (resetInput p.2.2))
      (resetLeftWord x p.1) = true
  · have hl : 0 < (p.1.val : ℝ) := by
      exact_mod_cast boundary_opposite_length_pos hxl hyl
    simp only [boundaryLeftCoefficient, boundaryRightCoefficient, hx, hy, hxl,
      ite_true, Bool.false_eq_true, ite_false, zero_mul, add_zero]
    rw [hL _ _ hxl hyl]
    have hs := separatorScale_cancel hn hl
    nlinarith
  · have hxl' := Bool.eq_false_iff.mpr hxl
    have hxr : boundaryWordPredicate (some (resetOutput p.2.2)) B
        (resetRightWord x p.2.1) = true := by
      have h := (boundaryWord_reset A B x p hxv).symm.trans hx
      simpa only [hxl', Bool.false_or] using h
    have hr : 0 < ((n - (p.2.1.val + 1) : ℕ) : ℝ) := by
      exact_mod_cast boundary_opposite_length_pos hxr hyr
    simp only [boundaryLeftCoefficient, boundaryRightCoefficient, hx, hy, hxl',
      ite_true, Bool.false_eq_true, ite_false, zero_mul, zero_add]
    rw [hR _ _ hxr hyr]
    have hs := separatorScale_cancel hn hr
    nlinarith

/-- Any zero-length family has zero load, including true constant boundary predicates. -/
theorem boundaryFamily_load_zero {n : ℕ} {A B : Boundary} (F : M2BoundaryFamily n A B)
    (x : M2Word n) (hn : n = 0) : F.load x = 0 := by
  subst n
  exact F.load_empty x

/-- Physical fourth-root scaling bounds the constructed continuation by its maximum
child profile. Empty children contribute zero, whether their public constant is true or false. -/
theorem boundarySplitFamily_load_le {n : ℕ} (A B : Boundary) (p : ResetLabel n)
    (L : M2BoundaryFamily p.1.val A (some (resetInput p.2.2)))
    (R : M2BoundaryFamily (n - (p.2.1.val + 1)) (some (resetOutput p.2.2)) B)
    (x : M2Word n) (hij : p.1.val < p.2.1.val) {KL KR : ℝ}
    (hKL : 0 ≤ KL) (hKR : 0 ≤ KR)
    (hL : L.load (resetLeftWord x p.1) ≤ Real.sqrt (p.1.val : ℝ) * KL)
    (hR : R.load (resetRightWord x p.2.1) ≤
      Real.sqrt ((n - (p.2.1.val + 1) : ℕ) : ℝ) * KR) :
    (boundarySplitFamily A B p L R).load x ≤ Real.sqrt (n : ℝ) * max KL KR := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt p.1.isLt
  have hlen : (p.1.val : ℝ) + ((n - (p.2.1.val + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by have := p.2.1.isLt; omega : p.1.val + (n - (p.2.1.val + 1)) ≤ n)
  rw [boundarySplitFamily_load]
  cases hx : boundaryWordPredicate A B x with
  | false =>
      simp only [boundaryLeftCoefficient, boundaryRightCoefficient, hx,
        Bool.false_eq_true, ite_false]
      exact separatorScale_negative_pair_bound hn (by positivity) (by positivity) hlen
        hKL hKR hL hR
  | true =>
      by_cases hl : boundaryWordPredicate A (some (resetInput p.2.2))
          (resetLeftWord x p.1) = true
      · simp only [boundaryLeftCoefficient, boundaryRightCoefficient, hx, hl,
          ite_true, zero_pow two_ne_zero, zero_mul, add_zero]
        by_cases hlenL : 0 < p.1.val
        · rw [separatorScale_reciprocal_sq]
          exact (separatorScale_positive_bound hn (by exact_mod_cast hlenL) hL).trans
            (mul_le_mul_of_nonneg_left (le_max_left KL KR) (Real.sqrt_nonneg _))
        · rw [boundaryFamily_load_zero _ _ (by omega), mul_zero]
          exact mul_nonneg (Real.sqrt_nonneg _) (hKL.trans (le_max_left _ _))
      · have hl' := Bool.eq_false_iff.mpr hl
        simp only [boundaryLeftCoefficient, boundaryRightCoefficient, hx, hl',
          ite_true, Bool.false_eq_true, ite_false, zero_pow two_ne_zero, zero_mul, zero_add]
        by_cases hlenR : 0 < n - (p.2.1.val + 1)
        · rw [separatorScale_reciprocal_sq]
          exact (separatorScale_positive_bound hn (by exact_mod_cast hlenR) hR).trans
            (mul_le_mul_of_nonneg_left (le_max_right KL KR) (Real.sqrt_nonneg _))
        · rw [boundaryFamily_load_zero _ _ (by omega), mul_zero]
          exact mul_nonneg (Real.sqrt_nonneg _) (hKR.trans (le_max_right _ _))

end MonoidProduct.M2
