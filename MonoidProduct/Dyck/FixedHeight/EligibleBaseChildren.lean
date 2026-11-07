import MonoidProduct.Dyck.FixedHeight.EligibleBaseGeometry

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact reset-proportional OR continuation for the eligible dual -/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix
open scoped Matrix

/-- The negative scale depends only on public eligible sizes. On positives,
reset-proportional coefficients distribute the exact constraint over all positive children. -/
noncomputable def eligibleCoefficient {n : ℕ} (J H : Window) (S : PublicMask) (x : M2Word n) : ℝ :=
  if eligiblePredicate J S x then
    ((localResetCount x H S : ℝ) / localResetCount x J S) /
      separatorScale (carrierSize J S) (carrierSize H S)
  else separatorScale (carrierSize J S) (carrierSize H S)

/-- Orthogonal child workspaces retain the original physical query coordinates. -/
noncomputable abbrev eligibleSplitFamily {n : ℕ} (J : Window) (S : PublicMask) (i j : Fin n)
    (L : EligibleFamily n (J.leftChild i.val) S)
    (R : EligibleFamily n (J.rightChild j.val) S) : EligibleFamily n J S where
  dim := L.dim ⊕ R.dim
  fintypeDim := inferInstance
  vec x q := Sum.elim
    (fun a => eligibleCoefficient J (J.leftChild i.val) S x * L.vec x q a)
    (fun a => eligibleCoefficient J (J.rightChild j.val) S x * R.vec x q a)

/-- Exact load identity for the explicit eligible child vectors. -/
theorem eligibleSplitFamily_load {n : ℕ} (J : Window) (S : PublicMask) (i j : Fin n)
    (L : EligibleFamily n (J.leftChild i.val) S)
    (R : EligibleFamily n (J.rightChild j.val) S) (x : M2Word n) :
    (eligibleSplitFamily J S i j L R).load x =
      eligibleCoefficient J (J.leftChild i.val) S x ^ 2 * L.load x +
        eligibleCoefficient J (J.rightChild j.val) S x ^ 2 * R.load x := by
  simp only [EligibleFamily.load, eligibleSplitFamily, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  simp_rw [show ∀ (c a : ℝ), c * a * (c * a) = c ^ 2 * (a * a) by intros; ring]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The filtered exact constraint is the sum of the two scaled child constraints. -/
theorem eligibleSplitFamily_filteredSum {n : ℕ} (J : Window) (S : PublicMask) (i j : Fin n)
    (L : EligibleFamily n (J.leftChild i.val) S)
    (R : EligibleFamily n (J.rightChild j.val) S) (x y : M2Word n) :
    filteredSum (eligibleSplitFamily J S i j L R).vec
      (eligibleSplitFamily J S i j L R).vec x y =
      eligibleCoefficient J (J.leftChild i.val) S x *
        eligibleCoefficient J (J.leftChild i.val) S y * filteredSum L.vec L.vec x y +
      eligibleCoefficient J (J.rightChild j.val) S x *
        eligibleCoefficient J (J.rightChild j.val) S y * filteredSum R.vec R.vec x y := by
  unfold filteredSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  split_ifs
  · ring
  · simp only [eligibleSplitFamily, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;> ring

private theorem carrierSize_pos_of_count {n : ℕ} {x : M2Word n} {J : Window} {S : PublicMask}
    (hr : 0 < localResetCount x J S) : 0 < carrierSize J S := by
  have h := reset_active_public_bounds (extendWord x) J S
  exact lt_of_lt_of_le hr (h.1.trans (h.2.trans (startsSize_le J S)))

private theorem coefficient_constraint_term {n : ℕ} {J H : Window} {S : PublicMask}
    (F : EligibleFamily n H S) (hF : F.Feasible) {x y : M2Word n}
    (hx : eligiblePredicate J S x = true) (hy : eligiblePredicate J S y = false)
    (hyH : eligiblePredicate H S y = false) :
    eligibleCoefficient J H S x * eligibleCoefficient J H S y * filteredSum F.vec F.vec x y =
      (localResetCount x H S : ℝ) / localResetCount x J S := by
  simp only [eligibleCoefficient, hx, hy, ite_true, Bool.false_eq_true, ite_false]
  by_cases hr : localResetCount x H S = 0
  · simp [hr]
  · have hr' : 0 < localResetCount x H S := Nat.pos_of_ne_zero hr
    have hJ : 0 < (carrierSize J S : ℝ) := by
      exact_mod_cast carrierSize_pos_of_count (eligiblePredicate_true.mp hx)
    have hH : 0 < (carrierSize H S : ℝ) := by
      exact_mod_cast carrierSize_pos_of_count hr'
    rw [hF x y (eligiblePredicate_true.mpr hr') hyH, mul_one]
    exact div_mul_cancel₀ _ (separatorScale_pos hJ hH).ne'

/-- Public scales cancel, reset proportions sum to one, and zero-reset children
contribute zero: this is the exact oriented OR composition, not a chosen-child approximation. -/
theorem eligibleSplitFamily_constraint {n : ℕ} (J : Window) (S : PublicMask) (i j : Fin n)
    {L : EligibleFamily n (J.leftChild i.val) S}
    {R : EligibleFamily n (J.rightChild j.val) S}
    (hL : L.Feasible) (hR : R.Feasible) {x y : M2Word n}
    (hxv : EligibleSplitValid x J S i j) (hyv : EligibleSplitValid y J S i j)
    (hx : eligiblePredicate J S x = true) (hy : eligiblePredicate J S y = false) :
    filteredSum (eligibleSplitFamily J S i j L R).vec
      (eligibleSplitFamily J S i j L R).vec x y = 1 := by
  have hcx := (eligibleSplit_geometry hxv).1
  have hcy := (eligibleSplit_geometry hyv).1
  have hy0 := eligiblePredicate_false.mp hy
  have hyl : eligiblePredicate (J.leftChild i.val) S y = false := by
    apply eligiblePredicate_false.mpr
    omega
  have hyr : eligiblePredicate (J.rightChild j.val) S y = false := by
    apply eligiblePredicate_false.mpr
    omega
  rw [eligibleSplitFamily_filteredSum, coefficient_constraint_term L hL hx hy hyl,
    coefficient_constraint_term R hR hx hy hyr, ← add_div]
  have he : (localResetCount x (J.leftChild i.val) S : ℝ) +
      localResetCount x (J.rightChild j.val) S = localResetCount x J S := by exact_mod_cast hcx
  rw [he]
  apply div_self
  exact_mod_cast (eligiblePredicate_true.mp hx).ne'

/-- Both negative child loads are paid at a common profile by volume contraction. -/
theorem eligibleSplitFamily_negative_bound {n : ℕ} (J : Window) (S : PublicMask) (i j : Fin n)
    (L : EligibleFamily n (J.leftChild i.val) S)
    (R : EligibleFamily n (J.rightChild j.val) S) (x : M2Word n)
    (hv : EligibleSplitValid x J S i j) (hx : eligiblePredicate J S x = false)
    {K : ℝ} (hK : 0 ≤ K)
    (hL : L.load x ≤ Real.sqrt ((carrierSize (J.leftChild i.val) S : ℝ) +
      localVolume x (J.leftChild i.val) S) * K)
    (hR : R.load x ≤ Real.sqrt ((carrierSize (J.rightChild j.val) S : ℝ) +
      localVolume x (J.rightChild j.val) S) * K) :
    (eligibleSplitFamily J S i j L R).load x ≤
      Real.sqrt ((carrierSize J S : ℝ) + localVolume x J S) * K := by
  have hg := eligibleSplit_geometry hv
  have hk : 0 < (carrierSize J S : ℝ) := by
    exact_mod_cast
      (Finset.card_pos.mpr ⟨i.val, mem_carrier_of_mem_eligible hv.1⟩ : 0 < carrierSize J S)
  rw [eligibleSplitFamily_load]
  simp only [eligibleCoefficient, hx, Bool.false_eq_true, ite_false]
  exact eligibleScale_negative_pair_bound hk (by positivity) (by positivity)
    (by positivity) (by positivity) (by exact_mod_cast hg.2.2.1)
    (by exact_mod_cast hg.2.2.2) hK hL hR

private theorem eligible_positive_child_bound {n b : ℕ} {J H : Window} {S : PublicMask}
    (F : EligibleFamily n H S) (x : M2Word n) (hx : eligiblePredicate J S x = true)
    (A B : ℝ)
    (hF : eligiblePredicate H S x = true → F.load x ≤
      Real.sqrt ((b : ℝ) * carrierSize H S) *
        eligiblePositiveProfile A B (localActiveCount x H S) (localResetCount x H S)) :
    eligibleCoefficient J H S x ^ 2 * F.load x ≤
      Real.sqrt ((b : ℝ) * carrierSize J S) *
        ((localResetCount x H S : ℝ) / localResetCount x J S) ^ 2 *
        eligiblePositiveProfile A B (localActiveCount x H S) (localResetCount x H S) := by
  simp only [eligibleCoefficient, hx, ite_true]
  by_cases hr : localResetCount x H S = 0
  · simp [hr]
  · have hr' : 0 < localResetCount x H S := Nat.pos_of_ne_zero hr
    apply eligibleScale_positive_weighted
    · exact_mod_cast carrierSize_pos_of_count (eligiblePredicate_true.mp hx)
    · exact_mod_cast carrierSize_pos_of_count hr'
    · positivity
    · exact hF (eligiblePredicate_true.mpr hr')

/-- Reset-proportional positive continuation has exactly the scalar square-weighted form. -/
theorem eligibleSplitFamily_positive_bound {n b : ℕ} (J : Window) (S : PublicMask) (i j : Fin n)
    (L : EligibleFamily n (J.leftChild i.val) S)
    (R : EligibleFamily n (J.rightChild j.val) S) (x : M2Word n)
    (hx : eligiblePredicate J S x = true) (A B : ℝ)
    (hL : eligiblePredicate (J.leftChild i.val) S x = true → L.load x ≤
      Real.sqrt ((b : ℝ) * carrierSize (J.leftChild i.val) S) *
        eligiblePositiveProfile A B (localActiveCount x (J.leftChild i.val) S)
          (localResetCount x (J.leftChild i.val) S))
    (hR : eligiblePredicate (J.rightChild j.val) S x = true → R.load x ≤
      Real.sqrt ((b : ℝ) * carrierSize (J.rightChild j.val) S) *
        eligiblePositiveProfile A B (localActiveCount x (J.rightChild j.val) S)
          (localResetCount x (J.rightChild j.val) S)) :
    (eligibleSplitFamily J S i j L R).load x ≤
      Real.sqrt ((b : ℝ) * carrierSize J S) *
        eligiblePositiveContinuation A B (localResetCount x J S)
          ![(localResetCount x (J.leftChild i.val) S : ℝ) / localResetCount x J S,
            (localResetCount x (J.rightChild j.val) S : ℝ) / localResetCount x J S]
          ![localActiveCount x (J.leftChild i.val) S,
            localActiveCount x (J.rightChild j.val) S] := by
  have h₁ := eligible_positive_child_bound (b := b) L x hx A B hL
  have h₂ := eligible_positive_child_bound (b := b) R x hx A B hR
  have he := eligiblePositiveContinuation_eq_children A B (localResetCount x J S)
    ![localResetCount x (J.leftChild i.val) S, localResetCount x (J.rightChild j.val) S]
    ![localActiveCount x (J.leftChild i.val) S, localActiveCount x (J.rightChild j.val) S]
    (eligiblePredicate_true.mp hx)
  have hfun : (fun q : Fin 2 =>
      (![localResetCount x (J.leftChild i.val) S, localResetCount x (J.rightChild j.val) S] q : ℝ) /
        localResetCount x J S) =
      ![(localResetCount x (J.leftChild i.val) S : ℝ) / localResetCount x J S,
        (localResetCount x (J.rightChild j.val) S : ℝ) / localResetCount x J S] := by
    funext q
    fin_cases q <;> rfl
  rw [hfun] at he
  rw [← he, Fin.sum_univ_two, eligibleSplitFamily_load]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at *
  nlinarith

end MonoidProduct.FixedHeight.CarrierBase
