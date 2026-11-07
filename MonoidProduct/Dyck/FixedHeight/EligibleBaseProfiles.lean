import MonoidProduct.Dyck.FixedHeight.EligibleBaseChildren

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Inputwise asymmetric profiles for the concrete eligible continuations -/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2
open MonoidProduct.Infix

/-- The two inputwise profile estimates required of a recursively constructed eligible family. -/
def EligibleFamily.Profile {n : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleFamily n J S) (b : ℕ) (A B : ℝ) : Prop :=
  (∀ x, eligiblePredicate J S x = false → F.load x ≤
    Real.sqrt ((carrierSize J S : ℝ) + localVolume x J S) *
      separatorProfile A B (localActiveCount x J S)) ∧
  (∀ x, eligiblePredicate J S x = true → F.load x ≤
    Real.sqrt ((b : ℝ) * carrierSize J S) *
      eligiblePositiveProfile A B (localActiveCount x J S) (localResetCount x J S))

/-- A common active-count upper bound controls the constructed negative continuation. -/
theorem eligibleSplitFamily_negative_profile {n b : ℕ} (J : Window) (S : PublicMask) (i j : Fin n)
    (L : EligibleFamily n (J.leftChild i.val) S)
    (R : EligibleFamily n (J.rightChild j.val) S) (x : M2Word n)
    (hv : EligibleSplitValid x J S i j) (hx : eligiblePredicate J S x = false)
    (A B : ℝ) (hB : 0 ≤ B) (hAB : B ≤ A) (r : ℕ)
    (hsL : localActiveCount x (J.leftChild i.val) S ≤ r)
    (hsR : localActiveCount x (J.rightChild j.val) S ≤ r)
    (hL : L.Profile b A B) (hR : R.Profile b A B) :
    (eligibleSplitFamily J S i j L R).load x ≤
      Real.sqrt ((carrierSize J S : ℝ) + localVolume x J S) * separatorProfile A B r := by
  have hg := (eligibleSplit_geometry hv).1
  have hr0 := eligiblePredicate_false.mp hx
  have hxL : eligiblePredicate (J.leftChild i.val) S x = false := by
    apply eligiblePredicate_false.mpr
    omega
  have hxR : eligiblePredicate (J.rightChild j.val) S x = false := by
    apply eligiblePredicate_false.mpr
    omega
  apply eligibleSplitFamily_negative_bound J S i j L R x hv hx
  · have h := separatorProfile_lower A B hB r
    linarith
  · exact (hL.1 x hxL).trans (mul_le_mul_of_nonneg_left
      (separatorProfile_mono A B hB hsL) (Real.sqrt_nonneg _))
  · exact (hR.1 x hxR).trans (mul_le_mul_of_nonneg_left
      (separatorProfile_mono A B hB hsR) (Real.sqrt_nonneg _))

/-- The exact two reset proportions for the split. -/
noncomputable def eligibleSplitWeights {n : ℕ} (J : Window) (S : PublicMask)
    (i j : Fin n) (x : M2Word n) : Fin 2 → ℝ :=
  ![(localResetCount x (J.leftChild i.val) S : ℝ) / localResetCount x J S,
    (localResetCount x (J.rightChild j.val) S : ℝ) / localResetCount x J S]

/-- Reset conservation makes the two nonnegative continuation weights sum to one. -/
theorem eligibleSplitWeights_sum {n : ℕ} {J : Window} {S : PublicMask} {i j : Fin n}
    {x : M2Word n} (hv : EligibleSplitValid x J S i j) (hx : eligiblePredicate J S x = true) :
    (∀ q, 0 ≤ eligibleSplitWeights J S i j x q) ∧ ∑ q, eligibleSplitWeights J S i j x q = 1 := by
  constructor
  · intro q
    fin_cases q <;> dsimp [eligibleSplitWeights] <;> positivity
  · simp only [eligibleSplitWeights, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [← add_div]
    have he : (localResetCount x (J.leftChild i.val) S : ℝ) +
        localResetCount x (J.rightChild j.val) S = localResetCount x J S := by
      exact_mod_cast (eligibleSplit_geometry hv).1
    rw [he]
    apply div_self
    exact_mod_cast (eligiblePredicate_true.mp hx).ne'

/-- Every valid split is nonincreasing for the constructed positive profile. -/
theorem eligibleSplitFamily_positive_profile {n b : ℕ} (J : Window) (S : PublicMask) (i j : Fin n)
    (L : EligibleFamily n (J.leftChild i.val) S)
    (R : EligibleFamily n (J.rightChild j.val) S) (x : M2Word n)
    (hv : EligibleSplitValid x J S i j) (hx : eligiblePredicate J S x = true)
    (A B : ℝ) (hB : 0 ≤ B) (hAB : 2 * B ≤ A)
    (hL : L.Profile b A B) (hR : R.Profile b A B) :
    (eligibleSplitFamily J S i j L R).load x ≤
      Real.sqrt ((b : ℝ) * carrierSize J S) *
        eligiblePositiveProfile A B (localActiveCount x J S) (localResetCount x J S) := by
  have hw := eligibleSplitWeights_sum hv hx
  have hrs := (reset_active_public_bounds (extendWord x) J S).1
  have hsum := (eligibleSplit_geometry hv).2.1
  apply (eligibleSplitFamily_positive_bound J S i j L R x hx A B (hL.2 x) (hR.2 x)).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply eligiblePositiveContinuation_le A B _ _ (eligibleSplitWeights J S i j x)
    ![localActiveCount x (J.leftChild i.val) S, localActiveCount x (J.rightChild j.val) S]
    hB hAB (eligiblePredicate_true.mp hx) hrs hw.1 hw.2
  intro q
  fin_cases q <;> dsimp [localActiveCount] at hsum ⊢ <;> omega

/-- A good active-balanced split saves the claimed positive potential amount,
including when only one child contains any resets. -/
theorem eligibleSplitFamily_positive_good {n b : ℕ} (J : Window) (S : PublicMask) (i j : Fin n)
    (L : EligibleFamily n (J.leftChild i.val) S)
    (R : EligibleFamily n (J.rightChild j.val) S) (x : M2Word n)
    (hv : EligibleSplitValid x J S i j) (hx : eligiblePredicate J S x = true)
    (A B : ℝ) (hB : 0 ≤ B) (hAB : 2 * B ≤ A)
    (hs : 128 ≤ localActiveCount x J S)
    (hsL : 10 * localActiveCount x (J.leftChild i.val) S ≤ 9 * localActiveCount x J S)
    (hsR : 10 * localActiveCount x (J.rightChild j.val) S ≤ 9 * localActiveCount x J S)
    (hL : L.Profile b A B) (hR : R.Profile b A B) :
    (eligibleSplitFamily J S i j L R).load x ≤
      Real.sqrt ((b : ℝ) * carrierSize J S) *
        (eligiblePositiveProfile A B (localActiveCount x J S) (localResetCount x J S) -
          B / (200 * Real.sqrt ((localActiveCount x J S : ℝ) + 1))) := by
  have hw := eligibleSplitWeights_sum hv hx
  have hrs := (reset_active_public_bounds (extendWord x) J S).1
  apply (eligibleSplitFamily_positive_bound J S i j L R x hx A B (hL.2 x) (hR.2 x)).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply eligiblePositiveContinuation_good A B _ _ (eligibleSplitWeights J S i j x)
    ![localActiveCount x (J.leftChild i.val) S, localActiveCount x (J.rightChild j.val) S]
    hB hAB (eligiblePredicate_true.mp hx) hrs hw.1 hw.2 hs
  intro q
  fin_cases q
  · exact hsL
  · exact hsR

end MonoidProduct.FixedHeight.CarrierBase
