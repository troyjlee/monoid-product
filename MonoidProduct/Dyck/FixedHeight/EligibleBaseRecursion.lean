import MonoidProduct.Dyck.FixedHeight.EligibleBaseProfiles

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Local Gram-data interface and exact assembly for the volume-sensitive eligible dual -/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix Purification
open scoped Matrix

/-- Balanced physical split labels are good; terminal labels have zero continuation. -/
def EligibleProgress {n : ℕ} (J : Window) (S : PublicMask) (x : M2Word n) : EligibleLabel n → Prop
  | .split i j => localActiveCount x (J.leftChild i.val) S ≤ 9 * localActiveCount x J S / 10 ∧
      localActiveCount x (J.rightChild j.val) S ≤ 9 * localActiveCount x J S / 10
  | _ => True

instance {n : ℕ} (J : Window) (S : PublicMask) (x : M2Word n) (p : EligibleLabel n) :
    Decidable (EligibleProgress J S x p) := by
  cases p <;> dsimp [EligibleProgress] <;> infer_instance

/-- Concrete local preparation data. Its matrices and bounds must be supplied by
actual physical-query preparation and exact-validity purification. -/
structure EligibleSeparatorGramData (n : ℕ) (J : Window) (S : PublicMask) (M : ℕ) (C g : ℝ) where
  mass : EligibleLabel n → Matrix (M2Word n) (M2Word n) ℝ
  prep : Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ
  mass_psd : ∀ p, (mass p).PosSemidef
  prep_psd : prep.PosSemidef
  normalized : ∀ x, ∑ p, mass p x x = 1
  supported : ∀ p x y, mass p x y ≠ 0 → p.LocalValid J S M x ∧ p.LocalValid J S M y
  prep_factor : ∀ x y, gramROn id prep x y = 1 - ∑ p, mass p x y
  prep_load : ∀ side x, gramCostOn prep side x ≤
    C * Real.sqrt (((carrierSize J S : ℝ) + localVolume x J S) /
      ((localActiveCount x J S : ℝ) + 1))
  no_small_split : ∀ x, localActiveCount x J S < M → ∀ i j, mass (.split i j) x x = 0
  progress : ∀ x, M ≤ localActiveCount x J S →
    g ≤ ∑ p, if EligibleProgress J S x p then mass p x x else 0

/-- Every label continuation is built from the two concrete physical child families. -/
noncomputable def eligibleContinuationGram {n : ℕ} (J : Window) (S : PublicMask)
    (child : ∀ H : Window, EligibleFamily n H S) :
    EligibleLabel n → Matrix (GramIdxOn (M2Word n) (Fin n))
      (GramIdxOn (M2Word n) (Fin n)) ℝ
  | .split i j => (eligibleSplitFamily J S i j (child (J.leftChild i.val))
      (child (J.rightChild j.val))).gram
  | _ => 0

/-- All explicitly constructed continuation matrices are PSD. -/
theorem eligibleContinuationGram_posSemidef {n : ℕ} (J : Window) (S : PublicMask)
    (child : ∀ H : Window, EligibleFamily n H S) (p : EligibleLabel n) :
    (eligibleContinuationGram J S child p).PosSemidef := by
  cases p
  · exact Matrix.PosSemidef.zero
  · exact EligibleFamily.gram_posSemidef _
  · exact Matrix.PosSemidef.zero
  · exact Matrix.PosSemidef.zero

/-- Shared valid terminal labels are impossible on opposite outputs; shared splits
satisfy the exact parent constraint by reset-proportional OR composition. -/
theorem eligibleContinuationGram_factor {n M : ℕ} {J : Window} {S : PublicMask} {C g : ℝ}
    (D : EligibleSeparatorGramData n J S M C g)
    (child : ∀ H : Window, EligibleFamily n H S)
    (hchild : ∀ H, H.Within J → H.length < J.length → (child H).Feasible)
    (p : EligibleLabel n) (x y : M2Word n)
    (hx : eligiblePredicate J S x = true) (hy : eligiblePredicate J S y = false)
    (hxy : D.mass p x y ≠ 0) : gramROn id (eligibleContinuationGram J S child p) x y = 1 := by
  obtain ⟨hxv, hyv⟩ := D.supported p x y hxy
  cases p with
  | pair i j b =>
      have h := eligible_pair_positive hyv
      rw [hy] at h
      contradiction
  | split i j =>
      have hw := eligibleSplit_windows hxv
      rw [eligibleContinuationGram, EligibleFamily.gramROn]
      exact eligibleSplitFamily_constraint J S i j
        (hchild _ hw.1 hw.2.2.1) (hchild _ hw.2.1 hw.2.2.2) hxv hyv hx hy
  | zero =>
      have h := eligiblePredicate_true.mp hx
      change localActiveCount x J S < M ∧ localResetCount x J S = 0 at hxv
      omega
  | fail => exact False.elim hxv

/-- The exact parent query Gram is preparation plus label-weighted child continuation. -/
noncomputable def eligibleStepGram {n M : ℕ} {J : Window} {S : PublicMask} {C g : ℝ}
    (D : EligibleSeparatorGramData n J S M C g)
    (child : ∀ H : Window, EligibleFamily n H S) :=
  correctedGram D.prep D.mass (eligibleContinuationGram J S child)

/-- A common active-count bound pays every weighted negative continuation. -/
theorem eligibleContinuation_negative_bound {n b M : ℕ} {J : Window} {S : PublicMask} {C g : ℝ}
    (D : EligibleSeparatorGramData n J S M C g)
    (child : ∀ H : Window, EligibleFamily n H S) (A B : ℝ) (hB : 0 ≤ B) (hAB : B ≤ A)
    (hload : ∀ H, H.Within J → H.length < J.length → (child H).Profile b A B)
    (p : EligibleLabel n) (side : Bool) (x : M2Word n) (hx : eligiblePredicate J S x = false)
    (r : ℕ) (hcount : ∀ i j, p = .split i j → EligibleSplitValid x J S i j →
      localActiveCount x (J.leftChild i.val) S ≤ r ∧
      localActiveCount x (J.rightChild j.val) S ≤ r) :
    D.mass p x x * gramCostOn (eligibleContinuationGram J S child p) side x ≤
      D.mass p x x * (Real.sqrt ((carrierSize J S : ℝ) + localVolume x J S) *
        separatorProfile A B r) := by
  have hw : 0 ≤ D.mass p x x := (D.mass_psd p).diag_nonneg
  have hK : 0 ≤ separatorProfile A B r := by
    have := separatorProfile_lower A B hB r
    linarith
  by_cases hp : D.mass p x x = 0
  · simp only [hp, zero_mul, le_refl]
  · have hxv := (D.supported p x x hp).1
    cases p with
    | fail => exact False.elim hxv
    | pair i j sign =>
        simp only [eligibleContinuationGram, gramCostOn, Matrix.zero_apply,
          Finset.sum_const_zero, mul_zero]
        exact mul_nonneg hw (mul_nonneg (Real.sqrt_nonneg _) hK)
    | zero =>
        simp only [eligibleContinuationGram, gramCostOn, Matrix.zero_apply,
          Finset.sum_const_zero, mul_zero]
        exact mul_nonneg hw (mul_nonneg (Real.sqrt_nonneg _) hK)
    | split i j =>
        have hwin := eligibleSplit_windows hxv
        obtain ⟨hsL, hsR⟩ := hcount i j rfl hxv
        rw [eligibleContinuationGram, EligibleFamily.gramCostOn]
        apply mul_le_mul_of_nonneg_left _ hw
        exact eligibleSplitFamily_negative_profile J S i j _ _ x hxv hx A B hB hAB r hsL hsR
          (hload _ hwin.1 hwin.2.2.1) (hload _ hwin.2.1 hwin.2.2.2)

/-- Every weighted positive continuation is bounded by the parent positive profile. -/
theorem eligibleContinuation_positive_bound {n b M : ℕ} {J : Window} {S : PublicMask} {C g : ℝ}
    (D : EligibleSeparatorGramData n J S M C g)
    (child : ∀ H : Window, EligibleFamily n H S) (A B : ℝ) (hB : 0 ≤ B) (hAB : 2 * B ≤ A)
    (hload : ∀ H, H.Within J → H.length < J.length → (child H).Profile b A B)
    (p : EligibleLabel n) (side : Bool) (x : M2Word n) (hx : eligiblePredicate J S x = true) :
    D.mass p x x * gramCostOn (eligibleContinuationGram J S child p) side x ≤
      D.mass p x x * (Real.sqrt ((b : ℝ) * carrierSize J S) *
        eligiblePositiveProfile A B (localActiveCount x J S) (localResetCount x J S)) := by
  have hw : 0 ≤ D.mass p x x := (D.mass_psd p).diag_nonneg
  have hK := eligiblePositiveProfile_good_nonneg A B (localActiveCount x J S)
    (localResetCount x J S) hB hAB (eligiblePredicate_true.mp hx)
    (reset_active_public_bounds (extendWord x) J S).1
  have hK' : 0 ≤ eligiblePositiveProfile A B (localActiveCount x J S) (localResetCount x J S) := by
    have hn : 0 ≤ B / (200 * Real.sqrt ((localActiveCount x J S : ℝ) + 1)) := by positivity
    linarith
  by_cases hp : D.mass p x x = 0
  · simp only [hp, zero_mul, le_refl]
  · have hxv := (D.supported p x x hp).1
    cases p with
    | fail => exact False.elim hxv
    | pair i j sign =>
        simp only [eligibleContinuationGram, gramCostOn, Matrix.zero_apply,
          Finset.sum_const_zero, mul_zero]
        exact mul_nonneg hw (mul_nonneg (Real.sqrt_nonneg _) hK')
    | zero =>
        simp only [eligibleContinuationGram, gramCostOn, Matrix.zero_apply,
          Finset.sum_const_zero, mul_zero]
        exact mul_nonneg hw (mul_nonneg (Real.sqrt_nonneg _) hK')
    | split i j =>
        have hwin := eligibleSplit_windows hxv
        rw [eligibleContinuationGram, EligibleFamily.gramCostOn]
        apply mul_le_mul_of_nonneg_left _ hw
        exact eligibleSplitFamily_positive_profile J S i j _ _ x hxv hx A B hB hAB
          (hload _ hwin.1 hwin.2.2.1) (hload _ hwin.2.1 hwin.2.2.2)

/-- Every good positive continuation gets the explicit active-count potential saving. -/
theorem eligibleContinuation_positive_good {n b M : ℕ} {J : Window} {S : PublicMask} {C g : ℝ}
    (D : EligibleSeparatorGramData n J S M C g)
    (child : ∀ H : Window, EligibleFamily n H S) (A B : ℝ) (hB : 0 ≤ B) (hAB : 2 * B ≤ A)
    (hload : ∀ H, H.Within J → H.length < J.length → (child H).Profile b A B)
    (p : EligibleLabel n) (side : Bool) (x : M2Word n) (hx : eligiblePredicate J S x = true)
    (hs : 128 ≤ localActiveCount x J S) (hpGood : EligibleProgress J S x p) :
    D.mass p x x * gramCostOn (eligibleContinuationGram J S child p) side x ≤
      D.mass p x x * (Real.sqrt ((b : ℝ) * carrierSize J S) *
        (eligiblePositiveProfile A B (localActiveCount x J S) (localResetCount x J S) -
          B / (200 * Real.sqrt ((localActiveCount x J S : ℝ) + 1)))) := by
  have hw : 0 ≤ D.mass p x x := (D.mass_psd p).diag_nonneg
  have hK := eligiblePositiveProfile_good_nonneg A B (localActiveCount x J S)
    (localResetCount x J S) hB hAB (eligiblePredicate_true.mp hx)
    (reset_active_public_bounds (extendWord x) J S).1
  by_cases hp : D.mass p x x = 0
  · simp only [hp, zero_mul, le_refl]
  · have hxv := (D.supported p x x hp).1
    cases p with
    | fail => exact False.elim hxv
    | pair i j sign =>
        simp only [eligibleContinuationGram, gramCostOn, Matrix.zero_apply,
          Finset.sum_const_zero, mul_zero]
        exact mul_nonneg hw (mul_nonneg (Real.sqrt_nonneg _) hK)
    | zero =>
        simp only [eligibleContinuationGram, gramCostOn, Matrix.zero_apply,
          Finset.sum_const_zero, mul_zero]
        exact mul_nonneg hw (mul_nonneg (Real.sqrt_nonneg _) hK)
    | split i j =>
        have hwin := eligibleSplit_windows hxv
        rw [eligibleContinuationGram, EligibleFamily.gramCostOn]
        apply mul_le_mul_of_nonneg_left _ hw
        apply eligibleSplitFamily_positive_good J S i j _ _ x hxv hx A B hB hAB hs
          (by change _ ≤ _ ∧ _ ≤ _ at hpGood; omega)
          (by change _ ≤ _ ∧ _ ≤ _ at hpGood; omega)
        · exact hload _ hwin.1 hwin.2.2.1
        · exact hload _ hwin.2.1 hwin.2.2.2

/-- Low active-count inputs have no split continuation; all their load is local preparation. -/
theorem eligibleStepGram_small {n M : ℕ} {J : Window} {S : PublicMask} {C g : ℝ}
    (D : EligibleSeparatorGramData n J S M C g)
    (child : ∀ H : Window, EligibleFamily n H S) (side : Bool) (x : M2Word n)
    (hx : localActiveCount x J S < M) :
    gramCostOn (eligibleStepGram D child) side x ≤
      C * Real.sqrt (((carrierSize J S : ℝ) + localVolume x J S) /
        ((localActiveCount x J S : ℝ) + 1)) := by
  rw [eligibleStepGram, separator_assembly_load]
  have hz : (∑ p, D.mass p x x * gramCostOn (eligibleContinuationGram J S child p) side x) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    cases p with
    | split i j => rw [D.no_small_split x hx i j, zero_mul]
    | pair i j b => simp [eligibleContinuationGram, gramCostOn]
    | zero => simp [eligibleContinuationGram, gramCostOn]
    | fail => simp [eligibleContinuationGram, gramCostOn]
  rw [hz, add_zero]
  exact D.prep_load side x

end MonoidProduct.FixedHeight.CarrierBase
