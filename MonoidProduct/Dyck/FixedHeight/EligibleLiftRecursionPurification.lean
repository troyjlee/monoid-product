import MonoidProduct.Dyck.FixedHeight.EligibleLiftRecursionConstruction
import MonoidProduct.Dyck.FixedHeight.PointwisePurification

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact pointwise purification adapter for eligible-lift preparation data

Raw cost is charged to raw good mass. Both are divided by the same actual
validity probability. No uniform probability lower bound is used or required.
-/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix Purification
open scoped Matrix

/-- Total exact label validity on every physical input, including erroneous searches. -/
noncomputable def liftValidity {n : ℕ} (q : ℕ) (J : Window) (S : PublicMask)
    (p : EligibleLiftOutput n) (x : M2Word n) : Bool := by
  classical
  exact decide (p.Valid q J S x)

/-- The useful raw event includes both exact validity and source-count progress. -/
noncomputable def liftGood {n : ℕ} (q M : ℕ) (J : Window) (S : PublicMask)
    (p : EligibleLiftOutput n) (x : M2Word n) : Bool := by
  classical
  exact decide (p.Valid q J S x ∧ EligibleLiftProgress q M J S x p)

/-- Useful raw labels are always genuinely valid. -/
theorem liftGood_valid {n : ℕ} (q M : ℕ) (J : Window) (S : PublicMask)
    (p : EligibleLiftOutput n) (x : M2Word n) (h : liftGood q M J S p x = true) :
    liftValidity q J S p x = true := by
  simp only [liftGood, decide_eq_true_eq] at h
  simp only [liftValidity, decide_eq_true_eq]
  exact h.1

/-- Actual raw good-label probability mass, before validity conditioning. -/
noncomputable def liftRawGoodMass {n : ℕ} (q M : ℕ) (J : Window) (S : PublicMask)
    (mass : EligibleLiftOutput n → Matrix (M2Word n) (M2Word n) ℝ) (x : M2Word n) : ℝ :=
  ∑ p, if liftGood q M J S p x = true then mass p x x else 0

/-- Raw local physical-query factors and the single cost-per-good-mass funding
inequality. This is an explicit preparation premise, not an existence assertion. -/
structure EligibleLiftRawData (n q : ℕ) (J : Window) (S : PublicMask)
    (Q : EligibleLiftParameters) where
  mass : EligibleLiftOutput n → Matrix (M2Word n) (M2Word n) ℝ
  prep : Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ
  validity : EligibleLiftOutput n →
    Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ
  mass_psd : ∀ p, (mass p).PosSemidef
  prep_psd : prep.PosSemidef
  validity_psd : ∀ p, (validity p).PosSemidef
  normalized : ∀ x, ∑ p, mass p x x = 1
  prep_factor : ∀ x y, gramROn id prep x y = 1 - ∑ p, mass p x y
  validity_factor : ∀ p x y, gramROn id (validity p) x y =
    if liftValidity q J S p x = liftValidity q J S p y then 0 else 1
  cost : M2Word n → ℝ
  validityCost : EligibleLiftOutput n → M2Word n → ℝ
  prep_load : ∀ side x, gramCostOn prep side x ≤ 2 * cost x
  validity_load : ∀ p side x, gramCostOn (validity p) side x ≤ validityCost p x
  success : ∀ x, 0 < labelGram mass (liftValidity q J S) true x x
  funding : ∀ x, 2 * cost x + ∑ p, mass p x x * validityCost p x ≤
    liftRawGoodMass q Q.M J S mass x * Q.C * Q.scale q J S x *
      countEnvelope Q.ε (liftCount q J S x)

/-- Raw cost and raw good mass produce normalized local data with exactly one
inputwise validity denominator. All purified support is mathematically exact. -/
theorem exists_liftPrepData_of_rawData {n q : ℕ} {J : Window} {S : PublicMask}
    {Q : EligibleLiftParameters} (R : EligibleLiftRawData n q J S Q) :
    Nonempty (EligibleLiftPrepData n q J S Q) := by
  classical
  let v : EligibleLiftOutput n → M2Word n → Bool := liftValidity q J S
  let good : EligibleLiftOutput n → M2Word n → Bool := liftGood q Q.M J S
  have hbad (x : M2Word n) : labelGram R.mass v false x x < 1 := by
    have h := (labelGram_diag_add R.mass v x).trans (R.normalized x)
    have hp := R.success x
    change 0 < labelGram R.mass v true x x at hp
    linarith
  obtain ⟨_,hunit,H,hH,hfactor,hload⟩ := purify_labels_pointwise id v
    R.prep_psd R.mass_psd R.validity_psd R.normalized R.success R.prep_factor
    R.prep_load R.validity_factor R.validity_load
  have hpsd := purifiedLabel_posSemidef R.mass_psd v hbad
  refine ⟨{
    mass := purifiedLabel R.mass v
    prep := H
    mass_psd := hpsd
    prep_psd := hH
    normalized := ?_
    supported := ?_
    prep_factor := ?_
    progressWeight := fun x => liftRawGoodMass q Q.M J S R.mass x / labelGram R.mass v true x x
    progress_nonneg := ?_
    progress := ?_
    prep_load := ?_
  }⟩
  · intro x
    have h := congrFun₂ (sum_purifiedLabel R.mass v) x x
    simpa only [Matrix.sum_apply, hunit x] using h
  · intro p x y hne
    constructor
    · by_contra hx
      apply hne
      exact purifiedLabel_invalid R.mass v p x y (by simp [v,liftValidity,hx])
    · by_contra hy
      apply hne
      simp [purifiedLabel,restrictKernel,Matrix.hadamard_apply,v,liftValidity,hy]
  · intro x y
    rw [hfactor]
    have h := congrFun₂ (sum_purifiedLabel R.mass v) x y
    simpa only [Matrix.sum_apply] using congrArg (fun z : ℝ => 1-z) h.symm
  · intro x
    apply div_nonneg _ (R.success x).le
    apply Finset.sum_nonneg
    intro p _
    split_ifs
    · exact (R.mass_psd p).diag_nonneg
    · exact le_refl _
  · intro x
    have he := purified_good_mass R.mass v good R.normalized
      (fun p x hg => liftGood_valid q Q.M J S p x hg) x
    change (∑ p, if good p x = true then purifiedLabel R.mass v p x x else 0) =
      liftRawGoodMass q Q.M J S R.mass x / labelGram R.mass v true x x at he
    rw [← he]
    apply Finset.sum_le_sum
    intro p _
    by_cases hg : good p x = true
    · have hp : EligibleLiftProgress q Q.M J S x p := by
        exact (of_decide_eq_true hg).2
      simp only [ite_eq_left hg, ite_eq_left hp]
      exact le_refl _
    · rw [ite_eq_right hg]
      exact ite_nonneg (hpsd p).diag_nonneg (le_refl _)
  · intro side x
    apply (hload side x).trans
    have hf : 2 * R.cost x + ∑ p, R.mass p x x * R.validityCost p x ≤
        liftRawGoodMass q Q.M J S R.mass x *
          (Q.C * Q.scale q J S x * countEnvelope Q.ε (liftCount q J S x)) := by
      simpa only [mul_assoc] using R.funding x
    have h := pointwise_progress_funding (R.success x) hf
    simpa only [v,mul_assoc] using h

/-- Actual raw local preparation and exact validity factors suffice for the one-family
asymmetric lift. Neither a recursive dual nor uniform success is assumed. -/
theorem exists_eligibleLiftProfileFamily_of_rawData (n q : ℕ) (J : Window) (S : PublicMask)
    (Q : EligibleLiftParameters)
    (hraw : ∀ H T, H.Within J → T.carrier = S.carrier → T.starts ⊆ S.starts → T.starts ≠ ∅ →
      Nonempty (EligibleLiftRawData n q H T Q)) :
    ∃ F : EligibleLiftFamily n (q + 1) J S,
      F.Feasible ∧ F.Profile Q.b Q.N Q.P Q.ε Q.A Q.B := by
  apply exists_eligibleLiftProfileFamily_of_prepData n q J S Q
  intro H T hH hT hS hne
  exact exists_liftPrepData_of_rawData (Classical.choice (hraw H T hH hT hS hne))

end MonoidProduct.FixedHeight
