import MonoidProduct.Dyck.FixedHeight.EligibleLiftRecursionPurification
import MonoidProduct.Dyck.FixedHeight.PreparationChargeTools

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact eligible-lift Gram data extracted from a measured preparation

The input is the actual finite retained-history physical preparation. Its
matrices, normalization and query factors are constructed, not assumed. Total
validity factors and raw progress funding remain the explicit local obligations.
-/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix Purification
open MonoidProduct.Infix.CappedQueryStopped
open scoped BigOperators

/-- Actual good-output mass is exactly the diagonal mass used by the recursion. -/
theorem liftRawGoodMass_preparation {n q : ℕ} (J : Window) (S : PublicMask) (M : ℕ)
    (P : Preparation (Fin n) LazyLetter (EligibleLiftOutput n)) (x : M2Word n) :
    liftRawGoodMass q M J S P.labelKernel x =
      prepEventMass P x (fun p => p.Valid q J S x ∧ EligibleLiftProgress q M J S x p) := by
  classical
  simp only [liftRawGoodMass, liftGood, decide_eq_true_eq,
    Preparation.labelKernel_diag, prepEventMass]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p.Valid q J S x ∧ EligibleLiftProgress q M J S x p <;> simp [h]

/-- Exact validity mass equals the probability of true final labels, with no
assumption that the internal finder or scale-estimation answers were correct. -/
theorem liftValidity_preparation_mass {n q : ℕ} (J : Window) (S : PublicMask)
    (P : Preparation (Fin n) LazyLetter (EligibleLiftOutput n)) (x : M2Word n) :
    labelGram P.labelKernel (liftValidity q J S) true x x =
      prepEventMass P x (fun p => p.Valid q J S x) := by
  classical
  simp only [labelGram, Matrix.sum_apply, restrictKernel, Matrix.of_apply,
    and_self, liftValidity, decide_eq_true_eq, Preparation.labelKernel_diag, prepEventMass]

/-- Construct all raw physical Gram data from a real finite preparation and
its total local verifiers. The sole numerical premise is the explicit charge
per actual useful-output mass, rather than any recursive dual premise. -/
noncomputable def EligibleLiftRawData.ofPreparation {n q : ℕ} {J : Window} {S : PublicMask}
    (Q : EligibleLiftParameters)
    (P : Preparation (Fin n) LazyLetter (EligibleLiftOutput n))
    (V : EligibleLiftOutput n →
      Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ)
    (hV : ∀ p, (V p).PosSemidef)
    (hVR : ∀ p x y, gramROn id (V p) x y =
      if liftValidity q J S p x = liftValidity q J S p y then 0 else 1)
    (cost : EligibleLiftOutput n → M2Word n → ℝ)
    (hcost : ∀ p side x, gramCostOn (V p) side x ≤ cost p x)
    (hs : ∀ x, 0 < prepEventMass P x (fun p => p.Valid q J S x))
    (hf : ∀ x, preparationCharge P x (fun p => cost p x) ≤
      prepEventMass P x (fun p => p.Valid q J S x ∧ EligibleLiftProgress q Q.M J S x p) *
        Q.C * Q.scale q J S x * countEnvelope Q.ε (liftCount q J S x)) :
    EligibleLiftRawData n q J S Q where
  mass := P.labelKernel
  prep := P.queryKernel
  validity := V
  mass_psd := P.labelKernel_posSemidef
  prep_psd := P.queryKernel_posSemidef
  validity_psd := hV
  normalized := P.gram_data.2.2.1
  prep_factor := P.gram_data.2.2.2.1
  validity_factor := hVR
  cost := P.cost
  validityCost := cost
  prep_load := P.gram_data.2.2.2.2
  validity_load := hcost
  success x := by rw [liftValidity_preparation_mass]; exact hs x
  funding x := by
    rw [liftRawGoodMass_preparation]
    simpa only [Preparation.labelKernel_diag, preparationCharge] using hf x

end MonoidProduct.FixedHeight
