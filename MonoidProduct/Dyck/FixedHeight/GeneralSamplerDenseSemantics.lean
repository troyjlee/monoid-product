import MonoidProduct.Dyck.FixedHeight.GeneralSamplerDenseFunding

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Dense-branch adequacy and unchanged original final validity/progress -/
namespace MonoidProduct.FixedHeight.GeneralDense
open MonoidProduct.M2 CarrierBase MonoidProduct.Infix.CappedQueryStopped

/-- Every dense label has exactly the original total validity predicate,
including EMPTY, rather than merely a one-way implication. -/
theorem valid_original {n q : ℕ} (J : Window) (S : PublicMask) (x : M2Word n)
    (o : EligibleLiftOutput n) : o.Valid q J (mask J S) x ↔ o.Valid q J S x := by
  cases o <;> rfl

/-- Every retained child has exactly its original eligible event count. -/
theorem child_count_original {n q : ℕ} (J : Window) (S : PublicMask) (x : M2Word n)
    (o : EligibleLiftOutput n) (a : Fin (eligibleLiftArity o)) :
    liftCount q (liftChildWindow J o a) (liftChildMask (mask J S) o a) x =
      liftCount q (liftChildWindow J o a) (liftChildMask S o a) x := by
  cases o <;> fin_cases a <;> rfl

/-- Deleting a source start from a child also preserves the original child
eligibility, so dense-carrier replacement cannot change recursive progress. -/
theorem progress_original {n q M : ℕ} (J : Window) (S : PublicMask) (x : M2Word n)
    (o : EligibleLiftOutput n) :
    EligibleLiftProgress q M J (mask J S) x o ↔ EligibleLiftProgress q M J S x o := by
  simp only [EligibleLiftProgress, child_count_original]
  rfl

/-- The single dense allowance is no smaller than its entire public carrier. -/
theorem allowance_carrier (q : ℕ) (J : Window) (S : PublicMask) :
    carrierSize J (mask J S) ≤ GeneralMixture.volumeFactor q*J.length := by
  rw [carrierSize_mask S ⟨le_rfl, le_rfl⟩]
  have h := GeneralMixture.volumeFactor_pos q
  nlinarith

/-- A concrete per-W sampler's adequate-allowance guarantee becomes unconditional
dense progress for the original eligibility and original final verifier. -/
theorem sampler_good {n q M : ℕ} (J : Window) (S : PublicMask)
    (P : PublicMask → ℕ → Preparation (Fin n) LazyLetter (EligibleLiftOutput n))
    (x : M2Word n) {d : ℝ}
    (hgood : ∀ W, carrierSize J (mask J S) ≤ W →
      lowerEventVolume (extendWord x) J (mask J S).starts (q+1) ≤ W →
      d ≤ prepEventMass (P (mask J S) W) x
        (fun o => o.Valid q J (mask J S) x ∧ EligibleLiftProgress q M J (mask J S) x o)) :
    d ≤ prepEventMass (sampler q J S P) x
      (fun o => o.Valid q J S x ∧ EligibleLiftProgress q M J S x o) := by
  have h := hgood _ (allowance_carrier q J S) (allowance_adequate q (extendWord x) J S)
  simpa only [valid_original, progress_original, sampler] using h

/-- The final actual assembly chooses either a public volume guess or one
public dense allowance, retaining the same original eligible starts throughout. -/
noncomputable def combined {n : ℕ} (q G b k : ℕ) (J : Window) (S : PublicMask)
    (c α : ℝ) (hc : 0 < c) (hc1 : c ≤ 1/2) (hα : 0 ≤ α) (hb : 1 ≤ (b:ℝ))
    (sparse : ℕ → Preparation (Fin n) LazyLetter (EligibleLiftOutput n))
    (dense : PublicMask → ℕ → Preparation (Fin n) LazyLetter (EligibleLiftOutput n)) :
    Preparation (Fin n) LazyLetter (EligibleLiftOutput n) :=
  augmented c α b hc hc1 hα hb (GeneralMixture.sampler q G b k sparse) (sampler q J S dense)

end MonoidProduct.FixedHeight.GeneralDense
