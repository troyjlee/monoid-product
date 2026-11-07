import MonoidProduct.Dyck.FixedHeight.GeneralEligibleNative
import MonoidProduct.Dyck.FixedHeight.EligibleLiftMeasured
import MonoidProduct.Stock.PreparationOutput

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Original-carrier EMPTY validity at arbitrary event height

The same original event family verifies EMPTY in every sparse and dense branch.
A false EMPTY on a positive source retains its multiplicity saving; it is not
charged the worst negative-input load or a dense-carrier substitute.
-/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Stock.PreparationOutput
open scoped Matrix

/-- EMPTY is the complement of eligible source existence on the original carrier. -/
theorem generalEmptyValidity_eq_not {n q : ℕ} (J : Window) (S : PublicMask) (x : M2Word n) :
    liftValidity q J S .empty x = !(eventPredicate q J S x) := by
  simp only [liftValidity, EligibleLiftOutput.Valid, eventPredicate]
  by_cases h : eventCount (extendWord x) J S.starts q = 0
  · simp [h]
  · simp [h, Nat.pos_of_ne_zero h]

/-- A one-family eligible witness has symmetric filtered cross-input products. -/
theorem EligibleLiftFamily.filtered_symm {n q : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) (x y : M2Word n) :
    filteredSum F.vec F.vec x y = filteredSum F.vec F.vec y x := by
  unfold filteredSum
  apply Finset.sum_congr rfl
  intro i _
  simp only [eq_comm, mul_comm]

/-- One physical eligible family gives total EMPTY mismatch factors, preserving
its inputwise load up to exactly a factor two. -/
noncomputable def generalEmptyValidityGram {n q : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) :
    Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ :=
  F.gram ⊙ outputMask (eventPredicate q J S)

/-- EMPTY validity factors are positive semidefinite finite physical-query Grams. -/
theorem generalEmptyValidityGram_psd {n q : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) : (generalEmptyValidityGram F).PosSemidef :=
  F.gram_posSemidef.hadamard (outputMask_posSemidef _)

/-- Exact total Boolean validity difference, including all same-output inputs. -/
theorem generalEmptyValidityGram_factor {n q : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) (hF : F.Feasible) (x y : M2Word n) :
    gramROn id (generalEmptyValidityGram F) x y =
      if liftValidity q J S .empty x = liftValidity q J S .empty y then 0 else 1 := by
  rw [generalEmptyValidityGram, gramROn_outputMask, F.gramROn,
    generalEmptyValidity_eq_not, generalEmptyValidity_eq_not]
  by_cases h : eventPredicate q J S x = eventPredicate q J S y
  · simp only [h, ite_true, mul_zero]
  · have hc : filteredSum F.vec F.vec x y = 1 := by
      cases hx : eventPredicate q J S x <;>
        cases hy : eventPredicate q J S y
      · exact False.elim (h (hx.trans hy.symm))
      · rw [F.filtered_symm]
        exact hF y x hy hx
      · exact hF x y hx hy
      · exact False.elim (h (hx.trans hy.symm))
    simp [h, hc]

/-- Both sides preserve twice the original inputwise eligible-family load. -/
theorem generalEmptyValidityGram_load {n q : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) (side : Bool) (x : M2Word n) :
    gramCostOn (generalEmptyValidityGram F) side x = 2 * F.load x := by
  rw [generalEmptyValidityGram, gramCostOn_outputMask, F.gramCostOn]


end MonoidProduct.FixedHeight
