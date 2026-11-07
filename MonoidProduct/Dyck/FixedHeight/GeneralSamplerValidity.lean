import MonoidProduct.Dyck.FixedHeight.GeneralEligibleEmptyValidity
import MonoidProduct.Dyck.FixedHeight.GeneralEligibleValidity

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # One shared original-carrier total validity ledger at arbitrary height -/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2 QuantumQueryComplexity

/-- EMPTY uses the original same-dual input load in every branch. All other
labels use only lower-height physical products in their reported literal span. -/
noncomputable def generalSamplerValidityCost {n q : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) (P : GeneralTerminal.LowerProductDual q)
    (x : M2Word n) (o : EligibleLiftOutput n) : ℝ :=
  if o = .empty then 2 * F.load x
  else generalLiftValidityConstant P * Real.sqrt (eventOneOutputSpan J o : ℝ)

/-- Every output's exact verification charge is nonnegative on every input. -/
theorem generalSamplerValidityCost_nonneg {n q : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) (P : GeneralTerminal.LowerProductDual q)
    (x : M2Word n) (o : EligibleLiftOutput n) : 0 ≤ generalSamplerValidityCost F P x o := by
  unfold generalSamplerValidityCost
  split_ifs
  · exact mul_nonneg (by norm_num) (F.load_nonneg x)
  · exact mul_nonneg (generalLiftValidityConstant_pos P).le (Real.sqrt_nonneg _)

/-- Actual finite PSD validity matrices, including false labels, supplied from
the same original eligible dual and the lower full product. No verifier oracle
or promised correctness of the internal event searches is assumed. -/
theorem exists_generalSamplerValidityGrams {n q : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) (hF : F.Feasible)
    (P : GeneralTerminal.LowerProductDual q) (hhi : J.hi ≤ n) :
    ∃ V : EligibleLiftOutput n →
      Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ,
      (∀ o, (V o).PosSemidef) ∧
      (∀ o x y, gramROn id (V o) x y =
        if liftValidity q J S o x = liftValidity q J S o y then 0 else 1) ∧
      ∀ o side x, gramCostOn (V o) side x ≤ generalSamplerValidityCost F P x o := by
  classical
  have hex (o : EligibleLiftOutput n) :
      ∃ V : Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ,
        V.PosSemidef ∧
        (∀ x y, gramROn id V x y =
          if liftValidity q J S o x = liftValidity q J S o y then 0 else 1) ∧
        ∀ side x, gramCostOn V side x ≤ generalSamplerValidityCost F P x o := by
    by_cases he : o = .empty
    · subst o
      exact ⟨generalEmptyValidityGram F, generalEmptyValidityGram_psd F,
        generalEmptyValidityGram_factor F hF, fun side x => by
          rw [generalSamplerValidityCost, if_pos rfl, generalEmptyValidityGram_load]⟩
    · obtain ⟨V, hV, hR, hC⟩ := exists_generalLiftNonemptyValidityGram P J S hhi o he
      exact ⟨V, hV, hR, fun side x => by
        rw [generalSamplerValidityCost, if_neg he]
        exact hC side x⟩
  choose V hV hR hC using hex
  exact ⟨V,hV,hR,hC⟩

/-- The actual original-family EMPTY cost retains its full negative profile. -/
theorem GeneralEligibleWitness.empty_cost_negative {q G D n b : ℕ}
    (F : GeneralEligibleWitness q G D) (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (hD : GeneralCarrier G D b J S) (P : GeneralTerminal.LowerProductDual q)
    (x : M2Word n) (hx : liftCount q J S x = 0) :
    generalSamplerValidityCost (F.witness n b J S hhi hD) P x .empty ≤
      2 * F.negative b * Real.sqrt ((carrierSize J S : ℝ) + liftVolume q J S x) := by
  rw [generalSamplerValidityCost, if_pos rfl]
  have h := F.negative_load n b J S hhi hD x (eventPredicate_false.mpr hx)
  nlinarith

/-- On a false EMPTY output, the actual verifier retains the original positive
multiplicity saving, independent of sampled masks or dense-branch choices. -/
theorem GeneralEligibleWitness.empty_cost_positive {q G D n b : ℕ}
    (F : GeneralEligibleWitness q G D) (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (hD : GeneralCarrier G D b J S) (P : GeneralTerminal.LowerProductDual q)
    (x : M2Word n) (hx : 0 < liftCount q J S x) :
    generalSamplerValidityCost (F.witness n b J S hhi hD) P x .empty ≤
      2 * F.positive b * Real.sqrt ((b : ℝ) * carrierSize J S) *
        multiplicityEnvelope F.exponent (liftCount q J S x) := by
  rw [generalSamplerValidityCost, if_pos rfl]
  have h := F.positive_load n b J S hhi hD x (eventPredicate_true.mpr hx)
  nlinarith

end MonoidProduct.FixedHeight
