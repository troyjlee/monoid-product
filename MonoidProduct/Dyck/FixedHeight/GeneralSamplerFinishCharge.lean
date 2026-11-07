import MonoidProduct.Dyck.FixedHeight.GeneralSamplerFinish
import MonoidProduct.Dyck.FixedHeight.GeneralEligibleValidity
import MonoidProduct.Dyck.FixedHeight.GeneralEligibleEmptyValidity
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerValidity
import MonoidProduct.Dyck.FixedHeight.EventOneSuccessorCharge

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # All-path successor work and actual original-family validity charge -/
namespace MonoidProduct.FixedHeight.GeneralFinish
open MonoidProduct.M2 CarrierBase CarrierThinning GeneralSamplerStage GeneralIsolation
open Matrix QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
open MonoidProduct.ColoredInversion
attribute [local instance] Classical.propDecidable

/-- One original-family validity cost is used by every selected-mask branch.
EMPTY keeps the exact original same-family load and its multiplicity saving. -/
noncomputable def finalValidityCost {q n : ℕ} {J : Window} {S : PublicMask}
    (H : GeneralTerminal.LowerProductDual q) (E : EligibleLiftFamily n q J S)
    (x : Word n) (o : EligibleLiftOutput n) : ℝ :=
  if o = .empty then 2 * E.load x
  else generalLiftValidityConstant H * Real.sqrt (eventOneOutputSpan J o : ℝ)

/-- The continuation ledger is exactly the shared original-family sampler ledger. -/
theorem finalValidityCost_eq_general {q n : ℕ} {J : Window} {S : PublicMask}
    (H : GeneralTerminal.LowerProductDual q) (E : EligibleLiftFamily n q J S)
    (x : Word n) (o : EligibleLiftOutput n) :
    finalValidityCost H E x o = generalSamplerValidityCost E H x o := rfl

/-- All actual final-label validity costs are nonnegative. -/
theorem finalValidityCost_nonneg {q n : ℕ} {J : Window} {S : PublicMask}
    (H : GeneralTerminal.LowerProductDual q) (E : EligibleLiftFamily n q J S)
    (x : Word n) (o : EligibleLiftOutput n) : 0 ≤ finalValidityCost H E x o := by
  unfold finalValidityCost
  split_ifs
  · exact mul_nonneg (by norm_num) (E.load_nonneg x)
  · exact mul_nonneg (generalLiftValidityConstant_pos H).le (Real.sqrt_nonneg _)

/-- Total exact validity Grams for every final label, including malformed ones;
EMPTY is derived from the same original eligible family, never a dense substitute. -/
theorem exists_finalValidityGrams {q n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (H : GeneralTerminal.LowerProductDual q)
    (E : EligibleLiftFamily n q J S) (hE : E.Feasible) :
    ∃ V : EligibleLiftOutput n →
      Matrix (GramIdxOn (Word n) (Fin n)) (GramIdxOn (Word n) (Fin n)) ℝ,
      (∀ o, (V o).PosSemidef) ∧
      (∀ o x y, gramROn id (V o) x y =
        if liftValidity q J S o x = liftValidity q J S o y then 0 else 1) ∧
      ∀ o side x, gramCostOn (V o) side x ≤ finalValidityCost H E x o := by
  have hv (o : EligibleLiftOutput n) : ∃ V :
      Matrix (GramIdxOn (Word n) (Fin n)) (GramIdxOn (Word n) (Fin n)) ℝ,
      V.PosSemidef ∧
      (∀ x y, gramROn id V x y =
        if liftValidity q J S o x = liftValidity q J S o y then 0 else 1) ∧
      ∀ side x, gramCostOn V side x ≤ finalValidityCost H E x o := by
    by_cases ho : o = .empty
    · subst o
      exact ⟨generalEmptyValidityGram E,generalEmptyValidityGram_psd E,
        generalEmptyValidityGram_factor E hE,by
          intro side x
          simp only [finalValidityCost,ite_true,generalEmptyValidityGram_load,le_refl]⟩
    · obtain ⟨V,hV,hVR,hVC⟩ := exists_generalLiftNonemptyValidityGram H J S hhi o ho
      exact ⟨V,hV,hVR,by simpa only [finalValidityCost,ite_eq_right ho] using hVC⟩
  choose V hV hVR hVC using hv
  exact ⟨V,hV,hVR,hVC⟩

/-- Every actual successor output is nonempty and obeys both host and public
cap bounds, including erroneous source histories and search outcomes. -/
theorem generalSuccessor_support {q n : ℕ} (B : NativeBlockFamily q) (J : Window)
    (S : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ) (e : SourceHull n) (x : Word n)
    (o : EligibleLiftOutput n) (ho : 0 < (generalSuccessor B J S hhi W t e).prob x o) :
    o ≠ .empty ∧ eventOneOutputSpan J o ≤ min J.length W := by
  unfold generalSuccessor at ho
  split_ifs at ho
  · obtain ⟨a,_,he⟩ := relabel_support _ _ x o ho
    rw [← he]
    exact ⟨classifyEventOneSuccessor_ne_empty J S W e _,
      classifyEventOneSuccessor_span_min J S W e _⟩
  · have he : o = .fail := by
      by_contra h
      simp [Preparation.pure_prob,Ne.symm h] at ho
    subst o
    exact ⟨by simp,Nat.zero_le _⟩

/-- Original-family total verification costs on actual successor paths are
bounded solely by their public physical cap, with no successful-history conditioning. -/
theorem generalSuccessor_validityCharge {q n : ℕ} (B : NativeBlockFamily q)
    (J : Window) (S T : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ) (e : SourceHull n)
    (H : GeneralTerminal.LowerProductDual q) (E : EligibleLiftFamily n q J T) (x : Word n) :
    prepExpectation (generalSuccessor B J S hhi W t e) x (finalValidityCost H E x) ≤
      generalLiftValidityConstant H * Real.sqrt (min J.length W : ℝ) := by
  apply prepExpectation_le_of_support
  intro o ho
  have hs := generalSuccessor_support B J S hhi W t e x o ho
  rw [finalValidityCost,ite_eq_right hs.1]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hs.2))
    (generalLiftValidityConstant_pos H).le

/-- Actual successor plus total original-family validity charge fits the
fourth-root cap with an explicit linear lower-height coefficient. -/
theorem generalSuccessor_charge {q n : ℕ} (B : NativeBlockFamily q)
    (J : Window) (S T : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ) (e : SourceHull n)
    (H : GeneralTerminal.LowerProductDual q) (E : EligibleLiftFamily n q J T) (x : Word n) :
    preparationCharge (generalSuccessor B J S hhi W t e) x (finalValidityCost H E x) ≤
      (2 * generalEventSearchConstant B * (t+16) + generalLiftValidityConstant H) *
        finderRoot J.length W := by
  have hc := generalSuccessor_cost B J S hhi W t e x
  have hv := generalSuccessor_validityCharge B J S T hhi W t e H E x
  have hm : Real.sqrt (min J.length W : ℝ) ≤ finderRoot J.length W := by
    rw [← Nat.cast_min]
    exact sqrt_min_le_finderRoot _ _
  change 2 * (generalSuccessor B J S hhi W t e).cost x +
    prepExpectation (generalSuccessor B J S hhi W t e) x (finalValidityCost H E x) ≤ _
  have hcoeff : 0 ≤ 2 * generalEventSearchConstant B * (t+16) + generalLiftValidityConstant H := by
    have := generalEventSearchConstant_pos B
    have := generalLiftValidityConstant_pos H
    positivity
  have hmult := mul_le_mul_of_nonneg_left hm hcoeff
  nlinarith

/-- Every recorded isolated pivot has a uniform all-path successor and verifier
charge for the original eligible family, including absent and erroneous pivots. -/
theorem finishPivot_charge {q G D n : ℕ} (B : NativeBlockFamily q)
    (p : Parameters G D n) (H : GeneralTerminal.LowerProductDual q)
    (E : EligibleLiftFamily n q p.J p.S) (x : Word n)
    (o : p.Seed × Option (SourceHull n)) :
    preparationCharge (finishPivot B p o) x (finalValidityCost H E x) ≤
      (72 * generalEventSearchConstant B + generalLiftValidityConstant H) *
        finderRoot p.J.length (allowance p) := by
  obtain ⟨σ,v⟩ := o
  cases v with
  | none =>
    change 2 * 0 + prepExpectation (Preparation.pure (.fail : EligibleLiftOutput n)) x
      (finalValidityCost H E x) ≤ _
    rw [prepExpectation_pure]
    simp only [mul_zero,zero_add]
    simp only [finalValidityCost,reduceCtorEq,ite_false,eventOneOutputSpan,Nat.cast_zero,
      Real.sqrt_zero,mul_zero]
    have := generalEventSearchConstant_pos B
    have := generalLiftValidityConstant_pos H
    exact mul_nonneg (by positivity) (finderRoot_nonneg _ _)
  | some e =>
    have hc := generalSuccessor_charge B p.J (p.selected σ) p.S p.hi_le (allowance p) 20 e H E x
    norm_num at hc
    change preparationCharge (generalSuccessor B p.J (p.selected σ) p.hi_le (allowance p) 20 e) x _ ≤ _
    convert hc using 1 <;> ring

end MonoidProduct.FixedHeight.GeneralFinish
