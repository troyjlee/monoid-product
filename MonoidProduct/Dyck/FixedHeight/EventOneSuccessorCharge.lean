import MonoidProduct.Dyck.FixedHeight.EligibleLiftOneValidity
import MonoidProduct.Dyck.FixedHeight.PreparationChargeTools

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # All-input raw successor charge, including erroneous output paths -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation MonoidProduct.ColoredInversion
attribute [local instance] Classical.propDecidable

/-- Every publicly classified final span is also confined to the actual host. -/
theorem classifyEventOneSuccessor_span_host {n : ℕ} (J : Window) (S : PublicMask)
    (W : ℕ) (e : SourceHull n) (o : EligibleLabel n) :
    eventOneOutputSpan J (classifyEventOneSuccessor J S W e o) ≤ J.length := by
  unfold classifyEventOneSuccessor
  by_cases hg : eventOneSuccessorGuard J S W e
  · rw [ite_eq_left hg]
    have heJ := (mem_eligible.mp hg.1).2
    have hefin := hg.2.2.1
    cases o with
    | pair i j b =>
        dsimp only
        split_ifs with hf hs
        · have hfw := hf.2
          dsimp [SignedEvent.Within,cappedSuccessorWindow] at hfw
          dsimp [eventOneOutputSpan,Window.length]
          omega
        · have hfw := hf.2
          dsimp [SignedEvent.Within,cappedSuccessorWindow] at hfw
          dsimp [eventOneOutputSpan,Window.length]
          omega
        · exact Nat.zero_le _
    | zero =>
        dsimp only
        split_ifs
        · dsimp [eventOneOutputSpan,Window.length]
          omega
        · exact Nat.zero_le _
    | split i j => exact Nat.zero_le _
    | fail => exact Nat.zero_le _
  · rw [ite_eq_right hg]
    exact Nat.zero_le _

/-- The cap and original host jointly bound every classified span, without a promise. -/
theorem classifyEventOneSuccessor_span_min {n : ℕ} (J : Window) (S : PublicMask)
    (W : ℕ) (e : SourceHull n) (o : EligibleLabel n) :
    eventOneOutputSpan J (classifyEventOneSuccessor J S W e o) ≤ min J.length W :=
  le_min (classifyEventOneSuccessor_span_host J S W e o)
    (classifyEventOneSuccessor_span J S W e o)

/-- Every supported final output has the same all-path cap and is never EMPTY. -/
theorem eventOneSuccessor_support {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (e : SourceHull n) (x : M2Word n)
    (p : EligibleLiftOutput n) (hp : 0 < (eventOneSuccessor J S hhi W t e).prob x p) :
    p ≠ .empty ∧ eventOneOutputSpan J p ≤ min J.length W := by
  unfold eventOneSuccessor at hp
  split_ifs at hp with hg
  · obtain ⟨o,_,he⟩ := relabel_support _ _ x p hp
    rw [← he]
    exact ⟨classifyEventOneSuccessor_ne_empty J S W e o,
      classifyEventOneSuccessor_span_min J S W e o⟩
  · have he : p = .fail := by
      by_contra h
      simp [pure_prob,Ne.symm h] at hp
    subst p
    exact ⟨by simp,Nat.zero_le _⟩

/-- Public exact validity charge for nonempty output labels. EMPTY receives no
claim from this definition and is impossible on successor preparation paths. -/
noncomputable def eventOneSuccessorValidityCharge {n : ℕ} (J : Window)
    (p : EligibleLiftOutput n) : ℝ :=
  liftOneValidityConstant * Real.sqrt (eventOneOutputSpan J p : ℝ)

/-- The actual expected total validity cost pays only the physical cap on all inputs. -/
theorem eventOneSuccessor_validityCharge {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (e : SourceHull n) (x : M2Word n) :
    prepExpectation (eventOneSuccessor J S hhi W t e) x
      (eventOneSuccessorValidityCharge J) ≤
      liftOneValidityConstant * Real.sqrt (min J.length W : ℝ) := by
  let P := eventOneSuccessor J S hhi W t e
  let C := liftOneValidityConstant * Real.sqrt (min J.length W : ℝ)
  change (∑ p, P.prob x p * eventOneSuccessorValidityCharge J p) ≤ C
  calc
    _ ≤ ∑ p, P.prob x p * C := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : 0 < P.prob x p
      · apply mul_le_mul_of_nonneg_left _ (P.prob_nonneg x p)
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (by exact_mod_cast (eventOneSuccessor_support J S hhi W t e x p hp).2))
          liftOneValidityConstant_pos.le
      · have hz : P.prob x p = 0 := le_antisymm (le_of_not_gt hp) (P.prob_nonneg x p)
        simp only [hz,zero_mul,le_refl]
    _ = C := by rw [← Finset.sum_mul,P.sum_prob,one_mul]

/-- Actual preparation charge includes twice the physical query cost and the
expected total final-label validity load. No correctness or volume event is assumed. -/
theorem eventOneSuccessor_charge {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (e : SourceHull n) (x : M2Word n) :
    preparationCharge (eventOneSuccessor J S hhi W t e) x
      (eventOneSuccessorValidityCharge J) ≤
      (64 * cappedFinderLocalConstant 1 * ((t : ℝ)+32) + liftOneValidityConstant) *
        Real.sqrt (min J.length W : ℝ) := by
  change 2 * (eventOneSuccessor J S hhi W t e).cost x +
    prepExpectation (eventOneSuccessor J S hhi W t e) x
      (eventOneSuccessorValidityCharge J) ≤ _
  have hc := eventOneSuccessor_cost J S hhi W t e x
  have hv := eventOneSuccessor_validityCharge J S hhi W t e x
  nlinarith

/-- The complete successor charge fits the same fourth-root cap as its source finder. -/
theorem eventOneSuccessor_charge_fourthRoot {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (e : SourceHull n) (x : M2Word n) :
    preparationCharge (eventOneSuccessor J S hhi W t e) x
      (eventOneSuccessorValidityCharge J) ≤
      (64 * cappedFinderLocalConstant 1 * ((t : ℝ)+32) + liftOneValidityConstant) *
        finderRoot J.length W := by
  apply (eventOneSuccessor_charge J S hhi W t e x).trans
  rw [← Nat.cast_min]
  apply mul_le_mul_of_nonneg_left (sqrt_min_le_finderRoot J.length W)
  have := cappedFinderLocalConstant_nonneg (C := 1) (by norm_num)
  have := liftOneValidityConstant_pos
  positivity

/-- The original-carrier EMPTY factor may have any separate inputwise cost:
it contributes zero on this successor, whose supported labels are all nonempty. -/
theorem eventOneSuccessor_charge_of_nonempty {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (e : SourceHull n) (x : M2Word n)
    (cost : EligibleLiftOutput n → ℝ)
    (hcost : ∀ p, p ≠ .empty → cost p ≤ eventOneSuccessorValidityCharge J p) :
    preparationCharge (eventOneSuccessor J S hhi W t e) x cost ≤
      (64 * cappedFinderLocalConstant 1 * ((t : ℝ)+32) + liftOneValidityConstant) *
        finderRoot J.length W := by
  apply le_trans _ (eventOneSuccessor_charge_fourthRoot J S hhi W t e x)
  unfold preparationCharge
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro p _
  by_cases hp : 0 < (eventOneSuccessor J S hhi W t e).prob x p
  · exact mul_le_mul_of_nonneg_left
      (hcost p (eventOneSuccessor_support J S hhi W t e x p hp).1)
      (Preparation.prob_nonneg _ _ _)
  · have hz := le_antisymm (le_of_not_gt hp)
      (Preparation.prob_nonneg (eventOneSuccessor J S hhi W t e) x p)
    simp only [hz,zero_mul,le_refl]

end MonoidProduct.FixedHeight
