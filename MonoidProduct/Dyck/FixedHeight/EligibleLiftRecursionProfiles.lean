import MonoidProduct.Dyck.FixedHeight.EligibleLiftRecursion

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Inputwise progress pays both profiles with no second probability loss -/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix Purification
open scoped Matrix

/-- Any valid continuation obeys the common source-envelope improvement.
The result is about the actual finite physical vector family. -/
theorem liftContinuation_bound {n q : ℕ} {J : Window} {S : PublicMask}
    (Q : EligibleLiftParameters) (child : ∀ H T, EligibleLiftFamily n (q + 1) H T)
    (hchild : ∀ H T, LiftBelow H T J S → (child H T).Profile Q.b Q.N Q.P Q.ε Q.A Q.B)
    (p : EligibleLiftOutput n) (x : M2Word n) (hv : p.Valid q J S x)
    (c : ℝ) (hc : 1 ≤ c) (hcg : c ≤ 1 + countEnvelopeGain Q.ε Q.M)
    (hcounts : ∀ a, c * countEnvelope Q.ε (liftCount q J S x) ≤
      countEnvelope Q.ε (liftCount q (liftChildWindow J p a) (liftChildMask S p a) x)) :
    (liftContinuationFamily J S child p).load x ≤ Q.scale q J S x *
      (Q.potential q J S x - Q.B * (c - 1) * countEnvelope Q.ε (liftCount q J S x)) := by
  have hsaving : Q.B * (c - 1) * countEnvelope Q.ε (liftCount q J S x) ≤
      Q.saving q J S x := by
    unfold EligibleLiftParameters.saving
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) Q.subtrahend_nonneg)
      (countEnvelope_pos _ _).le
  by_cases ha : eligibleLiftArity p = 0
  · rw [liftContinuation_load_terminal J S child p ha x]
    exact mul_nonneg (Q.scale_nonneg q J S x)
      (by linarith [Q.potential_good_nonneg q J S x])
  · have ha' := Nat.pos_of_ne_zero ha
    have hg := lift_children_geometry hv ha'
    have hk : 0 < carrierSize J S := by
      apply carrierSize_pos_of_liftCount (q := q) (x := x)
      have he := lift_children_source_sum hv ha'
      change 0 < eventCount (extendWord x) J S.starts q
      omega
    have hF a := hchild _ _ (lift_child_below hv a)
    cases hx : eventPredicate (q + 1) J S x with
    | false =>
        have hK : 0 ≤ countProfile Q.ε Q.A Q.B (liftCount q J S x) -
            Q.B * (c - 1) * countEnvelope Q.ε (liftCount q J S x) := by
          have hp := Q.potential_good_nonneg q J S x
          simpa only [EligibleLiftParameters.potential, hx, Bool.false_eq_true, ite_false]
            using (show 0 ≤ Q.potential q J S x -
              Q.B * (c - 1) * countEnvelope Q.ε (liftCount q J S x) by linarith)
        simpa only [EligibleLiftParameters.scale, EligibleLiftParameters.potential, hx,
          Bool.false_eq_true, ite_false, liftContinuationFamily] using
          liftChildFamily_negative_profile J S _ _ _ x hx hk hg.1 hg.2.1 hg.2.2
            Q.N Q.P Q.ε Q.A Q.B c Q.negative_nonneg Q.subtrahend_nonneg hK hcounts hF
    | true =>
        have hA : c * Q.B ≤ Q.A * (1 - Q.ε) :=
          (mul_le_mul_of_nonneg_right hcg Q.subtrahend_nonneg).trans Q.positive_budget
        simpa only [EligibleLiftParameters.scale, EligibleLiftParameters.potential, hx,
          ite_true, liftContinuationFamily] using
          liftChildFamily_positive_profile J S _ _ _ x hx hg.1 Q.N Q.P Q.ε Q.A Q.B c
            Q.positive_nonneg Q.exponent_pos Q.exponent_lt_one Q.subtrahend_nonneg hc hA
            hcounts hF

/-- Ordinary supported labels never increase the two-profile potential. -/
theorem liftContinuation_weighted_bound {n q : ℕ} {J : Window} {S : PublicMask}
    {Q : EligibleLiftParameters} (D : EligibleLiftPrepData n q J S Q)
    (child : ∀ H T, EligibleLiftFamily n (q + 1) H T)
    (hchild : ∀ H T, LiftBelow H T J S → (child H T).Profile Q.b Q.N Q.P Q.ε Q.A Q.B)
    (p : EligibleLiftOutput n) (side : Bool) (x : M2Word n) :
    D.mass p x x * gramCostOn (liftContinuationGram J S child p) side x ≤
      D.mass p x x * (Q.scale q J S x * Q.potential q J S x) := by
  by_cases hm : D.mass p x x = 0
  · simp [hm]
  · have hv := (D.supported p x x hm).1
    rw [liftContinuationGram, EligibleLiftFamily.gramCostOn]
    apply mul_le_mul_of_nonneg_left _ (D.mass_psd p).diag_nonneg
    have hg := (countEnvelopeGain_pos Q.exponent_pos Q.M (by have := Q.cutoff; omega)).le
    simpa using liftContinuation_bound Q child hchild p x hv 1 (le_refl 1) (by linarith)
      (fun a => by
        simpa using (countEnvelope_antitone Q.exponent_pos.le (lift_child_source_lt hv a).le))

/-- Good supported labels save the same source potential on both input signs. -/
theorem liftContinuation_weighted_good {n q : ℕ} {J : Window} {S : PublicMask}
    {Q : EligibleLiftParameters} (D : EligibleLiftPrepData n q J S Q)
    (child : ∀ H T, EligibleLiftFamily n (q + 1) H T)
    (hchild : ∀ H T, LiftBelow H T J S → (child H T).Profile Q.b Q.N Q.P Q.ε Q.A Q.B)
    (p : EligibleLiftOutput n) (side : Bool) (x : M2Word n)
    (hgood : EligibleLiftProgress q Q.M J S x p) :
    D.mass p x x * gramCostOn (liftContinuationGram J S child p) side x ≤
      D.mass p x x * (Q.scale q J S x * (Q.potential q J S x - Q.saving q J S x)) := by
  by_cases hm : D.mass p x x = 0
  · simp [hm]
  · have hv := (D.supported p x x hm).1
    rw [liftContinuationGram, EligibleLiftFamily.gramCostOn]
    apply mul_le_mul_of_nonneg_left _ (D.mass_psd p).diag_nonneg
    have hg := (countEnvelopeGain_pos Q.exponent_pos Q.M (by have := Q.cutoff; omega)).le
    simpa only [add_sub_cancel_left, EligibleLiftParameters.saving] using
      liftContinuation_bound Q child hchild p x hv (1 + countEnvelopeGain Q.ε Q.M)
        (by linarith) (le_refl _) (fun a => countEnvelope_child_improvement Q.exponent_pos.le
          Q.M _ _ Q.cutoff (lift_child_source_lt hv a) (hgood a))

/-- A single exact step satisfies both asymmetric profiles simultaneously.
The inputwise progress mass pays preparation directly, without a uniform-success assumption. -/
theorem liftStepGram_profile {n q : ℕ} {J : Window} {S : PublicMask}
    {Q : EligibleLiftParameters} (D : EligibleLiftPrepData n q J S Q)
    (child : ∀ H T, EligibleLiftFamily n (q + 1) H T)
    (hchild : ∀ H T, LiftBelow H T J S → (child H T).Profile Q.b Q.N Q.P Q.ε Q.A Q.B)
    (side : Bool) (x : M2Word n) :
    gramCostOn (liftStepGram D child) side x ≤ Q.scale q J S x * Q.potential q J S x := by
  classical
  rw [liftStepGram, separator_assembly_load]
  have hc := weighted_progress_bound (fun p => D.mass p x x)
    (fun p => D.mass p x x * gramCostOn (liftContinuationGram J S child p) side x)
    (EligibleLiftProgress q Q.M J S x) (D.normalized x)
    (mul_le_mul_of_nonneg_left (sub_le_self _ (Q.saving_nonneg q J S x)) (Q.scale_nonneg q J S x))
    (fun p => liftContinuation_weighted_bound D child hchild p side x)
    (fun p hp => liftContinuation_weighted_good D child hchild p side x hp)
    (D.progress x)
  have hp := mul_le_mul_of_nonneg_left Q.progress_budget
    (mul_nonneg (D.progress_nonneg x)
      (mul_nonneg (Q.scale_nonneg q J S x) (countEnvelope_pos Q.ε (liftCount q J S x)).le))
  have hl := add_le_add (D.prep_load side x) hc
  unfold EligibleLiftParameters.saving at hl
  nlinarith

/-- On a zero-source input every supported output is exactly EMPTY. No bounded-count
branch is silently turned into a full-product terminal. -/
theorem lift_valid_of_source_zero {n q : ℕ} {J : Window} {S : PublicMask} {x : M2Word n}
    {p : EligibleLiftOutput n} (hv : p.Valid q J S x) (hz : liftCount q J S x = 0) :
    p = .empty := by
  cases p with
  | fail => exact False.elim hv
  | empty => rfl
  | pair e f =>
      have hr := eventPredicate_true.mp (lift_pair_positive hv)
      have hs := eventCount_succ_le (extendWord x) J S.starts q
      change eventCount (extendWord x) J S.starts q = 0 at hz
      omega
  | split e f =>
      have hs := (lift_split_geometry hv).2.1
      change eventCount (extendWord x) J S.starts q = 0 at hz
      omega
  | endEvent e =>
      have hs := (lift_end_geometry hv).2.1
      change eventCount (extendWord x) J S.starts q = 0 at hz
      omega

/-- Zero actual source count gives no continuation cost on any preparation label. -/
theorem liftStepGram_source_zero {n q : ℕ} {J : Window} {S : PublicMask}
    {Q : EligibleLiftParameters} (D : EligibleLiftPrepData n q J S Q)
    (child : ∀ H T, EligibleLiftFamily n (q + 1) H T) (side : Bool) (x : M2Word n)
    (hz : liftCount q J S x = 0) :
    gramCostOn (liftStepGram D child) side x = gramCostOn D.prep side x := by
  rw [liftStepGram, separator_assembly_load]
  suffices (∑ p, D.mass p x x * gramCostOn (liftContinuationGram J S child p) side x) = 0 by
    rw [this, add_zero]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hm : D.mass p x x = 0
  · simp [hm]
  · have hp := lift_valid_of_source_zero (D.supported p x x hm).1 hz
    subst p
    rw [liftContinuationGram, EligibleLiftFamily.gramCostOn,
      liftContinuation_load_terminal J S child .empty rfl x, mul_zero]

end MonoidProduct.FixedHeight
