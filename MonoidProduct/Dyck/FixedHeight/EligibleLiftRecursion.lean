import MonoidProduct.Dyck.FixedHeight.EligibleLiftChildrenProfiles
import MonoidProduct.Dyck.FixedHeight.EligibleLiftChildGeometry
import MonoidProduct.Infix.SeparatorRecursion

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Conditional local preparation data for the exact eligible-event lift

Only local preparation matrices are assumed. Child query factors are constructed
explicitly, with one physical family providing both asymmetric bounds. The
progress probability is input dependent and is not replaced by a uniform lower bound.
-/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix Purification
open scoped Matrix

/-- Public numerical parameters for the two asymmetric induction profiles.
`N` and `P` can contain the required powers and polylogarithms of public `b`. -/
structure EligibleLiftParameters where
  b : ℕ
  M : ℕ
  N : ℝ
  P : ℝ
  ε : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  cutoff : 4 ≤ M
  negative_nonneg : 0 ≤ N
  positive_nonneg : 0 ≤ P
  exponent_pos : 0 < ε
  exponent_lt_one : ε < 1
  subtrahend_nonneg : 0 ≤ B
  preparation_nonneg : 0 ≤ C
  terminal_budget : (1 + countEnvelopeGain ε M) * B ≤ A
  positive_budget : (1 + countEnvelopeGain ε M) * B ≤ A * (1 - ε)
  progress_budget : C ≤ B * countEnvelopeGain ε M

/-- The physical scale uses volume on negative inputs and public carrier size on positives. -/
noncomputable def EligibleLiftParameters.scale (Q : EligibleLiftParameters)
    {n : ℕ} (q : ℕ) (J : Window) (S : PublicMask) (x : M2Word n) : ℝ :=
  if eventPredicate (q + 1) J S x then Q.P * Real.sqrt ((Q.b : ℝ) * carrierSize J S)
  else Q.N * Real.sqrt ((carrierSize J S : ℝ) + liftVolume (q + 1) J S x)

/-- The scalar part of the same family's two inputwise profiles. -/
noncomputable def EligibleLiftParameters.potential (Q : EligibleLiftParameters)
    {n : ℕ} (q : ℕ) (J : Window) (S : PublicMask) (x : M2Word n) : ℝ :=
  if eventPredicate (q + 1) J S x then
    multiplicityProfile Q.ε Q.A Q.B (liftCount q J S x) (liftCount (q + 1) J S x)
  else countProfile Q.ε Q.A Q.B (liftCount q J S x)

/-- Explicit source-count saving for one good label. -/
noncomputable def EligibleLiftParameters.saving (Q : EligibleLiftParameters)
    {n : ℕ} (q : ℕ) (J : Window) (S : PublicMask) (x : M2Word n) : ℝ :=
  Q.B * countEnvelopeGain Q.ε Q.M * countEnvelope Q.ε (liftCount q J S x)

/-- Public scales are nonnegative on every physical word. -/
theorem EligibleLiftParameters.scale_nonneg (Q : EligibleLiftParameters)
    {n : ℕ} (q : ℕ) (J : Window) (S : PublicMask) (x : M2Word n) : 0 ≤ Q.scale q J S x := by
  unfold EligibleLiftParameters.scale
  split_ifs <;> exact mul_nonneg (by first | exact Q.positive_nonneg | exact Q.negative_nonneg)
    (Real.sqrt_nonneg _)

/-- The good-label saving is nonnegative. -/
theorem EligibleLiftParameters.saving_nonneg (Q : EligibleLiftParameters)
    {n : ℕ} (q : ℕ) (J : Window) (S : PublicMask) (x : M2Word n) : 0 ≤ Q.saving q J S x := by
  exact mul_nonneg (mul_nonneg Q.subtrahend_nonneg
    (countEnvelopeGain_pos Q.exponent_pos Q.M (by have := Q.cutoff; omega)).le)
    (countEnvelope_pos _ _).le

/-- Terminal labels fit even the improved negative profile. -/
theorem EligibleLiftParameters.negative_good_nonneg (Q : EligibleLiftParameters) (s : ℕ) :
    0 ≤ countProfile Q.ε Q.A Q.B s -
      Q.B * countEnvelopeGain Q.ε Q.M * countEnvelope Q.ε s := by
  have hE := countEnvelope_le_one Q.exponent_pos.le s
  have hB := Q.subtrahend_nonneg
  have hg := (countEnvelopeGain_pos Q.exponent_pos Q.M (by have := Q.cutoff; omega)).le
  have hp := mul_le_mul_of_nonneg_left hE (mul_nonneg (by linarith) hB :
    0 ≤ (1 + countEnvelopeGain Q.ε Q.M) * Q.B)
  have hA := Q.terminal_budget
  unfold countProfile
  nlinarith

/-- Terminal labels fit even the improved positive profile. -/
theorem EligibleLiftParameters.positive_good_nonneg (Q : EligibleLiftParameters)
    {s r : ℕ} (hr : 0 < r) (hrs : r ≤ s) :
    0 ≤ multiplicityProfile Q.ε Q.A Q.B s r -
      Q.B * countEnvelopeGain Q.ε Q.M * countEnvelope Q.ε s := by
  have hg := (countEnvelopeGain_pos Q.exponent_pos Q.M (by have := Q.cutoff; omega)).le
  have h := multiplicityProfile_terminal (A := Q.A) Q.exponent_pos.le Q.subtrahend_nonneg
    (mul_nonneg Q.subtrahend_nonneg hg) (by nlinarith [Q.terminal_budget]) hr hrs
  linarith

/-- Both ordinary and improved potentials are nonnegative for every input. -/
theorem EligibleLiftParameters.potential_good_nonneg (Q : EligibleLiftParameters)
    {n : ℕ} (q : ℕ) (J : Window) (S : PublicMask) (x : M2Word n) :
    0 ≤ Q.potential q J S x - Q.saving q J S x := by
  unfold EligibleLiftParameters.potential EligibleLiftParameters.saving
  split_ifs with hx
  · exact Q.positive_good_nonneg (eventPredicate_true.mp hx)
      (eventCount_succ_le (extendWord x) J S.starts q)
  · exact Q.negative_good_nonneg _

/-- A recursive public state is contained in the parent, preserves its carrier,
and strictly decreases the length-plus-eligibility measure. -/
def LiftBelow (H : Window) (T : PublicMask) (J : Window) (S : PublicMask) : Prop :=
  H.Within J ∧ T.carrier = S.carrier ∧ T.starts ⊆ S.starts ∧
    eligibleLiftMeasure H T < eligibleLiftMeasure J S

/-- Every physically valid retained child satisfies the public recursive relation. -/
theorem lift_child_below {n q : ℕ} {J : Window} {S : PublicMask} {x : M2Word n}
    {p : EligibleLiftOutput n} (hv : p.Valid q J S x) (a : Fin (eligibleLiftArity p)) :
    LiftBelow (liftChildWindow J p a) (liftChildMask S p a) J S := by
  have h := lift_child_geometry hv a
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- A good label centrally contracts source count above the cutoff. Below the
cutoff, the strict physical count decrease already supplies the full saving. -/
def EligibleLiftProgress {n : ℕ} (q M : ℕ) (J : Window) (S : PublicMask)
    (x : M2Word n) (p : EligibleLiftOutput n) : Prop :=
  ∀ a : Fin (eligibleLiftArity p), M ≤ liftCount q J S x →
    4 * liftCount q (liftChildWindow J p a) (liftChildMask S p a) x ≤
      3 * liftCount q J S x

noncomputable instance {n : ℕ} (q M : ℕ) (J : Window) (S : PublicMask)
    (x : M2Word n) (p : EligibleLiftOutput n) : Decidable (EligibleLiftProgress q M J S x p) :=
  Classical.propDecidable _

/-- Normalized local data, supplied by an actual physical preparation and validity
purification. The cost is paid by the same inputwise progress mass `g(x)`. -/
structure EligibleLiftPrepData (n q : ℕ) (J : Window) (S : PublicMask)
    (Q : EligibleLiftParameters) where
  mass : EligibleLiftOutput n → Matrix (M2Word n) (M2Word n) ℝ
  prep : Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ
  mass_psd : ∀ p, (mass p).PosSemidef
  prep_psd : prep.PosSemidef
  normalized : ∀ x, ∑ p, mass p x x = 1
  supported : ∀ p x y, mass p x y ≠ 0 → p.Valid q J S x ∧ p.Valid q J S y
  prep_factor : ∀ x y, gramROn id prep x y = 1 - ∑ p, mass p x y
  progressWeight : M2Word n → ℝ
  progress_nonneg : ∀ x, 0 ≤ progressWeight x
  progress : ∀ x, progressWeight x ≤
    ∑ p, if EligibleLiftProgress q Q.M J S x p then mass p x x else 0
  prep_load : ∀ side x, gramCostOn prep side x ≤
    progressWeight x * Q.C * Q.scale q J S x * countEnvelope Q.ε (liftCount q J S x)

/-- Exact continuation uses the literal finite children of the measured output. -/
noncomputable abbrev liftContinuationFamily {n q : ℕ} (J : Window) (S : PublicMask)
    (child : ∀ H T, EligibleLiftFamily n (q + 1) H T) (p : EligibleLiftOutput n) :=
  liftChildFamily J S (liftChildWindow J p) (liftChildMask S p)
    (fun a => child (liftChildWindow J p a) (liftChildMask S p a))

/-- The PSD matrix of the concrete finite physical continuation. -/
noncomputable def liftContinuationGram {n q : ℕ} (J : Window) (S : PublicMask)
    (child : ∀ H T, EligibleLiftFamily n (q + 1) H T) (p : EligibleLiftOutput n) :=
  (liftContinuationFamily J S child p).gram

/-- Terminal labels have zero continuation load, not a full-product fallback. -/
theorem liftContinuation_load_terminal {n q : ℕ} (J : Window) (S : PublicMask)
    (child : ∀ H T, EligibleLiftFamily n (q + 1) H T) (p : EligibleLiftOutput n)
    (ha : eligibleLiftArity p = 0) (x : M2Word n) :
    (liftContinuationFamily J S child p).load x = 0 := by
  rw [liftChildFamily_load]
  apply Finset.sum_eq_zero
  intro a _
  have h := a.isLt
  omega

/-- Every common supported nonterminal label has exact filtered factor one;
common terminal labels are impossible across opposite outputs. -/
theorem liftContinuation_factor {n q : ℕ} {J : Window} {S : PublicMask}
    {Q : EligibleLiftParameters} (D : EligibleLiftPrepData n q J S Q)
    (child : ∀ H T, EligibleLiftFamily n (q + 1) H T)
    (hc : ∀ H T, LiftBelow H T J S → (child H T).Feasible)
    (p : EligibleLiftOutput n) (x y : M2Word n)
    (hx : eventPredicate (q + 1) J S x = true) (hy : eventPredicate (q + 1) J S y = false)
    (hm : D.mass p x y ≠ 0) : gramROn id (liftContinuationGram J S child p) x y = 1 := by
  obtain ⟨hvx,hvy⟩ := D.supported p x y hm
  by_cases ha : eligibleLiftArity p = 0
  · have he := lift_terminal_predicate_eq hvx hvy ha
    rw [hx,hy] at he
    contradiction
  · rw [liftContinuationGram, EligibleLiftFamily.gramROn]
    exact liftChildFamily_constraint J S _ _ _
      (fun a => hc _ _ (lift_child_below hvx a)) x y hx hy
      (lift_children_target_sum hvx (Nat.pos_of_ne_zero ha))
      (lift_children_target_sum hvy (Nat.pos_of_ne_zero ha))

/-- Corrected Gram combines the single local preparation with all concrete children. -/
noncomputable def liftStepGram {n q : ℕ} {J : Window} {S : PublicMask}
    {Q : EligibleLiftParameters} (D : EligibleLiftPrepData n q J S Q)
    (child : ∀ H T, EligibleLiftFamily n (q + 1) H T) :=
  correctedGram D.prep D.mass (liftContinuationGram J S child)

end MonoidProduct.FixedHeight
