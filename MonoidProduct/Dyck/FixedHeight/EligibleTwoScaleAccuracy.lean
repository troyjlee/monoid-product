import MonoidProduct.Dyck.FixedHeight.EligibleTwoScaleProbability
import MonoidProduct.Dyck.FixedHeight.PowerProfiles

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Public logarithmic accuracy and the real factor-one EMPTY branch -/
namespace MonoidProduct.FixedHeight.EligibleTwoPhysicalStage
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- A positive source count makes the factor-one false-NO probability no larger
than the elementary public error, without any random-mask tail. -/
theorem first_stage_no_small (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (x : M2Word n) (hs : 0 < liftCount 2 p.J (denseMask p.J) x) :
    (preparation F (p.atScale 0)).prob x none ≤ (1 / 2 : ℝ) ^ p.e := by
  have h := first_stage_no F p x hs
  have hs1 : (1 : ℝ) ≤ liftCount 2 p.J (denseMask p.J) x := by exact_mod_cast hs
  have hp : (2 : ℝ) ^ p.a ≤ ((liftCount 2 p.J (denseMask p.J) x : ℝ) + 1) ^ p.a :=
    pow_le_pow_left₀ (by norm_num) (by linarith) p.a
  apply h.trans
  unfold eligibleTargetError
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) p.e]

/-- The first bounded-schedule label is the same real factor-one EMPTY branch. -/
theorem boundedScalePreparation_first_prob (F : EligibleTwoDetectorFamily) {n : ℕ}
    (p : Parameters n) (D : ℕ) (x : M2Word n) :
    (boundedScalePreparation F p D).prob x 0 =
      (preparation F (p.atScale 0)).prob x none := by
  exact scalePreparation_prob_zero F p (Nat.log 2 (D * p.k) + 1) x

/-- Reserving label zero for EMPTY still leaves constant useful-scale mass on
positive inputs; the actual factor-one false NO is explicitly removed. -/
theorem boundedScalePreparation_good_nonzero (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    {D : ℕ} (hD : 1024 ≤ D) (ha : 0 < p.a) (hC : 64 ≤ p.C) (he : 8 ≤ p.e)
    (x : M2Word n) (hm : 0 < liftCount 2 p.J (denseMask p.J) x)
    (hV : liftVolume 2 p.J (denseMask p.J) x ≤ p.W) :
    (4 / 5 : ℝ) ≤ prepEventMass (boundedScalePreparation F p D) x
      (fun i => GoodScale (liftCount 2 p.J (denseMask p.J) x) i ∧ 0 < i.val) := by
  classical
  let P := boundedScalePreparation F p D
  let G : Fin (p.scaleDepth D + 1) → Prop := GoodScale (liftCount 2 p.J (denseMask p.J) x)
  have hg := boundedScalePreparation_good F p hD ha hC he x hm hV
  have hz : P.prob x 0 ≤ (1 / 256 : ℝ) := by
    rw [show P = boundedScalePreparation F p D from rfl, boundedScalePreparation_first_prob]
    have hee : (1 / 2 : ℝ) ^ p.e ≤ (1 / 2 : ℝ) ^ 8 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) he
    exact (first_stage_no_small F p x hm).trans (by norm_num at hee ⊢; exact hee)
  have hsplit : prepEventMass P x G ≤
      prepEventMass P x (fun i => G i ∧ 0 < i.val) + P.prob x 0 := by
    have hp (i : Fin (p.scaleDepth D + 1)) : (if G i then P.prob x i else 0) ≤
        (if G i ∧ 0 < i.val then P.prob x i else 0) +
          (if i = 0 then P.prob x i else 0) := by
      by_cases hi : i = 0
      · subst i
        simp only [Fin.val_zero, lt_self_iff_false, and_false, ite_false, ite_true, zero_add]
        split_ifs
        · exact le_rfl
        · exact P.prob_nonneg x 0
      · have hiv : 0 < i.val := by
          have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
          omega
        simp only [hiv, and_true, hi, ite_false, add_zero, le_refl]
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hp i)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    have hs : (∑ i : Fin (p.scaleDepth D + 1),
        if G i ∧ 0 < i.val then P.prob x i else 0) =
          prepEventMass P x (fun i => G i ∧ 0 < i.val) := by
      unfold prepEventMass
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : G i ∧ 0 < i.val <;> simp [hi]
    rw [hs] at h
    exact h
  change (4 / 5 : ℝ) ≤ prepEventMass P x (fun i => G i ∧ 0 < i.val)
  linarith

/-- On a genuinely empty source count, the real factor-one branch reports
EMPTY with high probability under the original volume promise. -/
theorem boundedScalePreparation_empty (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (D : ℕ) (ha : 0 < p.a) (hC : 0 < p.C) (hkW : 0 < p.k + p.W)
    (x : M2Word n) (hs : liftCount 2 p.J (denseMask p.J) x = 0)
    (hV : liftVolume 2 p.J (denseMask p.J) x ≤ p.W) :
    1 - 1 / (p.C : ℝ) - 2 * (1 / 2 : ℝ) ^ p.e ≤
      (boundedScalePreparation F p D).prob x 0 := by
  rw [boundedScalePreparation_first_prob]
  have h := preparation_yes_of_volume F (p.atScale 0) ha hC hkW x hV
  simp only [Parameters.atScale, pow_zero, Nat.cast_one, hs, Nat.cast_zero,
    zero_div, zero_add] at h
  have h' : (preparation F (p.atScale 0)).prob x (some ()) ≤
      1 / (p.C : ℝ) + 2 * (1 / 2 : ℝ) ^ p.e := by
    simpa only [Parameters.atScale, pow_zero] using h
  have hp := (preparation F (p.atScale 0)).sum_prob x
  rw [Fintype.sum_option] at hp
  simp only [Fintype.sum_unique] at hp
  change (preparation F (p.atScale 0)).prob x none +
    (preparation F (p.atScale 0)).prob x (some ()) = 1 at hp
  linarith

end MonoidProduct.FixedHeight.EligibleTwoPhysicalStage
