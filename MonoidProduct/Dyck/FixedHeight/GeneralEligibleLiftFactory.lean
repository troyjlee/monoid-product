import MonoidProduct.Dyck.FixedHeight.GeneralHeightProfiles
import MonoidProduct.Dyck.FixedHeight.HeightCoefficientPotential
import MonoidProduct.Dyck.FixedHeight.EligibleLiftEmptyCarrier

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Quantitative same-family extraction from actual raw preparation data

This is the final exact-dual adapter, not a discharge of the physical sampler
premises. Its raw-data argument must be filled by the finite measured sampler,
including zero-source inputs and all erroneous label charges.
-/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2

/-- All positive event levels have multiplicity exponent at most one half. -/
theorem heightDelta_half_le {t : ℕ} (ht : 1 ≤ t) : heightDelta t ≤ 1 / 2 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hp := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) ≤ 1) (n := s)
  simp only [heightDelta, pow_add, pow_one]
  nlinarith

/-- Public scales and the exact next scheduled exponent of a general event lift. -/
noncomputable def generalLiftBudget (b q : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    EligibleLiftParameters :=
  EligibleLiftParameters.ofBudget b 4
    (heightNegative 1 (q + 1) b) (heightPositive 1 (q + 1) b)
    (heightDelta (q + 1)) C (by norm_num)
    (heightNegative_pos (by norm_num) _ _).le
    (heightPositive_pos (by norm_num) _ _).le
    (heightDelta_pos _) (by linarith [heightDelta_half_le (Nat.succ_pos q)]) hC

/-- The leading induction coefficient does not depend on the public scale. -/
theorem generalLiftBudget_leading (b q : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    (generalLiftBudget b q C hC).A = (generalLiftBudget 1 q C hC).A := rfl

/-- The common output coefficient, enlarged to include primitive unit costs. -/
noncomputable def generalLiftCoefficient (q : ℕ) (C : ℝ) (hC : 0 ≤ C) : ℝ :=
  max 1 (generalLiftBudget 1 q C hC).A

/-- The actual potential factory loses only a reciprocal count exponent. -/
theorem generalLiftCoefficient_le (q : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    generalLiftCoefficient q C hC ≤ 6 * (5 * C / heightDelta (q + 1) + 1) := by
  unfold generalLiftCoefficient
  apply max_le
  · have hz : 0 ≤ 5 * C / heightDelta (q + 1) := by positivity [heightDelta_pos (q + 1)]
    linarith
  · have hh := EligibleLiftParameters.ofBudget_coefficient_le 1 4
      (heightNegative 1 (q + 1) 1) (heightPositive 1 (q + 1) 1)
      (heightDelta (q + 1)) C (by norm_num)
      (heightNegative_pos (by norm_num) _ _).le
      (heightPositive_pos (by norm_num) _ _).le
      (heightDelta_pos _) (heightDelta_half_le (Nat.succ_pos q)) hC
    convert hh using 1 <;> first | rfl | (push_cast; ring)

/-- Actual raw physical preparation data on the whole admitted public class
constructs one normalized next-level family with exact scheduled prefactors.
The two oriented load bounds come from this single constructed family. -/
theorem exists_generalEligibleLift_of_rawData (q G D : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hraw : ∀ (n b : ℕ) (J : Window) (S : PublicMask), J.hi ≤ n →
      GeneralCarrier G D b J S →
      Nonempty (EligibleLiftRawData n q J S (generalLiftBudget b q C hC))) :
    ∃ F : GeneralSamplerStage.DetectorFamily (q + 1) G D,
      F.negative = heightNegative (generalLiftCoefficient q C hC) (q + 1) ∧
      F.positive = heightPositive (generalLiftCoefficient q C hC) (q + 1) ∧
      F.exponent = heightDelta (q + 1) := by
  let K := generalLiftCoefficient q C hC
  have hK : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hex (n b : ℕ) (J : Window) (S : PublicMask) (hi : J.hi ≤ n)
      (hd : GeneralCarrier G D b J S) :
      ∃ F : EligibleLiftFamily n (q + 1) J S, F.Feasible ∧
        (∀ x, eventPredicate (q + 1) J S x = false → F.load x ≤
          heightNegative K (q + 1) b *
            Real.sqrt ((carrierSize J S : ℝ) + liftVolume (q + 1) J S x)) ∧
        (∀ x, eventPredicate (q + 1) J S x = true → F.load x ≤
          heightPositive K (q + 1) b * Real.sqrt ((b : ℝ) * carrierSize J S) *
            multiplicityEnvelope (heightDelta (q + 1)) (liftCount (q + 1) J S x)) := by
    let Q := generalLiftBudget b q C hC
    have hprep : ∀ H T, H.Within J → T.carrier = S.carrier → T.starts ⊆ S.starts →
        T.starts ≠ ∅ → Nonempty (EligibleLiftPrepData n q H T Q) := by
      intro H T hH hT _ _
      exact exists_liftPrepData_of_rawData
        ((hraw n b H T (hH.2.trans hi) ((hd.restrict hH).same_carrier hT)).some)
    obtain ⟨F, hF, hn, hp⟩ := exists_eligibleLiftVolumeMultiplicityFamily_of_prepData
      n q J S Q hprep
    have hA : Q.A ≤ K := (generalLiftBudget_leading b q C hC).le.trans
      (le_max_right _ _)
    refine ⟨F, hF, ?_, ?_⟩
    · intro x hx
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hA Q.negative_nonneg)
          (Real.sqrt_nonneg ((carrierSize J S : ℝ) + liftVolume (q + 1) J S x))
      apply (hn x hx).trans
      convert hm using 1 <;>
        dsimp [Q, generalLiftBudget, EligibleLiftParameters.ofBudget, heightNegative] <;> ring
    · intro x hx
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA Q.positive_nonneg)
          (Real.sqrt_nonneg ((b : ℝ) * carrierSize J S)))
        (show 0 ≤ multiplicityEnvelope (heightDelta (q + 1)) (liftCount (q + 1) J S x) by
          unfold multiplicityEnvelope; positivity)
      apply (hp x hx).trans
      convert hm using 1 <;>
        dsimp [Q, generalLiftBudget, EligibleLiftParameters.ofBudget, heightPositive] <;> ring
  choose F hF hn hp using hex
  refine ⟨{
    toGeneralEligibleWitness := {
      negative := heightNegative K (q + 1)
      positive := heightPositive K (q + 1)
      exponent := heightDelta (q + 1)
      negative_pos := heightNegative_pos hK0 (q + 1)
      positive_pos := heightPositive_pos hK0 (q + 1)
      exponent_nonneg := (heightDelta_pos _).le
      witness := F
      feasible := hF
      negative_load := hn
      positive_load := hp }
    negative_one_le := fun b _ => hK.trans (heightNegative_ge hK0.le (Nat.succ_pos q) b)
    positive_one_le := fun b _ => hK.trans (heightPositive_ge hK0.le (q + 1) b)
    exponent_pos := heightDelta_pos _
    exponent_half_le := heightDelta_half_le (Nat.succ_pos q) }, rfl, rfl, rfl⟩

end MonoidProduct.FixedHeight
