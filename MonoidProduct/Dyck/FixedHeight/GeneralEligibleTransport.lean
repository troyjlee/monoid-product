import MonoidProduct.Dyck.FixedHeight.GeneralSamplerStage
import MonoidProduct.Dyck.FixedHeight.GeneralCarrierTiers

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Restricting the public class of an exact eligible family

All operations retain the identical physical vectors. Enlarging their scalar
bounds or narrowing the admitted public class does not optimize the two signs
independently and does not introduce a new oracle.
-/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase

/-- A family on a larger spacing class applies to every smaller class. -/
noncomputable def GeneralEligibleWitness.restrictClass {q G D G' D' : ℕ}
    (F : GeneralEligibleWitness q G D) (hG : G' ≤ G) (hD : D' ≤ D) :
    GeneralEligibleWitness q G' D' where
  negative := F.negative
  positive := F.positive
  exponent := F.exponent
  negative_pos := F.negative_pos
  positive_pos := F.positive_pos
  exponent_nonneg := F.exponent_nonneg
  witness n b J S hi hd := F.witness n b J S hi (hd.mono hG hD)
  feasible n b J S hi hd := F.feasible n b J S hi (hd.mono hG hD)
  negative_load n b J S hi hd := F.negative_load n b J S hi (hd.mono hG hD)
  positive_load n b J S hi hd := F.positive_load n b J S hi (hd.mono hG hD)

/-- Enlarged prefactors preserve one exact family and its multiplicity exponent. -/
noncomputable def GeneralEligibleWitness.enlarge {q G D : ℕ}
    (F : GeneralEligibleWitness q G D) (N P : ℕ → ℝ)
    (hN : ∀ b, F.negative b ≤ N b) (hP : ∀ b, F.positive b ≤ P b) :
    GeneralEligibleWitness q G D where
  negative := N
  positive := P
  exponent := F.exponent
  negative_pos b := (F.negative_pos b).trans_le (hN b)
  positive_pos b := (F.positive_pos b).trans_le (hP b)
  exponent_nonneg := F.exponent_nonneg
  witness := F.witness
  feasible := F.feasible
  negative_load n b J S hi hd x hx :=
    (F.negative_load n b J S hi hd x hx).trans
      (mul_le_mul_of_nonneg_right (hN b) (Real.sqrt_nonneg _))
  positive_load n b J S hi hd x hx :=
    (F.positive_load n b J S hi hd x hx).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hP b) (Real.sqrt_nonneg _))
        (by unfold multiplicityEnvelope; positivity))

/-- The normalized native schedule interface is inherited by public restriction. -/
noncomputable def GeneralSamplerStage.DetectorFamily.restrictClass
    {q G D G' D' : ℕ} (F : GeneralSamplerStage.DetectorFamily q G D)
    (hG : G' ≤ G) (hD : D' ≤ D) : GeneralSamplerStage.DetectorFamily q G' D' where
  toGeneralEligibleWitness := F.toGeneralEligibleWitness.restrictClass hG hD
  negative_one_le := F.negative_one_le
  positive_one_le := F.positive_one_le
  exponent_pos := F.exponent_pos
  exponent_half_le := F.exponent_half_le

/-- Enlarging coefficients preserves all schedule normalizations. -/
noncomputable def GeneralSamplerStage.DetectorFamily.enlarge {q G D : ℕ}
    (F : GeneralSamplerStage.DetectorFamily q G D) (N P : ℕ → ℝ)
    (hN : ∀ b, F.negative b ≤ N b) (hP : ∀ b, F.positive b ≤ P b) :
    GeneralSamplerStage.DetectorFamily q G D where
  toGeneralEligibleWitness := F.toGeneralEligibleWitness.enlarge N P hN hP
  negative_one_le b hb := (F.negative_one_le b hb).trans (hN b)
  positive_one_le b hb := (F.positive_one_le b hb).trans (hP b)
  exponent_pos := F.exponent_pos
  exponent_half_le := F.exponent_half_le

/-- A lower-level witness applies to every later public tier at the same scale. -/
noncomputable def GeneralEligibleWitness.atTier {h s t : ℕ}
    (F : GeneralEligibleWitness s (carrierTierLower h s) (carrierTierUpper h s))
    (hst : s ≤ t) :
    GeneralEligibleWitness s (carrierTierLower h t) (carrierTierUpper h t) :=
  F.restrictClass (carrierTierLower_antitone h hst) (carrierTierUpper_antitone h hst)

end MonoidProduct.FixedHeight
