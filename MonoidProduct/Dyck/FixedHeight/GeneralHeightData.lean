import MonoidProduct.Dyck.FixedHeight.GeneralEligibleLiftFactory
import MonoidProduct.Dyck.FixedHeight.GeneralEligibleBase
import MonoidProduct.Dyck.FixedHeight.GeneralEligibleZero
import MonoidProduct.Dyck.FixedHeight.GeneralProductBases
import MonoidProduct.Dyck.FixedHeight.GeneralFinderHeightProfile

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Simultaneous physical data for a fixed finite induction horizon

This record contains proved exact duals and actual native physical routines.
Keeping all lower levels makes the event/product induction acyclic. Its
constructor is not assumed by the final theorem.
-/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase GeneralSamplerStage GeneralTerminal

/-- The common coefficient bounds all lower physical products and native
blocks; eligible witnesses have exact normalized public-scale prefactors. -/
structure HeightData (h t : ℕ) (H : ℝ) where
  coefficient_one : 1 ≤ H
  product : ∀ r, r ≤ t → LowerProductDual r
  product_bound : ∀ r hr, (product r hr).coefficient ≤ H
  block : ∀ r, r ≤ t → NativeBlockFamily r
  block_bound : ∀ r hr, (block r hr).coefficient ≤ H
  eligible : ∀ r, 1 ≤ r → r ≤ t →
    DetectorFamily r (carrierTierLower h r) (carrierTierUpper h r)
  negative : ∀ r h1 hr, (eligible r h1 hr).negative = heightNegative H r
  positive : ∀ r h1 hr, (eligible r h1 hr).positive = heightPositive H r
  exponent : ∀ r h1 hr, (eligible r h1 hr).exponent = heightDelta r

/-- The already-constructed current source witness on the next host's actual
thinned class. Exact density identities avoid a hidden change of physical scale. -/
noncomputable def HeightData.source {h t : ℕ} {H : ℝ} (P : HeightData h t H)
    (ht : 1 ≤ t) (hh : t + 1 ≤ h) :
    DetectorFamily t (4 * carrierTierLower h (t + 1))
      (carrierTierUpper h (t + 1) + 2) :=
  (P.eligible t ht le_rfl).restrictClass
    (carrierTierLower_step hh).ge (carrierTierUpper_step hh).ge

/-- Native level zero is ordinary physical OR, not an additional induction
hypothesis. Every other lower detector is extracted from its exact same dual. -/
noncomputable def HeightData.finders {h t : ℕ} {H : ℝ} (P : HeightData h t H)
    (hh : t + 1 ≤ h) (r : ℕ) (hr : r ≤ t) :
    GeneralNativeDetector r (4 * carrierTierLower h (t + 1))
      (carrierTierUpper h (t + 1) + 2) := by
  by_cases h1 : 1 ≤ r
  · exact ((P.eligible r h1 hr).restrictClass
      ((carrierTierLower_step hh).ge.trans (carrierTierLower_antitone h hr))
      ((carrierTierUpper_step hh).ge.trans (carrierTierUpper_antitone h hr))).toGeneralEligibleWitness.toNative
  · have hz : r = 0 := by omega
    subst r
    exact GeneralZero.native _ _

/-- The source's exact shape is inherited without any additional coefficient. -/
theorem HeightData.source_parameters {h t : ℕ} {H : ℝ} (P : HeightData h t H)
    (ht : 1 ≤ t) (hh : t + 1 ≤ h) :
    (P.source ht hh).negative = heightNegative H t ∧
    (P.source ht hh).positive = heightPositive H t ∧
    (P.source ht hh).exponent = heightDelta t :=
  ⟨P.negative t ht le_rfl, P.positive t ht le_rfl, P.exponent t ht le_rfl⟩

/-- Every lower native detector fits the current highest-level profile. -/
theorem HeightData.finders_profile {h t : ℕ} {H : ℝ} (P : HeightData h t H)
    (ht : 1 ≤ t) (hh : t + 1 ≤ h) (r : ℕ) (hr : r ≤ t) (b : ℕ) :
    (P.finders hh r hr).negative b ≤ heightNegative H t b ∧
    (P.finders hh r hr).positive b ≤ heightPositive H t b := by
  have hH : 0 ≤ H := by linarith [P.coefficient_one]
  unfold HeightData.finders
  split_ifs with h1
  · change (P.eligible r h1 hr).negative b ≤ _ ∧
      (P.eligible r h1 hr).positive b ≤ _
    rw [P.negative, P.positive]
    exact heightProfiles_mono hH hr b
  · have hz : r = 0 := by omega
    subst r
    change (1 : ℝ) ≤ heightNegative H t b ∧ 1 ≤ heightPositive H t b
    exact ⟨P.coefficient_one.trans (heightNegative_ge hH ht b),
      P.coefficient_one.trans (heightPositive_ge hH t b)⟩

/-- The actual current-height finder has the advertised half-volume-power
profile, with all density and nested-height costs explicit and linear in H. -/
theorem HeightData.finder_work_profile {h t : ℕ} {H : ℝ} (P : HeightData h t H)
    (ht : 1 ≤ t) (hh : t + 1 ≤ h) (b : ℕ) (hb : 0 < b) :
    GeneralFinder.workCoefficient P.block (P.finders hh) b t le_rfl ≤
      (32 * ((2 * (carrierTierUpper h (t + 1) + 2) + t + 1 : ℕ) : ℝ) *
        (80 + 16384 * (1 + finderRoot (2 * (carrierTierUpper h (t + 1) + 2)) 2)) *
        (33 : ℝ) ^ t) * H * (b : ℝ) ^ (heightTheta t / 2) *
      (1 + Real.log (b : ℝ)) ^ heightLogDegree t := by
  have hn : ∀ r hr, (P.finders hh r hr).negative b ≤
      H * (b : ℝ) ^ heightTheta t * (1 + Real.log (b : ℝ)) ^ heightLogDegree t := by
    intro r hr
    exact ((P.finders_profile ht hh r hr b).1).trans_eq (heightProfiles_eq hb H t).1
  have hp : ∀ r hr, (P.finders hh r hr).positive b ≤
      H * (1 + Real.log (b : ℝ)) ^ heightLogDegree t := by
    intro r hr
    exact ((P.finders_profile ht hh r hr b).2).trans_eq (heightProfiles_eq hb H t).2
  have hw := GeneralFinder.workCoefficient_profile P.block (P.finders hh) b
    (heightLogDegree t) hb H (heightTheta t) P.coefficient_one (heightTheta_nonneg ht)
    P.block_bound hn hp
  simpa only [Nat.cast_add, Nat.cast_ofNat] using hw

end MonoidProduct.FixedHeight
