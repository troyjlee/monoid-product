import MonoidProduct.Dyck.FixedHeight.GeneralCarrier
import MonoidProduct.Dyck.FixedHeight.EventOneSearch

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Horizon-dependent carrier allowances

Descending one event level multiplies the permitted lower-spacing constant by
four and adds two to the upper constant. Realized thinning retains exactly the
scale bB. No fixed-density closure under thinning is assumed.
-/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase CarrierThinning

/-- Lower-spacing allowance after at most h-t descending thinning steps. -/
def carrierTierLower (h t : ℕ) : ℕ := 16 * 4 ^ (h - t)

/-- Upper-spacing allowance after at most h-t descending thinning steps. -/
def carrierTierUpper (h t : ℕ) : ℕ := 16 + 2 * (h - t)

/-- Carrier admission for event level t in a fixed induction horizon h.
The range 1≤t≤h is imposed at the induction interface, not on physical masks. -/
abbrev TierCarrier (h t b : ℕ) (J : Window) (S : PublicMask) : Prop :=
  GeneralCarrier (carrierTierLower h t) (carrierTierUpper h t) b J S

/-- Every tier includes the original lower-spacing allowance. -/
theorem carrierTierLower_ge (h t : ℕ) : 16 ≤ carrierTierLower h t := by
  have hp : 1 ≤ (4:ℕ)^(h-t) := Nat.one_le_pow _ _ (by omega)
  unfold carrierTierLower
  omega

/-- Every tier includes the original upper-spacing allowance. -/
theorem carrierTierUpper_ge (h t : ℕ) : 16 ≤ carrierTierUpper h t := by
  unfold carrierTierUpper
  omega

/-- Descending to a lower level permits weaker lower spacing, never stronger. -/
theorem carrierTierLower_antitone (h : ℕ) {s t : ℕ} (hst : s ≤ t) :
    carrierTierLower h t ≤ carrierTierLower h s := by
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left hst h)

/-- Descending to a lower level permits weaker upper spacing, never stronger. -/
theorem carrierTierUpper_antitone (h : ℕ) {s t : ℕ} (hst : s ≤ t) :
    carrierTierUpper h t ≤ carrierTierUpper h s := by
  unfold carrierTierUpper
  omega

/-- Exact lower allowance needed for a realized thinning at the next level. -/
theorem carrierTierLower_step {h t : ℕ} (ht : t+1 ≤ h) :
    carrierTierLower h t = 4 * carrierTierLower h (t+1) := by
  have he : h-t = (h-(t+1))+1 := by omega
  simp only [carrierTierLower,he,pow_succ]
  omega

/-- Exact upper allowance needed for a realized thinning at the next level. -/
theorem carrierTierUpper_step {h t : ℕ} (ht : t+1 ≤ h) :
    carrierTierUpper h t = carrierTierUpper h (t+1) + 2 := by
  unfold carrierTierUpper
  omega

/-- Restricting only the physical host preserves tier admission. -/
theorem TierCarrier.restrict {h t b : ℕ} {J H : Window} {S : PublicMask}
    (hc : TierCarrier h t b J S) (hH : H.Within J) : TierCarrier h t b H S :=
  GeneralCarrier.restrict hc hH

/-- Deleting eligible starts does not change tier admission or physical scale. -/
theorem TierCarrier.restrictStarts {h t b : ℕ} {J : Window} {S : PublicMask}
    (hc : TierCarrier h t b J S) (E : Finset ℕ) (hE : E ⊆ S.starts) :
    TierCarrier h t b J (S.restrictStarts E hE) := hc.same_carrier rfl

/-- Every lower-level source call at the same scale is admitted by its own tier. -/
theorem TierCarrier.lower_level {h s t b : ℕ} {J : Window} {S : PublicMask}
    (hc : TierCarrier h t b J S) (hst : s ≤ t) : TierCarrier h s b J S :=
  hc.mono (carrierTierLower_antitone h hst) (carrierTierUpper_antitone h hst)

/-- Every actual public-list thinning of an admitted level-(t+1) base is an
admitted level-t base at exactly bB, with no input or probability conditions. -/
theorem TierCarrier.thin {h t b B : ℕ} {J : Window} {S : PublicMask}
    (hc : TierCarrier h (t+1) b J S) (ht : t+1 ≤ h)
    (hB : 0 < B) (σ : Mask S.carrier B) :
    TierCarrier h t (b*B) J (CarrierThinning.thin S hB σ) := by
  change GeneralCarrier (carrierTierLower h t) (carrierTierUpper h t) _ _ _
  rw [carrierTierLower_step ht,carrierTierUpper_step ht]
  exact GeneralCarrier.thin hc hB σ

/-- The old fixed-16 density class embeds into every tier without scale inflation. -/
theorem CarrierBase.CarrierDensity.tier {h t b : ℕ} {J : Window} {S : PublicMask}
    (hc : CarrierDensity b J S) : TierCarrier h t b J S :=
  hc.general.mono (carrierTierLower_ge h t) (carrierTierUpper_ge h t)

/-- Dense physical masks satisfy the initial explicit spacing class at scale one. -/
theorem denseMask_generalCarrier (J : Window) : GeneralCarrier 16 16 1 J (denseMask J) := by
  refine ⟨by omega,?_,?_⟩
  · intro H hH _
    rw [carrierSize_denseMask hH]
    omega
  · intro H hH
    rw [carrierSize_denseMask hH]
    omega

/-- Dense original words are admitted at every tier at the unaltered scale one. -/
theorem denseMask_tier (h t : ℕ) (J : Window) : TierCarrier h t 1 J (denseMask J) :=
  (denseMask_generalCarrier J).mono (carrierTierLower_ge h t) (carrierTierUpper_ge h t)

end MonoidProduct.FixedHeight
