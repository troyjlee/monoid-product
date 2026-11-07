import MonoidProduct.Dyck.FixedHeight.EligibleOneAugmentedCharge
import MonoidProduct.Dyck.FixedHeight.EligibleLiftRecursionConstants

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Fixed public constants for the actual eligible-level-two construction -/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2 CarrierDetectorStage EligibleOneIsolation

/-- Public operational parameters, independent of all hidden word counts and
volumes. The outer volume mixture replaces the initial harmless `W=k`. -/
def eligibleTwoRawParameters {n : ℕ} (b : ℕ) (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (hD : CarrierDensity b J S) : Parameters n where
  J := J
  S := S
  b := b
  B := 1
  C := 64
  W := carrierSize J S
  e := Nat.log 2 b + 20
  a := 2
  hi_le := hhi
  density := hD.lower
  thinning_pos := by norm_num

/-- Public budget parameters with the proved eighth-power multiplicity gain
and explicit fourth-power/logarithmic negative prefactor. -/
noncomputable def eligibleTwoBudget (b : ℕ) (C : ℝ) (hC : 0 ≤ C) : EligibleLiftParameters :=
  EligibleLiftParameters.ofBudget b 4
    ((b : ℝ) ^ (1 / 4 : ℝ) * levelTwoLog b) (levelTwoLog b) (1 / 8) C
    (by norm_num) (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg b) _) (sq_nonneg _))
    (sq_nonneg _) (by norm_num) (by norm_num) hC

/-- The budget's inputwise scale is precisely the one funded by the actual sampler. -/
theorem eligibleTwoBudget_scale {n : ℕ} (b : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (J : Window) (S : PublicMask) (x : M2Word n) :
    (eligibleTwoBudget b C hC).scale 1 J S x = levelTwoScale b J S x := rfl

/-- Its induction exponent is the claimed one eighth. -/
@[simp] theorem eligibleTwoBudget_exponent (b : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    (eligibleTwoBudget b C hC).ε = 1 / 8 := rfl

/-- All dependence on carrier density is in the stated public prefactors;
the induction's remaining leading coefficient is uniform in `b`. -/
theorem eligibleTwoBudget_leading_constant (b : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    (eligibleTwoBudget b C hC).A = (eligibleTwoBudget 1 C hC).A := rfl

/-- Changing only eligible starts never changes either public spacing bound. -/
theorem CarrierBase.CarrierDensity.same_carrier {b : ℕ} {J : Window} {S T : PublicMask}
    (hD : CarrierDensity b J S) (hc : T.carrier = S.carrier) : CarrierDensity b J T := by
  have he (H : Window) : carrierSize H T = carrierSize H S := by
    simp only [carrierSize, hc]
  refine ⟨⟨hD.lower.1, ?_⟩, ?_⟩
  · intro H hH hk
    rw [he]
    exact hD.lower.2 H hH (by rwa [he] at hk)
  · intro H hH
    rw [he]
    exact hD.upper H hH

/-- A positive local public carrier forces a correctly ordered nonempty host. -/
theorem window_ordered_of_carrier_pos {J : Window} {S : PublicMask}
    (hk : 0 < carrierSize J S) : J.lo ≤ J.hi := by
  have h := hk.trans_le (carrierSize_le_length J S)
  dsimp [Window.length] at h
  omega

end MonoidProduct.FixedHeight
