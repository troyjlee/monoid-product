import MonoidProduct.Dyck.FixedHeight.EligibleTwoNative
import MonoidProduct.Dyck.FixedHeight.EligibleLiftDetectorCount

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional count-adaptive native E₂ detector systems -/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2 EligibleOneIsolation

/-- The E₂ negative public prefactor at a positive carrier scale. -/
noncomputable def eligibleTwoNegative (K : ℝ) (b : ℕ) : ℝ :=
  K * (b : ℝ) ^ (1 / 4 : ℝ) * levelTwoLog b

/-- The E₂ positive public prefactor; the multiplicity saving is separate. -/
noncomputable def eligibleTwoPositive (K : ℝ) (b : ℕ) : ℝ := K * levelTwoLog b

/-- Squared logarithmic amplification has a uniform unit lower bound. -/
theorem levelTwoLog_one_le (b : ℕ) : 1 ≤ levelTwoLog b := by
  unfold levelTwoLog
  have := Nat.cast_nonneg (α := ℝ) (Nat.log 2 b)
  nlinarith

/-- Both prefactors are at least one on all used carrier scales. -/
theorem eligibleTwo_prefactors_one_le {K : ℝ} (hK : 1 ≤ K) {b : ℕ} (hb : 1 ≤ b) :
    1 ≤ eligibleTwoNegative K b ∧ 1 ≤ eligibleTwoPositive K b := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hr := Real.one_le_rpow hbR (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hl := levelTwoLog_one_le b
  unfold eligibleTwoNegative eligibleTwoPositive
  have hkr : 1 ≤ K * (b : ℝ) ^ (1 / 4 : ℝ) := by nlinarith
  constructor <;> nlinarith

/-- One uniform coefficient supplies genuine native descending systems for
all public E₂ thresholds and negative volume budgets. No detector, dual,
preparation or query-cost premise remains. -/
theorem exists_concreteEligibleTwoDyadicSystems :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n b : ℕ) (J : Window) (S : PublicMask),
      J.hi ≤ n → CarrierDensity b J S → 0 < carrierSize J S →
      ∀ W e a : ℕ, Nonempty (EligibleLiftDyadicSystem n 2 b J S
        (eligibleTwoNegative K b) (eligibleTwoPositive K b) (1 / 8) W e a) := by
  obtain ⟨K, hK, hfamily⟩ := exists_eligibleTwoFamily
  refine ⟨K, hK, ?_⟩
  intro n b J S hhi hD hk W e a
  obtain ⟨F, hF, hn, hp⟩ := hfamily n b J S hhi hD
  have hpre := eligibleTwo_prefactors_one_le hK hD.lower.1
  exact exists_eligibleLiftDyadicSystem F hF
    (eligibleTwoNegative K b) (eligibleTwoPositive K b) (1 / 8)
    (by linarith [hpre.1]) (by linarith [hpre.2]) (by norm_num) hD.lower.1 hk hn hp W e a

/-- A concrete family of measured schedules, not an assumption of their existence. -/
structure EligibleTwoDetectorFamily where
  coefficient : ℝ
  coefficient_ge_one : 1 ≤ coefficient
  system : ∀ (n b : ℕ) (J : Window) (S : PublicMask),
    J.hi ≤ n → CarrierDensity b J S → 0 < carrierSize J S →
      ∀ W e a : ℕ, EligibleLiftDyadicSystem n 2 b J S
        (eligibleTwoNegative coefficient b) (eligibleTwoPositive coefficient b) (1 / 8) W e a

/-- The completed E₂ construction inhabits the actual detector-family interface. -/
theorem exists_eligibleTwoDetectorFamily : Nonempty EligibleTwoDetectorFamily := by
  classical
  obtain ⟨K, hK, hsys⟩ := exists_concreteEligibleTwoDyadicSystems
  exact ⟨⟨K, hK, fun n b J S hhi hD hk W e a =>
    (hsys n b J S hhi hD hk W e a).some⟩⟩

/-- Fixed actual E₂ detector family for subsequent physical masking and sampling. -/
noncomputable def concreteEligibleTwoDetectorFamily : EligibleTwoDetectorFamily :=
  exists_eligibleTwoDetectorFamily.some

end MonoidProduct.FixedHeight
