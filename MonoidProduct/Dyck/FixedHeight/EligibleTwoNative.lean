import MonoidProduct.Dyck.FixedHeight.EligibleTwoFamily
import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderDetector

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional native physical eligible-level-two promise detectors -/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2 EligibleOneIsolation

/-- The public logarithmic factor is strictly positive at every natural scale. -/
theorem levelTwoLog_pos (b : ℕ) : 0 < levelTwoLog b := by
  unfold levelTwoLog
  have h : (0 : ℝ) < (Nat.log 2 b : ℝ) + 1 := by positivity
  exact sq_pos_of_pos h

/-- Actual native E₂ detectors exist with explicit public prefactors and
all-input query caps. Positive promises impose no volume restriction.
The harmless `b+1` keeps the interface positive even at unused scale zero. -/
theorem exists_eligibleTwoNativeFamily : ∃ K : ℝ, 1 ≤ K ∧
    ∃ D : EligibleTwoFinder.DetectorFamily,
      D.negative = (fun b : ℕ => K * ((b : ℝ) + 1) ^ (1 / 4 : ℝ) * levelTwoLog b) ∧
      D.positive = (fun b : ℕ => K * levelTwoLog b) ∧ D.exponent = 1 / 8 := by
  classical
  obtain ⟨K, hK, hfamily⟩ := exists_eligibleTwoFamily
  choose F hF hn hp using hfamily
  let N := fun b : ℕ => K * (b + 1 : ℝ) ^ (1 / 4 : ℝ) * levelTwoLog b
  let P := fun b : ℕ => K * levelTwoLog b
  have hK0 : 0 < K := by linarith
  have hN (b : ℕ) : 0 < N b :=
    mul_pos (mul_pos hK0 (Real.rpow_pos_of_pos (by positivity) _)) (levelTwoLog_pos b)
  have hP (b : ℕ) : 0 < P b := mul_pos hK0 (levelTwoLog_pos b)
  have hneg (n b : ℕ) (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
      (hD : CarrierDensity b J S) (x : M2Word n) (hx : eventPredicate 2 J S x = false) :
      (F n b J S hhi hD).load x ≤ N b *
        Real.sqrt ((carrierSize J S : ℝ) + liftVolume 2 J S x) := by
    apply (hn n b J S hhi hD x hx).trans
    have hb : (b : ℝ) ^ (1 / 4 : ℝ) ≤ (b + 1 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (by norm_num)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hK0.le)
        (levelTwoLog_pos b).le) (Real.sqrt_nonneg _)
  let D := EligibleTwoFinder.DetectorFamily.ofFamilies N P (1 / 8) hN hP
    (by norm_num) F hF hneg hp
  exact ⟨K, hK, D, rfl, rfl, rfl⟩

/-- A fixed native family obtained from proved E₂ vectors, with no existence
axiom or unresolved sampler contract. -/
noncomputable def eligibleTwoNativeFamily : EligibleTwoFinder.DetectorFamily :=
  exists_eligibleTwoNativeFamily.choose_spec.2.choose

/-- The native family has the fixed positive multiplicity exponent one eighth. -/
theorem eligibleTwoNativeFamily_exponent : eligibleTwoNativeFamily.exponent = 1 / 8 :=
  exists_eligibleTwoNativeFamily.choose_spec.2.choose_spec.2.2

end MonoidProduct.FixedHeight
