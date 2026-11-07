import MonoidProduct.Dyck.FixedHeight.GeneralHeightInductionInputs
import MonoidProduct.Dyck.FixedHeight.GeneralHeightInductionSchedule
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerAugmentedRaw

set_option linter.style.header false
namespace MonoidProduct.FixedHeight
open GeneralSamplerStage

/-- The actual augmented raw sampler coefficient on the next host's horizon tier. -/
noncomputable def heightRawCoefficient (h t : ℕ) : ℝ :=
  GeneralAugmented.rawCoefficient t (carrierTierLower h (t+1)) (carrierTierUpper h (t+1))

theorem heightRawCoefficient_nonneg (h t : ℕ) : 0 ≤ heightRawCoefficient h t :=
  GeneralAugmented.rawCoefficient_nonneg _ _ _

/-- The concrete augmented sampler constructs the next same-dual eligible family
using only retained lower physical objects. Every raw premise is discharged. -/
theorem HeightData.nextEligible {h t : ℕ} {H : ℝ} (P : HeightData h t H)
    (ht : 1 ≤ t) (hh : t+1 ≤ h) :
    ∃ E : DetectorFamily (t+1) (carrierTierLower h (t+1)) (carrierTierUpper h (t+1)),
      E.negative=heightNegative (generalLiftCoefficient t (heightRawCoefficient h t*H)
        (mul_nonneg (heightRawCoefficient_nonneg h t) (by linarith [P.coefficient_one]))) (t+1) ∧
      E.positive=heightPositive (generalLiftCoefficient t (heightRawCoefficient h t*H)
        (mul_nonneg (heightRawCoefficient_nonneg h t) (by linarith [P.coefficient_one]))) (t+1) ∧
      E.exponent=heightDelta (t+1) := by
  apply exists_generalEligibleLift_of_rawData t (carrierTierLower h (t+1))
    (carrierTierUpper h (t+1)) (heightRawCoefficient h t*H)
    (mul_nonneg (heightRawCoefficient_nonneg h t) (by linarith [P.coefficient_one]))
  intro n b J S hhi hD
  exact (P.rawInputs ht hh).exists_rawData
    (by have := carrierTierLower_ge h (t+1); omega)
    (by have := carrierTierUpper_ge h (t+1); omega) n b J S hhi hD

/-- One unconditional simultaneous step retains actual products, native blocks,
and same-family eligible exact duals at the explicit linear common coefficient. -/
theorem HeightData.step {h t : ℕ} {H : ℝ} (P : HeightData h t H)
    (ht : 1 ≤ t) (hh : t+1 ≤ h) :
    Nonempty (HeightData h (t+1) (heightStepCoefficient h t (heightRawCoefficient h t)*H)) := by
  obtain ⟨E,hN,hP,hε⟩ := P.nextEligible ht hh
  exact ⟨P.extend_constructed ht hh (heightRawCoefficient_nonneg h t) E hN hP hε⟩

/-- Iterating the actual step gives the explicit finite coefficient schedule. -/
theorem heightData_iterate (A : ℝ)
    (hbase : ∀ h, Nonempty (HeightData h 1 (A*(carrierTierLower h 1:ℝ))))
    (h j : ℕ) (hj : j+1 ≤ h) :
    Nonempty (HeightData h (j+1) (heightIterateCoefficient A heightRawCoefficient h j)) := by
  induction j with
  | zero => exact hbase h
  | succ j ih =>
    obtain ⟨P⟩ := ih (by omega)
    exact P.step (by omega) hj

/-- Unconditional finite-height closure with an explicit coefficient recurrence.
This statement has no hypothetical sampler, event oracle, or query-cost input. -/
theorem exists_heightData_all : ∃ A : ℝ, 1 ≤ A ∧ ∀ h : ℕ,
    Nonempty (HeightData h h (heightIterateCoefficient A heightRawCoefficient h (h-1))) := by
  obtain ⟨A,hA,hbase⟩ := exists_heightData_base
  refine ⟨A,hA,?_⟩
  intro h
  by_cases hz : h=0
  · subst h
    obtain ⟨P⟩ := hbase 0
    exact ⟨P.truncate (by decide)⟩
  · have hh : h-1+1=h := by omega
    simpa only [hh] using heightData_iterate A hbase h (h-1) (by omega)

/-- Every monoid height has actual simultaneous data without external premises. -/
theorem exists_heightData (h : ℕ) : ∃ H : ℝ, Nonempty (HeightData h h H) := by
  obtain ⟨A,_,hA⟩ := exists_heightData_all
  exact ⟨heightIterateCoefficient A heightRawCoefficient h (h-1),hA h⟩
end MonoidProduct.FixedHeight
