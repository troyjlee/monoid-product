import MonoidProduct.Dyck.FixedHeight.GeneralHeightInductionResources

set_option linter.style.header false
namespace MonoidProduct.FixedHeight
open GeneralSamplerStage

/-- Explicit common multiplier for retained products, physical native blocks,
and the next same-dual eligible witness. -/
noncomputable def heightStepCoefficient (h t : ℕ) (C : ℝ) : ℝ :=
  1+heightProductResourceCoefficient h t+6*(5*C/heightDelta (t+1)+1)

theorem heightStepCoefficient_one_le (h t : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    1 ≤ heightStepCoefficient h t C := by
  unfold heightStepCoefficient
  have hp := heightProductResourceCoefficient_nonneg h t
  have hh : 0 ≤ 5*C/heightDelta (t+1) := by positivity [heightDelta_pos (t+1)]
  linarith

/-- A proved next eligible witness joins the independently constructed next
product. This glue has no success, cost, or query-oracle premise. -/
noncomputable def HeightData.extend_constructed {h t : ℕ} {H C : ℝ}
    (P : HeightData h t H) (ht : 1 ≤ t) (hh : t+1 ≤ h) (hC : 0 ≤ C)
    (E : DetectorFamily (t+1) (carrierTierLower h (t+1)) (carrierTierUpper h (t+1)))
    (hN : E.negative=heightNegative (generalLiftCoefficient t (C*H)
      (mul_nonneg hC (by linarith [P.coefficient_one]))) (t+1))
    (hP : E.positive=heightPositive (generalLiftCoefficient t (C*H)
      (mul_nonneg hC (by linarith [P.coefficient_one]))) (t+1))
    (hε : E.exponent=heightDelta (t+1)) :
    HeightData h (t+1) (heightStepCoefficient h t C*H) := by
  let K := heightStepCoefficient h t C*H
  have hH := P.coefficient_one
  have hH0 : 0 ≤ H := by linarith
  have hHK : H ≤ K := le_mul_of_one_le_left hH0 (heightStepCoefficient_one_le h t hC)
  have hprod : heightProductResourceCoefficient h t*H ≤ K := by
    have hp := heightProductResourceCoefficient_nonneg h t
    have hh : 0 ≤ 5*C/heightDelta (t+1) := by positivity [heightDelta_pos (t+1)]
    dsimp [K,heightStepCoefficient]
    nlinarith
  have hE : generalLiftCoefficient t (C*H) (mul_nonneg hC hH0) ≤ K := by
    have hbound := generalLiftCoefficient_le t (C*H) (mul_nonneg hC hH0)
    have hdelta : 0 < heightDelta (t+1) := heightDelta_pos _
    have hcp : 0 ≤ 5*C/heightDelta (t+1) := by positivity
    have hp := heightProductResourceCoefficient_nonneg h t
    apply hbound.trans
    dsimp [K,heightStepCoefficient]
    have he : 5*(C*H)/heightDelta (t+1)=(5*C/heightDelta (t+1))*H := by ring
    rw [he]
    nlinarith
  let E' := E.enlarge (heightNegative K (t+1)) (heightPositive K (t+1))
    (fun b => by rw [hN]; exact (heightProfiles_coefficient_mono hE (t+1) b).1)
    (fun b => by rw [hP]; exact (heightProfiles_coefficient_mono hE (t+1) b).2)
  exact P.extend hHK (P.nextProduct ht hh)
    ((P.nextProduct_resources ht hh).1.trans hprod)
    ((P.nextProduct_resources ht hh).2.trans hprod) E' rfl rfl hε
end MonoidProduct.FixedHeight
