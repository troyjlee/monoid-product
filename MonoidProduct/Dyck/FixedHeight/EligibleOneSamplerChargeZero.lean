import MonoidProduct.Dyck.FixedHeight.EligibleOneSamplerChargeTransfer
import MonoidProduct.Dyck.FixedHeight.EligibleLiftRecursionProfiles

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact zero-source useful mass and original EMPTY normalization -/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open MonoidProduct.M2 CarrierBase CarrierThinning MonoidProduct.ColoredInversion
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped CarrierDetectorStage
attribute [local instance] Classical.propDecidable

/-- On a zero-source input, every true final label is EMPTY and every true label
has terminal progress, for any public cutoff and any preparation whatsoever. -/
theorem prepEventMass_good_source_zero {n q M : ℕ} (J : Window) (S : PublicMask)
    (P : Preparation (Fin n) LazyLetter (EligibleLiftOutput n)) (x : M2Word n)
    (hs : liftCount q J S x = 0) :
    prepEventMass P x (fun o => o.Valid q J S x ∧ EligibleLiftProgress q M J S x o) =
      P.prob x .empty := by
  have he (o : EligibleLiftOutput n) :
      o.Valid q J S x ∧ EligibleLiftProgress q M J S x o ↔ o = .empty := by
    constructor
    · exact fun h => lift_valid_of_source_zero h.1 hs
    · intro ho
      subst o
      exact ⟨hs,fun a => Fin.elim0 a⟩
  simp only [prepEventMass,he,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- The full actual sampler's zero-source useful mass is exactly its original
first-NO mass, so purification uses this same mass for the EMPTY verification load. -/
theorem sampler_good_mass_zero {n M : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (D : ℕ) (x : M2Word n) (hs : CarrierBase.localResetCount x p.J p.S = 0) :
    prepEventMass (sampler p hJ D) x
      (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) =
      (boundedScalePreparation concreteFamily p D).prob x 0 := by
  rw [prepEventMass_good_source_zero p.J p.S _ x
    (by simpa only [liftCount,eventCount_one] using hs),sampler_empty_probability]

/-- An adequate actual U₂ allowance guarantees at least one-half true terminal
mass when there is no source event. No independent validity lower bound is multiplied in. -/
theorem sampler_progress_probability_zero {n M : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (ha : 0 < p.a) (hC : 64 ≤ p.C) (he : 8 ≤ p.e)
    (hk : 0 < p.k) (x : M2Word n) (hs : CarrierBase.localResetCount x p.J p.S = 0)
    (hV : lowerEventVolume (extendWord x) p.J p.S.starts 2 ≤ p.W) :
    (1/2 : ℝ) ≤ prepEventMass (sampler p hJ D) x
      (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) := by
  rw [sampler_good_mass_zero p hJ D x hs]
  have hbase : localClosedVolume x p.J p.S ≤ lowerEventVolume (extendWord x) p.J p.S.starts 2 := by
    rw [show localClosedVolume x p.J p.S = eventVolume (extendWord x) p.J p.S.starts 0 from
      (eventVolume_zero _ _ _).symm]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by decide : 0 ∈ Finset.range 2)
  have h := boundedScalePreparation_empty concreteFamily p D ha (by omega)
    (by omega) x hs (hbase.trans hV)
  have hC' : (64 : ℝ) ≤ p.C := by exact_mod_cast hC
  have hc := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 64) hC'
  have herr : (1/2 : ℝ)^p.e ≤ (1/2 : ℝ)^8 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) he
  norm_num at hc herr
  have hc' : (1 : ℝ) / p.C ≤ 1/64 := by simpa only [one_div] using hc
  linarith only [h,hc',herr]

/-- Publicly empty carriers produce true EMPTY with probability one, and the
same exact terminal progress law holds without a volume or accuracy assumption. -/
theorem sampler_progress_probability_empty_carrier {n M : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (hk : p.k = 0) (x : M2Word n) :
    prepEventMass (sampler p hJ D) x
      (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) = 1 := by
  have hs : CarrierBase.localResetCount x p.J p.S = 0 := by
    have h := CarrierBase.localResetCount_le_carrierSize x p.J p.S
    change CarrierBase.localResetCount x p.J p.S ≤ p.k at h
    omega
  rw [sampler_good_mass_zero p hJ D x hs,firstNo_empty_carrier concreteFamily p D hk]

/-- On zero-source inputs the raw EMPTY charge already carries exactly the useful
mass, so dividing by that mass pays the asymmetric EMPTY verifier only once. -/
theorem sampler_charge_zero_mass {n M : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (hden : CarrierDensity p.b p.J p.S)
    (D : ℕ) (hD : 0 < D) (hk : 0 < p.k) (ha : 0 < p.a)
    (K : ℝ) (x : M2Word n) (hs : CarrierBase.localResetCount x p.J p.S = 0) :
    preparationCharge (sampler p hJ D) x (finalValidityCost K p.b p.J p.S x) ≤
      samplerCoefficient p.C D p.e p.a * volumeScale p.b p.k p.W +
      prepEventMass (sampler p hJ D) x
        (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) *
          emptyOneValidityCost K p.b p.J p.S x := by
  rw [sampler_good_mass_zero p hJ D x hs]
  simpa only [hs,rootEnvelope,Nat.cast_zero,zero_add,Real.one_rpow,mul_one] using
    sampler_charge_separated p hJ hden D hD hk ha K x

end MonoidProduct.FixedHeight.EligibleOneIsolation
