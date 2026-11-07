import MonoidProduct.Dyck.FixedHeight.GeneralSamplerAugmentedRawBudget
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerFinishProfile
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerFinishDenseProfile
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerEmptyCharge
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerMixtureProfiles

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Explicit inherited physical data for actual augmented raw construction -/
namespace MonoidProduct.FixedHeight.GeneralAugmented
open MonoidProduct.M2 CarrierBase GeneralSamplerStage
open MonoidProduct.Infix.CappedQueryStopped

/-- Only previously constructed exact duals and physical routines are inputs.
No sampler, raw-cost, success, or next-height dual premise occurs here. -/
structure RawInputs (q G Δ : ℕ) (H : ℝ) where
  height_pos : 1 ≤ q
  coefficient_one : 1 ≤ H
  source : DetectorFamily q (4*G) (Δ+2)
  blocks : ∀ r, r ≤ q → NativeBlockFamily r
  finders : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2)
  product : GeneralTerminal.LowerProductDual q
  source_negative : source.negative = heightNegative H q
  source_positive : source.positive = heightPositive H q
  source_exponent : source.exponent = heightDelta q
  blocks_bound : ∀ r hr, (blocks r hr).coefficient ≤ H
  finders_negative : ∀ b, 0 < b → ∀ r hr, (finders r hr).negative b ≤ heightNegative H q b
  finders_positive : ∀ b, 0 < b → ∀ r hr, (finders r hr).positive b ≤ heightPositive H q b
  product_bound : product.coefficient ≤ H

/-- The original witness belongs to the inherited larger public class. -/
def sourceCarrier {G Δ b : ℕ} {J : Window} {S : PublicMask}
    (hD : GeneralCarrier G Δ b J S) : GeneralCarrier (4*G) (Δ+2) b J S :=
  hD.mono (by omega) (by omega)

/-- The actual original family is used unchanged for every branch's EMPTY label. -/
noncomputable def RawInputs.original {q G Δ n b : ℕ} {H : ℝ} (R : RawInputs q G Δ H)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (hD : GeneralCarrier G Δ b J S) :
    EligibleLiftFamily n q J S :=
  R.source.witness n b J S hhi (sourceCarrier hD)

/-- The current exponent's surviving half-margin is exactly the next schedule. -/
theorem residual_eq (q : ℕ) : samplerNu q/2 = heightDelta (q+1) := by
  unfold samplerNu heightDelta
  rw [pow_succ]
  ring

/-- Full raw charge splits off the exact same original EMPTY mass. -/
theorem nonempty_charge_of_profile {n q : ℕ} {J : Window} {S : PublicMask}
    (E : EligibleLiftFamily n q J S) (T : GeneralTerminal.LowerProductDual q)
    (P : Preparation (Fin n) LazyLetter (EligibleLiftOutput n)) (x : M2Word n)
    {K : ℝ} (hc : preparationCharge P x (generalSamplerValidityCost E T x) ≤ K+P.prob x .empty*(2*E.load x)) :
    preparationCharge P x (nonemptyValidity J T) ≤ K := by
  rw [show generalSamplerValidityCost E T x = validity E T x from rfl,
    validity_charge_split] at hc
  linarith

/-- The exact original EMPTY term cancels from the inherited per-volume theorem.
This bound covers all measured histories and all source counts. -/
theorem RawInputs.branch_nonempty {q G Δ n b : ℕ} {H : ℝ} (R : RawInputs q G Δ H)
    (J : Window) (S : PublicMask) (W : ℕ) (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n)
    (hD : GeneralCarrier G Δ b J S) (hk : 0 < carrierSize J S) (x : M2Word n) :
    preparationCharge (branch R.source R.blocks R.finders J S b b W hJ hhi hD) x
      (nonemptyValidity J R.product) ≤
      GeneralFinish.samplerChargeCoefficient q G Δ q (heightLogDegree q)*H*
        GeneralFinish.perVolumeScale (parameters J S b b W hhi hD) q (heightLogDegree q)*
        countEnvelope (heightDelta (q+1)) (liftCount q J S x) := by
  have hn z hz := (congrFun R.source_negative z).trans (heightProfiles_eq hz H q).1
  have hp z hz := (congrFun R.source_positive z).trans (heightProfiles_eq hz H q).2
  have hfn z hz r hr := (R.finders_negative z hz r hr).trans_eq (heightProfiles_eq hz H q).1
  have hfp z hz r hr := (R.finders_positive z hz r hr).trans_eq (heightProfiles_eq hz H q).2
  have hh := GeneralFinish.sampler_charge_profile R.source R.blocks R.finders
    (parameters J S b b W hhi hD) hJ q (heightLogDegree q) R.height_pos
    (by unfold heightLogDegree; omega) hk H R.coefficient_one rfl rfl rfl
    R.source_exponent hn hp R.blocks_bound hfn hfp R.product R.product_bound
    (R.original J S hhi hD) x
  rw [← GeneralFinish.sampler_empty_probability R.source R.blocks R.finders _ hJ 1024 x] at hh
  have hc := nonempty_charge_of_profile (R.original J S hhi hD) R.product _ x hh
  simpa only [branch, parameters, Parameters.k, residual_eq, countEnvelope] using hc

/-- Dense physical work retains original-scale precision and unchanged eligibility.
The temporary inherited witness cancels completely from the nonempty bound. -/
theorem RawInputs.dense_nonempty {q G Δ n b : ℕ} {H : ℝ} (R : RawInputs q G Δ H)
    (J : Window) (S : PublicMask) (hb : 0 < b) (hG : 1 ≤ G) (hΔ : 1 ≤ Δ)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hL : 0 < J.length) (x : M2Word n) :
    preparationCharge (dense R.source R.blocks R.finders J S b hG hΔ hJ hhi) x
      (nonemptyValidity J R.product) ≤
      GeneralFinish.samplerChargeCoefficient q G Δ q (heightLogDegree q)*H*
        ((J.length:ℝ)*(J.length+GeneralMixture.volumeFactor q*J.length))^(1/4:ℝ)*
        heightLog b*countEnvelope (heightDelta (q+1)) (liftCount q J S x) := by
  let hd := (GeneralDense.density J S).mono hG hΔ
  let p := parameters J (GeneralDense.mask J S) 1 b (GeneralMixture.volumeFactor q*J.length) hhi hd
  have hn z hz := (congrFun R.source_negative z).trans (heightProfiles_eq hz H q).1
  have hp z hz := (congrFun R.source_positive z).trans (heightProfiles_eq hz H q).2
  have hfn z hz r hr := (R.finders_negative z hz r hr).trans_eq (heightProfiles_eq hz H q).1
  have hfp z hz r hr := (R.finders_positive z hz r hr).trans_eq (heightProfiles_eq hz H q).2
  have hk : 0 < p.k := by
    dsimp [p, Parameters.k, parameters]
    rwa [GeneralDense.carrierSize_mask S ⟨le_rfl,le_rfl⟩]
  have hh := GeneralFinish.sampler_charge_dense_profile R.source R.blocks R.finders p hJ
    b q (heightLogDegree q) hb rfl R.height_pos (by unfold heightLogDegree; omega) hk H
    R.coefficient_one rfl rfl rfl R.source_exponent hn hp R.blocks_bound hfn hfp
    R.product R.product_bound (R.original J (GeneralDense.mask J S) hhi hd) x
  rw [← GeneralFinish.sampler_empty_probability R.source R.blocks R.finders _ hJ 1024 x] at hh
  have hc := nonempty_charge_of_profile (R.original J (GeneralDense.mask J S) hhi hd) R.product _ x hh
  have hevent : liftCount q J (GeneralDense.mask J S) x = liftCount q J S x := rfl
  simpa only [dense, branch, GeneralFinish.perVolumeScale, p, parameters, Parameters.k,
    GeneralDense.carrierSize_mask S ⟨le_rfl,le_rfl⟩, Nat.cast_one, Real.one_rpow,
    one_mul, Real.log_one, add_zero, one_pow, mul_one, residual_eq, countEnvelope,
    heightLog, heightScale_eq hb, Nat.cast_mul, hevent] using hc

end MonoidProduct.FixedHeight.GeneralAugmented
