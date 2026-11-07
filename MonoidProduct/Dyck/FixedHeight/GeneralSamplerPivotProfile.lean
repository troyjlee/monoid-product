import MonoidProduct.Dyck.FixedHeight.GeneralSamplerPivotWeights
import MonoidProduct.Dyck.FixedHeight.GeneralFinderHeightProfile

set_option linter.style.header false
namespace MonoidProduct.FixedHeight.GeneralIsolation
open MonoidProduct.M2 CarrierBase GeneralSamplerStage
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
attribute [local instance] Classical.propDecidable Classical.decEq
variable {q G Δ n : ℕ}

/-- Coefficient for the fresh physical finder, still linear in its inherited
profile coefficient and retaining the original physical scale power. -/
noncomputable def freshProfileCoefficient (p : Parameters G Δ n) (D t : ℕ) (K : ℝ) : ℝ :=
  K*((GeneralFinder.finderRounds (Δ+2) q:ℝ)+64)*
    (((G:ℝ)+1)*(1+(1073741824:ℝ)+3*(2048*D)))*
    ((1024:ℝ)*p.b)^(heightTheta t/2)*CarrierDetectorStage.volumeScale p.b p.k p.W

/-- The literal all-height finder profile is paid at the true scale `bB`.
Only the harmless constant factor from stronger thinning is discarded. -/
theorem freshCost_profile (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (D t d : ℕ) (hD : 0 < D) (hk : 0 < p.k)
    (K : ℝ) (hK : 0 ≤ K) (i : Fin (p.scaleDepth D))
    (hw : GeneralFinder.workCoefficient B F (stronger p i.val).scale q le_rfl ≤
      K*((stronger p i.val).scale:ℝ)^(heightTheta t/2)*
        (1+Real.log ((stronger p i.val).scale:ℝ))^d) :
    freshCost B F p i.val ≤ freshProfileCoefficient (q:=q) p D t K *
      (1+Real.log (((1024:ℝ)*p.b)*(2:ℝ)^i.val))^d *
      ((2:ℝ)^(-samplerAlpha t))^i.val := by
  have hb : (0:ℝ) < p.b := by exact_mod_cast p.density.scale_pos
  have hi : (0:ℝ) < (2:ℝ)^i.val := by positivity
  have hs : ((stronger p i.val).scale:ℝ) = ((1024:ℝ)*p.b)*(2:ℝ)^i.val := by
    simp only [GeneralSamplerStage.Parameters.scale,stronger,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  have hpow : ((2:ℝ)^i.val)^(heightTheta t/2)*((2:ℝ)^i.val)^(-1/4:ℝ) =
      ((2:ℝ)^(-samplerAlpha t))^i.val := by
    rw [← Real.rpow_add hi]
    have he : heightTheta t/2+(-1/4:ℝ) = -samplerAlpha t := by
      rw [samplerAlpha_eq_theta_margin]; ring
    rw [he,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_comm (i.val:ℝ),Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
  have hr := freshCost_normalized B F p D hD hk i
  have hquarter := GeneralFinish.stronger_power_le p i.val
  have hw0 := GeneralFinder.workCoefficient_nonneg B F (stronger p i.val).scale q le_rfl
  have hm := mul_le_mul hw hquarter (by positivity) (by
    have := Real.log_nonneg (show (1:ℝ) ≤ (stronger p i.val).scale by
      exact_mod_cast (stronger p i.val).scale_pos)
    positivity)
  have hfac : 0 ≤ ((GeneralFinder.finderRounds (Δ+2) q:ℝ)+64)*
      (((G:ℝ)+1)*(1+(1073741824:ℝ)+3*(2048*D)))*
      CarrierDetectorStage.volumeScale p.b p.k p.W := by
    positivity [CarrierDetectorStage.volumeScale_nonneg p.b p.k p.W]
  have hh := mul_le_mul_of_nonneg_right hm hfac
  apply hr.trans
  rw [hs,Real.mul_rpow (by positivity) hi.le] at hh
  push_cast at hh
  unfold freshProfileCoefficient
  convert hh using 1 <;> try rw [← hpow]
  all_goals ring
/-- All fresh-finder queries in the actual pivot sampler have the retained
physical-scale profile and shifted residual count decay. -/
theorem pivotSampler_cost_profile (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi)
    (D t d : ℕ) (hD : 0 < D) (hk : 0 < p.k) (ha : 0 < p.a)
    (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hgap : ε ≤ samplerAlpha t / 2)
    (hw : ∀ i : Fin (p.scaleDepth D),
      GeneralFinder.workCoefficient B F (stronger p i.val).scale q le_rfl ≤
      K*((stronger p i.val).scale:ℝ)^(heightTheta t/2)*
        (1+Real.log ((stronger p i.val).scale:ℝ))^d) (x : Word n) :
    (pivotSampler A B F p hJ D).cost x ≤ (boundedScalePreparation A p D).cost x +
      16*freshProfileCoefficient (q:=q) p D t K *
      ((liftCount q p.J p.S x:ℝ)+1)^(-ε) * (1+Real.log ((1024:ℝ)*p.b))^d *
      ((d.factorial:ℝ)*(4/samplerAlpha (t+1))^(d+1)) := by
  have hC : 0 ≤ freshProfileCoefficient (q:=q) p D t K := by
    unfold freshProfileCoefficient
    positivity [CarrierDetectorStage.volumeScale_nonneg p.b p.k p.W]
  have hz : (1:ℝ) ≤ 1024*p.b := by
    have hb : (1:ℝ) ≤ p.b := by exact_mod_cast p.density.scale_pos
    linarith
  have hh := scale_weighted_profile_sum A p ha (p.scaleDepth D) t d x
    (freshProfileCoefficient (q:=q) p D t K) (1024*p.b) ε hC hz hε hε1 hgap
    (fun i => freshCost B F p i.val) (fun i => freshCost_nonneg B F p i.val)
    (fun i => freshCost_profile B F p D t d hD hk K hK i (hw i))
  apply (pivotSampler_cost_weighted A B F p hJ D x).trans
  exact add_le_add_right hh _

/-- Explicit inherited-work coefficient, linear in the old dual constant. -/
noncomputable def inheritedFinderCoefficient (q Δ : ℕ) (H : ℝ) : ℝ :=
  (32*((2*(Δ+2)+q+1:ℕ):ℝ)*(80+16384*(1+finderRoot (2*(Δ+2)) 2))*(33:ℝ)^q)*H

/-- A bound for the actual pivot sampler derived from the lower exact-dual
profiles and native block coefficients, not a sampler or finder-cost premise. -/
theorem pivotSampler_cost_from_duals (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi)
    (D t d : ℕ) (hD : 0 < D) (hk : 0 < p.k) (ha : 0 < p.a)
    (H ε : ℝ) (hH : 1 ≤ H) (hθ : 0 ≤ heightTheta t)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hgap : ε ≤ samplerAlpha t / 2)
    (hB : ∀ r hr, (B r hr).coefficient ≤ H)
    (hn : ∀ b, 0 < b → ∀ r hr, (F r hr).negative b ≤
      H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hp : ∀ b, 0 < b → ∀ r hr, (F r hr).positive b ≤ H*(1+Real.log (b:ℝ))^d)
    (x : Word n) :
    (pivotSampler A B F p hJ D).cost x ≤ (boundedScalePreparation A p D).cost x +
      16*freshProfileCoefficient (q:=q) p D t (inheritedFinderCoefficient q Δ H) *
      ((liftCount q p.J p.S x:ℝ)+1)^(-ε) * (1+Real.log ((1024:ℝ)*p.b))^d *
      ((d.factorial:ℝ)*(4/samplerAlpha (t+1))^(d+1)) := by
  apply pivotSampler_cost_profile A B F p hJ D t d hD hk ha
    (inheritedFinderCoefficient q Δ H) ε
    (by unfold inheritedFinderCoefficient; positivity [finderRoot_nonneg (2*(Δ+2)) 2])
    hε hε1 hgap
  intro i
  simpa only [inheritedFinderCoefficient,Nat.cast_add,Nat.cast_ofNat] using
    GeneralFinder.workCoefficient_profile B F (stronger p i.val).scale d
    (stronger p i.val).scale_pos H (heightTheta t) hH hθ hB
    (hn _ (stronger p i.val).scale_pos) (hp _ (stronger p i.val).scale_pos)

end MonoidProduct.FixedHeight.GeneralIsolation
