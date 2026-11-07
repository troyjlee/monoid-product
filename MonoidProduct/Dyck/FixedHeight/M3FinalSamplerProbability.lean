import MonoidProduct.Dyck.FixedHeight.M3FinalSamplerProgress
import MonoidProduct.Dyck.FixedHeight.EligibleTwoScaleRoot

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Constant useful mass of the actual final M₃ sampler

Every estimate refers to the same measured scale and fresh physical-hull
preparation. Good scales supply unique central isolation with a fixed volume
budget; the initial NO alone invokes the actual bounded terminal.
-/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase CarrierThinning EligibleTwoPhysicalStage EligibleOneIsolation
open MonoidProduct.Infix.CappedQueryStopped
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The unconditional selected-volume tail is paid by the actual public fresh budget. -/
theorem m3Final_volume_loss_le {n : ℕ} (p : Parameters n) (hC : 0 < p.C)
    (hkW : 0 < p.k+p.W) (x : Word n)
    (hV : liftVolume 2 p.J (denseMask p.J) x ≤ p.W) :
    ((liftVolume 2 p.J (denseMask p.J) x:ℝ)/p.B)/m3FinalHullAllowance p ≤ 1/(p.C:ℝ) := by
  have hB : (0:ℝ) < p.B := by exact_mod_cast p.thinning_pos
  have hA : (0:ℝ) < m3FinalHullAllowance p := by exact_mod_cast m3FinalHullAllowance_pos p
  have hC0 : (0:ℝ) < p.C := by exact_mod_cast hC
  have hv : (liftVolume 2 p.J (denseMask p.J) x:ℝ) ≤ p.k+p.W := by
    exact_mod_cast hV.trans (Nat.le_add_left _ _)
  have hcap : (p.C:ℝ)*(p.k+p.W) ≤ p.B*m3FinalHullAllowance p := by
    have h := p.volumeBudget_mul_ge
    have hn : p.C*(p.k+p.W) ≤ p.B*m3FinalHullAllowance p := by
      unfold m3FinalHullAllowance
      nlinarith
    exact_mod_cast hn
  rw [div_div]
  apply (div_le_div_iff₀ (mul_pos hB hA) hC0).mpr
  nlinarith

/-- A fresh central hull has fixed measured probability once its actual mean
lies in the good-scale interval and its original volume is within the public budget. -/
theorem m3FinalSampledHulls_central_constant {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (hC : p.C = 2^30) (x : Word n)
    (hlo : (1/262144:ℝ) ≤ (m3FinalSources p x).card/(p.B:ℝ))
    (hhi : (m3FinalSources p x).card/(p.B:ℝ) ≤ 1/2)
    (hkW : 0 < p.k+p.W) (hV : liftVolume 2 p.J (denseMask p.J) x ≤ p.W) :
    (1/4000000:ℝ) ≤ prepEventMass (m3FinalSampledHulls p hJ 20) x
      (M3HullIn p.J (centralStarts (m3FinalSources p x)) x) := by
  have hi := m3FinalSampledHulls_isolation_probability p hJ 20 x
    (centralStarts (m3FinalSources p x)) (centralStarts_subset _)
    (by have := centralStarts_half (m3FinalSources p x); omega) (1/262144) hlo hhi
  have hv := m3Final_volume_loss_le p (by omega) hkW x hV
  rw [hC] at hv
  norm_num [EligibleTwoFinder.physicalError] at hi hv
  linarith

/-- The factor-1024 fresh physical mask converts every inherited GoodScale into
mean density between 1/262144 and one half. -/
theorem m3FinalHullParameters_density {n N : ℕ} (p : Parameters n) (x : Word n)
    (i : Fin (N+1)) (hg : GoodScale (liftCount 2 p.J (denseMask p.J) x) i) :
    (1/262144:ℝ) ≤ (m3FinalSources (m3FinalHullParameters p i.val) x).card/
      ((m3FinalHullParameters p i.val).B:ℝ) ∧
      (m3FinalSources (m3FinalHullParameters p i.val) x).card/
        ((m3FinalHullParameters p i.val).B:ℝ) ≤ 1/2 := by
  have hb : (0:ℝ) < ((m3FinalHullParameters p i.val).B:ℝ) := by
    exact_mod_cast (m3FinalHullParameters p i.val).thinning_pos
  have hsource : (m3FinalSources (m3FinalHullParameters p i.val) x).card =
      liftCount 2 p.J (denseMask p.J) x := rfl
  rw [hsource]
  constructor
  · apply (le_div_iff₀ hb).mpr
    have hh : ((2^i.val:ℕ):ℝ) ≤ 256*liftCount 2 p.J (denseMask p.J) x := by exact_mod_cast hg.2.2
    dsimp [m3FinalHullParameters]
    push_cast at hh ⊢
    nlinarith
  · apply (div_le_iff₀ hb).mpr
    have hh := hg.2.1
    dsimp [m3FinalHullParameters]
    push_cast at hh ⊢
    nlinarith

/-- Dense-host source count is exactly the recursive finite physical level-two count. -/
theorem m3Final_host_count {n : ℕ} (p : Parameters n) (hhost : p.J = hostWindow n)
    (x : Word n) : liftCount 2 p.J (denseMask p.J) x = finiteEventCount 2 x := by
  change (m3FinalSources p x).card = _
  rw [m3FinalSources_eq_eventStarts,hhost]
  rfl

/-- Every actual good nonzero measured stop has fixed conditional valid-and-progress mass. -/
theorem m3FinalFinish_good_scale {n : ℕ} (M : ℕ) (p : Parameters n) (D : ℕ)
    (hJ : p.J.lo ≤ p.J.hi) (hhost : p.J = hostWindow n) (x : Word n)
    (hkW : 0 < p.k+p.W) (hV : liftVolume 2 p.J (denseMask p.J) x ≤ p.W)
    (i : Fin (p.scaleDepth D+1))
    (hg : GoodScale (liftCount 2 p.J (denseMask p.J) x) i ∧ 0 < i.val) :
    (1/4000000:ℝ) ≤ prepEventMass
      (m3FinalFinish M (fun j : Fin (p.scaleDepth D) =>
        m3FinalSampledHulls (m3FinalHullParameters p j.val) hJ 20) i) x (m3FinalGood M x) := by
  rw [m3FinalFinish,if_neg (by omega : i.val≠0),dif_pos hg.1.1]
  have hd := m3FinalHullParameters_density p x i hg.1
  have hc := m3FinalSampledHulls_central_constant (m3FinalHullParameters p i.val) hJ rfl x
    hd.1 hd.2 hkW hV
  exact hc.trans (m3FinalSampledHulls_good_mass M (m3FinalHullParameters p i.val) hJ hhost 20 x)

/-- Positive source count gives a genuine constant useful mass in the fully
instantiated final sampler, independent of the physical word length. -/
theorem m3FinalConcreteSampler_good_positive {n : ℕ} (M : ℕ) (p : Parameters n)
    {D : ℕ} (hD : 1024 ≤ D) (hJ : p.J.lo ≤ p.J.hi) (hhost : p.J = hostWindow n)
    (ha : 0 < p.a) (hC : 64 ≤ p.C) (he : 8 ≤ p.e)
    (x : Word n) (hm : 0 < finiteEventCount 2 x)
    (hV : liftVolume 2 p.J (denseMask p.J) x ≤ p.W) :
    (1/5000000:ℝ) ≤ prepEventMass (m3FinalConcreteSampler M p D hJ 20) x (m3FinalGood M x) := by
  have hcount := m3Final_host_count p hhost x
  have hm' : 0 < liftCount 2 p.J (denseMask p.J) x := by omega
  have hk := liftCount_le_carrierSize (q:=2) p.J (denseMask p.J) x
  rw [carrierSize_denseMask ⟨le_rfl,le_rfl⟩] at hk
  have hkW : 0 < p.k+p.W := by dsimp [Parameters.k]; omega
  have hs := boundedScalePreparation_good_nonzero concreteEligibleTwoDetectorFamily p hD
    ha hC he x hm' hV
  let P := boundedScalePreparation concreteEligibleTwoDetectorFamily p D
  let G : Fin (p.scaleDepth D+1) → Prop := fun i =>
    GoodScale (liftCount 2 p.J (denseMask p.J) x) i ∧ 0 < i.val
  have hsum : (1/4000000:ℝ)*prepEventMass P x G ≤
      prepEventMass (m3FinalConcreteSampler M p D hJ 20) x (m3FinalGood M x) := by
    rw [m3FinalConcreteSampler,m3FinalSampler_good_mass]
    unfold prepEventMass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hg : G i
    · rw [if_pos hg]
      have h := mul_le_mul_of_nonneg_left (m3FinalFinish_good_scale M p D hJ hhost x hkW hV i hg)
        (P.prob_nonneg x i)
      simpa only [mul_comm, P, prepEventMass] using h
    · rw [if_neg hg,mul_zero]
      exact mul_nonneg (P.prob_nonneg x i) (prepEventMass_bounds _ _ _).1
  change (4/5:ℝ) ≤ prepEventMass P x G at hs
  linarith

/-- A genuinely zero-event input reaches its correct terminal with high actual
mass. The same first-NO probability funds both terminal validity and progress. -/
theorem m3FinalConcreteSampler_good_zero {n : ℕ} (M : ℕ) (hM : 0 < M)
    (p : Parameters n) (D : ℕ) (hJ : p.J.lo ≤ p.J.hi)
    (hhost : p.J = hostWindow n) (ha : 0 < p.a) (hC : 64 ≤ p.C) (he : 8 ≤ p.e)
    (hkW : 0 < p.k+p.W) (x : Word n) (hm : finiteEventCount 2 x = 0)
    (hV : liftVolume 2 p.J (denseMask p.J) x ≤ p.W) :
    (9/10:ℝ) ≤ prepEventMass (m3FinalConcreteSampler M p D hJ 20) x (m3FinalGood M x) := by
  have hm' : liftCount 2 p.J (denseMask p.J) x = 0 :=
    (m3Final_host_count p hhost x).trans hm
  have hs := boundedScalePreparation_empty concreteEligibleTwoDetectorFamily p D ha
    (by omega) hkW x hm' hV
  have hCr : (64:ℝ) ≤ p.C := by exact_mod_cast hC
  have hCinv : 1/(p.C:ℝ) ≤ 1/64 := by
    exact one_div_le_one_div_of_le (by norm_num) hCr
  have hee : (1/2:ℝ)^p.e ≤ (1/2:ℝ)^8 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) he
  have ht := m3FinalSampler_good_mass_terminal M concreteEligibleTwoDetectorFamily p D
    (fun i => m3FinalSampledHulls (m3FinalHullParameters p i.val) hJ 20) x (by omega)
  change _ ≤ prepEventMass (m3FinalConcreteSampler M p D hJ 20) x (m3FinalGood M x) at ht
  norm_num at hee
  linarith

/-- The fully instantiated physical final sampler has constant exact validity
and recursive-progress mass on every nonempty host, with no event oracle premise. -/
theorem m3FinalConcreteSampler_good {n : ℕ} (hn : 0 < n) (M : ℕ) (hM : 0 < M)
    (p : Parameters n) {D : ℕ} (hD : 1024 ≤ D)
    (hJ : p.J.lo ≤ p.J.hi) (hhost : p.J = hostWindow n)
    (ha : 0 < p.a) (hC : 64 ≤ p.C) (he : 8 ≤ p.e)
    (x : Word n) (hV : liftVolume 2 p.J (denseMask p.J) x ≤ p.W) :
    (1/5000000:ℝ) ≤ prepEventMass (m3FinalConcreteSampler M p D hJ 20) x (m3FinalGood M x) := by
  by_cases hm : finiteEventCount 2 x = 0
  · have hkW : 0 < p.k+p.W := by
      dsimp [Parameters.k]
      rw [hhost]
      simp only [hostWindow,Window.length,Nat.sub_zero]
      omega
    exact (by norm_num : (1/5000000:ℝ) ≤ 9/10).trans
      (m3FinalConcreteSampler_good_zero M hM p D hJ hhost ha hC he hkW x hm hV)
  · exact m3FinalConcreteSampler_good_positive M p hD hJ hhost ha hC he x
      (Nat.pos_of_ne_zero hm) hV

end MonoidProduct.FixedHeight
