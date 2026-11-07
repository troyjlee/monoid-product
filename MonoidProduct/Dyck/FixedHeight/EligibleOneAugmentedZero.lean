import MonoidProduct.Dyck.FixedHeight.EligibleOneAugmentedCharge
import MonoidProduct.Dyck.FixedHeight.EligibleOneVolumeMixtureZeroCharge

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Zero-source work and same-mass terminal charge of the actual sparse-dense sampler -/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open CarrierBase MonoidProduct.M2 CarrierDetectorStage
open MonoidProduct.Infix.CappedQueryStopped

/-- Dense nonempty work, weighted by the actual public dense probability, keeps
exactly the original quarter-power carrier scale even when no source exists. -/
theorem denseSampler_weighted_zero_work {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (z : ℕ) (ha : 0 < p.a)
    (he : p.e = Nat.log 2 p.b + z) (hk : 0 < p.k) (x : M2Word n)
    (hs : CarrierBase.localResetCount x p.J p.S = 0) :
    denseProbability (1/4) p.b *
      preparationCharge (EligibleOneDenseFallback.sampler p.J p.S p.hi_le hJ p.e p.a) x
        (finalValidityCost 0 p.b p.J p.S x) ≤
      12 * samplerLogCoefficient 64 1024 z p.a 0 * ((Nat.log 2 p.b : ℝ)+1) *
        (p.b : ℝ)^(1/4 : ℝ) * Real.sqrt p.k := by
  let C := samplerCoefficient 64 1024 p.e p.a
  have hC : 0 ≤ C := samplerCoefficient_nonneg _ _ _ _
  have hp := denseProbability_bounds (by norm_num : (0 : ℝ) ≤ 1/4)
    (show (1 : ℝ) ≤ p.b by exact_mod_cast p.density.1)
  have hL := hk.trans_le (carrierSize_le_length p.J p.S)
  have hlen := p.density.2 p.J ⟨le_rfl,le_rfl⟩ hk
  have hscale := EligibleOneDenseFallback.weighted_sqrt_length p.density.1 hlen
  change denseProbability (1/4) p.b * Real.sqrt p.J.length ≤
    2 * (p.b : ℝ)^(1/4 : ℝ) * Real.sqrt p.k at hscale
  have hc := EligibleOneDenseFallback.sampler_charge_separated p.J p.S p.hi_le hJ
    p.e p.a p.b ha hL 0 x
  simp only [hs,rootEnvelope,Nat.cast_zero,zero_add,Real.one_rpow,mul_one,
    emptyOneValidityCost_zero,mul_zero,add_zero] at hc
  have hlog := samplerCoefficient_log 64 1024 p.b z p.a (K := 0) (by norm_num)
  simp only [emptyErrorCoefficient,mul_zero,add_zero] at hlog
  rw [← he] at hlog
  calc
    _ ≤ denseProbability (1/4) p.b * (6 * C * Real.sqrt p.J.length) :=
      mul_le_mul_of_nonneg_left hc hp.1.le
    _ ≤ 12 * C * ((p.b : ℝ)^(1/4 : ℝ) * Real.sqrt p.k) := by
      have hh := mul_le_mul_of_nonneg_left hscale (show 0 ≤ 6*C by positivity)
      convert hh using 1 <;> ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 12))
        (show 0 ≤ (p.b : ℝ)^(1/4 : ℝ) * Real.sqrt p.k by positivity)
      convert hh using 1 <;> (try dsimp [C]) <;> ring

/-- Only query and nonempty-verification work is bounded independently of
useful mass; it has no extra density power on zero-source inputs. -/
theorem augmentedSampler_zero_work {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (hden : CarrierDensity p.b p.J p.S)
    (hC : p.C = 64) (z : ℕ) (ha : 0 < p.a)
    (he : p.e = Nat.log 2 p.b + z) (hk : 0 < p.k) (x : M2Word n)
    (hs : CarrierBase.localResetCount x p.J p.S = 0) :
    preparationCharge (augmentedSampler p hJ 1024) x (finalValidityCost 0 p.b p.J p.S x) ≤
      augmentedChargeConstant z p.a 0 * levelTwoLog p.b *
        (p.b : ℝ)^(1/4 : ℝ) * Real.sqrt p.k := by
  let A := samplerLogCoefficient 64 1024 z p.a 0
  let R := (p.b : ℝ)^(1/4 : ℝ) * Real.sqrt p.k
  let L := (Nat.log 2 p.b : ℝ)+1
  have hA : 0 ≤ A := samplerLogCoefficient_nonneg _ _ _ _ (by norm_num)
  have hL : 1 ≤ L := by
    dsimp [L]
    have := Nat.cast_nonneg (α := ℝ) (Nat.log 2 p.b)
    linarith
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hp := denseProbability_bounds (by norm_num : (0 : ℝ) ≤ 1/4)
    (show (1 : ℝ) ≤ p.b by exact_mod_cast p.density.1)
  have hsp := volumeSampler_zero_work p hJ hden 1024 z (by norm_num) ha he hk x hs
  rw [hC] at hsp
  have hd := denseSampler_weighted_zero_work p hJ z ha he hk x hs
  have hd' : denseProbability (1/4) p.b *
      preparationCharge (EligibleOneDenseFallback.sampler p.J p.S p.hi_le hJ p.e p.a) x
        (finalValidityCost 0 p.b p.J p.S x) ≤ 12 * A * L^2 * R := by
    apply hd.trans
    have hh := mul_le_mul_of_nonneg_right (show L ≤ L^2 by nlinarith)
      (show 0 ≤ 12*A*R by positivity)
    convert hh using 1 <;> dsimp [L,A,R] <;> ring
  have hsp' : preparationCharge (volumeSampler p hJ 1024) x
      (finalValidityCost 0 p.b p.J p.S x) ≤ 18*A*L^2*R := by
    convert hsp using 1 <;> dsimp [L,A,R] <;> ring
  have h := denseAugmented_charge_le (denseProbability (1/4) p.b) hp.1.le
    (by linarith [hp.2]) (volumeSampler p hJ 1024)
    (EligibleOneDenseFallback.sampler p.J p.S p.hi_le hJ p.e p.a) x
    (finalValidityCost 0 p.b p.J p.S x) (by positivity : 0 ≤ 18*A*L^2*R) hsp' hd'
  change preparationCharge (augmentedSampler p hJ 1024) x _ ≤ _ at h
  convert h using 1 <;> simp only [augmentedChargeConstant,levelTwoLog,L,A,R] <;> ring

/-- Zero-source useful mass is the exact final EMPTY mass of the augmented
preparation, including both sparse and dense branches. -/
theorem augmentedSampler_good_mass_zero {n M : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (x : M2Word n)
    (hs : CarrierBase.localResetCount x p.J p.S = 0) :
    prepEventMass (augmentedSampler p hJ D) x
      (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) =
      (augmentedSampler p hJ D).prob x .empty :=
  prepEventMass_good_source_zero p.J p.S _ x
    (by simpa only [liftCount,eventCount_one] using hs)

/-- At least half the sparse adequate-budget useful mass survives augmentation. -/
theorem augmentedSampler_progress_probability_zero {n M : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (ha : 0 < p.a) (hC : 64 ≤ p.C)
    (he : 8 ≤ p.e) (hk : 0 < p.k) (x : M2Word n)
    (hs : CarrierBase.localResetCount x p.J p.S = 0) :
    (volumeZeroProgressConstant/2) * Real.sqrt p.k /
        Real.sqrt (p.k + lowerEventVolume (extendWord x) p.J p.S.starts 2 : ℕ) ≤
      prepEventMass (augmentedSampler p hJ D) x
        (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) := by
  have hsp := volumeSampler_progress_probability_zero (M := M) p hJ D ha hC he hk x hs
  have hp := denseProbability_bounds (by norm_num : (0 : ℝ) ≤ 1/4)
    (show (1 : ℝ) ≤ p.b by exact_mod_cast p.density.1)
  have h := denseAugmented_sparse_good (denseProbability (1/4) p.b) hp.1.le
    (by linarith [hp.2]) hp.2 (volumeSampler p hJ D)
    (EligibleOneDenseFallback.sampler p.J p.S p.hi_le hJ p.e p.a) x
    (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o)
  have hh := mul_le_mul_of_nonneg_left hsp (by norm_num : (0 : ℝ) ≤ 1/2)
  apply le_trans _ h
  convert hh using 1 <;> ring

/-- Every zero-source input on a nonempty public carrier has strictly positive
actual useful-output mass before purification, with no volume promise. -/
theorem augmentedSampler_progress_pos_zero {n M : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (ha : 0 < p.a) (hC : 64 ≤ p.C)
    (he : 8 ≤ p.e) (hk : 0 < p.k) (x : M2Word n)
    (hs : CarrierBase.localResetCount x p.J p.S = 0) :
    0 < prepEventMass (augmentedSampler p hJ D) x
      (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) := by
  apply lt_of_lt_of_le _
    (augmentedSampler_progress_probability_zero p hJ D ha hC he hk x hs)
  have hc := volumeZeroProgressConstant_pos
  have hkr : (0 : ℝ) < p.k := by exact_mod_cast hk
  have hur : (0 : ℝ) <
      (p.k + lowerEventVolume (extendWord x) p.J p.S.starts 2 : ℕ) := by
    exact_mod_cast (show 0 < p.k + lowerEventVolume (extendWord x) p.J p.S.starts 2 by omega)
  positivity

/-- The full zero-source charge decomposes with the exact same useful mass
multiplying the original EMPTY load, prior to any purification. -/
theorem augmentedSampler_charge_zero_decomposition {n M : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (K : ℝ) (x : M2Word n)
    (hs : CarrierBase.localResetCount x p.J p.S = 0) :
    preparationCharge (augmentedSampler p hJ D) x (finalValidityCost K p.b p.J p.S x) =
      preparationCharge (augmentedSampler p hJ D) x (finalValidityCost 0 p.b p.J p.S x) +
      prepEventMass (augmentedSampler p hJ D) x
        (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) *
          emptyOneValidityCost K p.b p.J p.S x := by
  rw [augmentedSampler_good_mass_zero p hJ D x hs]
  exact preparationCharge_original_empty _ x p.J p.b p.b p.S p.S K

end MonoidProduct.FixedHeight.EligibleOneIsolation
