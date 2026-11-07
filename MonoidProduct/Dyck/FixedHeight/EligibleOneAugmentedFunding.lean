import MonoidProduct.Dyck.FixedHeight.EligibleOneAugmentedSampler
import MonoidProduct.Dyck.FixedHeight.EligibleOneSamplerCharge

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Both profile budgets funded by the actual same measured preparation -/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open CarrierBase MonoidProduct.M2 CarrierDetectorStage
open MonoidProduct.Infix.CappedQueryStopped

/-- The fixed public logarithmic factor in the two level-two profiles. -/
noncomputable def levelTwoLog (b : ℕ) : ℝ := ((Nat.log 2 b : ℝ) + 1) ^ 2

/-- The explicit common profile scale on the two answers of one eligible dual. -/
noncomputable def levelTwoScale {n : ℕ} (b : ℕ) (J : Window) (S : PublicMask)
    (x : M2Word n) : ℝ :=
  if eventPredicate 2 J S x then levelTwoLog b * Real.sqrt ((b : ℝ) * carrierSize J S)
  else (b : ℝ) ^ (1 / 4 : ℝ) * levelTwoLog b *
    Real.sqrt ((carrierSize J S : ℝ) + liftVolume 2 J S x)

/-- A single absolute funding constant covers both actual good-mass estimates. -/
noncomputable def levelTwoFundingConstant (C : ℝ) : ℝ :=
  max (C / (volumeProgressConstant / 2)) (C / (1 / 20000000))

/-- Funding constants are nonnegative whenever raw costs are. -/
theorem levelTwoFundingConstant_nonneg {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ levelTwoFundingConstant C :=
  (div_nonneg hC (by have := volumeProgressConstant_pos; positivity)).trans (le_max_left _ _)

/-- Any established raw bound for the actual augmented sampler is funded on
both answers using its proved progress probabilities. No output-dependent
choice of preparation or reciprocal witness scale is introduced. -/
theorem augmentedSampler_funding_positive {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (hD : CarrierDensity p.b p.J p.S)
    {D : ℕ} (hcap : 1024 ≤ D) (ha : 0 < p.a) (hC : 64 ≤ p.C)
    (he : 8 ≤ p.e) (M : ℕ) (hM : 4 ≤ M) (x : M2Word n)
    (hm : 0 < CarrierBase.localResetCount x p.J p.S) (cost : EligibleLiftOutput n → ℝ)
    {C : ℝ} (hcostC : 0 ≤ C)
    (hcharge : preparationCharge (augmentedSampler p hJ D) x cost ≤
      C * levelTwoLog p.b * (p.b : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt p.k *
        countEnvelope (1 / 8) (liftCount 1 p.J p.S x)) :
    preparationCharge (augmentedSampler p hJ D) x cost ≤
      prepEventMass (augmentedSampler p hJ D) x
        (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) *
      levelTwoFundingConstant C * levelTwoScale p.b p.J p.S x *
        countEnvelope (1 / 8) (liftCount 1 p.J p.S x) := by
  let g := prepEventMass (augmentedSampler p hJ D) x
    (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o)
  let H := levelTwoLog p.b * countEnvelope (1 / 8) (liftCount 1 p.J p.S x)
  have hH : 0 ≤ H := mul_nonneg (sq_nonneg _) (countEnvelope_pos _ _).le
  have hk : (0 : ℝ) < p.k := by
    exact_mod_cast hm.trans_le (CarrierBase.localResetCount_le_carrierSize x p.J p.S)
  have hb : (0 : ℝ) < p.b := by exact_mod_cast (show 0 < p.b by have := p.density.1; omega)
  have hg := augmentedSampler_progress_bounds p hJ hD hcap ha hC he M hM x hm
  have hraw : preparationCharge (augmentedSampler p hJ D) x cost ≤
      C * (p.b : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt p.k * H := by
    convert hcharge using 1 <;> dsimp [H] <;> ring
  have hgn : volumeProgressConstant / 2 * Real.sqrt p.k /
      Real.sqrt ((p.k : ℝ) + liftVolume 2 p.J p.S x) ≤ g := by
    simpa only [Nat.cast_add] using hg.1
  have hneg := volume_good_funds hcostC (Real.rpow_nonneg (Nat.cast_nonneg p.b) _)
    hH (show 0 < volumeProgressConstant / 2 by have := volumeProgressConstant_pos; positivity)
    hk (Nat.cast_nonneg _) hraw hgn
  have hpos := dense_good_funds_root hcostC hH (by norm_num : (0 : ℝ) < 1 / 20000000)
    hb hk.le (by norm_num : (1 / 4 : ℝ) + 1 / 4 = 1 / 2) hraw (by simpa only [neg_div] using hg.2)
  have hg0 : 0 ≤ g := (prepEventMass_bounds _ _ _).1
  unfold levelTwoScale
  split_ifs with hx
  · have hs := mul_nonneg (Real.sqrt_nonneg ((p.b : ℝ) * p.k)) hH
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (le_max_right (C / (volumeProgressConstant / 2)) (C / (1 / 20000000))) hs) hg0
    apply hpos.trans
    convert hh using 1 <;> dsimp [levelTwoFundingConstant, H, g, Parameters.k] <;> ring
  · have hs := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p.b) (1 / 4 : ℝ))
      (mul_nonneg (Real.sqrt_nonneg ((p.k : ℝ) + liftVolume 2 p.J p.S x)) hH)
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (le_max_left (C / (volumeProgressConstant / 2)) (C / (1 / 20000000))) hs) hg0
    apply hneg.trans
    convert hh using 1 <;> dsimp [levelTwoFundingConstant, H, g, Parameters.k] <;> ring

end MonoidProduct.FixedHeight.EligibleOneIsolation
