import MonoidProduct.Dyck.FixedHeight.EligibleOneVolumeMixture
import MonoidProduct.Dyck.FixedHeight.EligibleOneDenseFallbackSampler

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # A single physical preparation funding both eligible-level-two profiles

The actual sparse volume mixture and dense fallback share one original-word
validity predicate. Their raw useful-output probabilities are proved together.
-/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open CarrierBase MonoidProduct.M2 CarrierDetectorStage
open MonoidProduct.Infix.CappedQueryStopped

/-- A public probability selects the dense carrier, keeping original eligibility. -/
noncomputable def augmentedSampler {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (D : ℕ) : Preparation (Fin n) LazyLetter (EligibleLiftOutput n) :=
  let hp := denseProbability_bounds (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (show (1 : ℝ) ≤ p.b by exact_mod_cast p.density.1)
  denseAugmented (denseProbability (1 / 4) p.b) hp.1.le (by linarith [hp.2])
    (volumeSampler p hJ D)
    (EligibleOneDenseFallback.sampler p.J p.S p.hi_le hJ p.e p.a)

/-- The same measured preparation supplies both inputwise funding estimates,
not two independently optimized families of query vectors. -/
theorem augmentedSampler_progress_bounds {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (hD : CarrierDensity p.b p.J p.S)
    {D : ℕ} (hcap : 1024 ≤ D) (ha : 0 < p.a) (hC : 64 ≤ p.C)
    (he : 8 ≤ p.e) (M : ℕ) (hM : 4 ≤ M) (x : M2Word n)
    (hm : 0 < CarrierBase.localResetCount x p.J p.S) :
    let g := prepEventMass (augmentedSampler p hJ D) x
      (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o)
    (volumeProgressConstant / 2 * Real.sqrt p.k /
      Real.sqrt (p.k + lowerEventVolume (extendWord x) p.J p.S.starts 2 : ℕ) ≤ g) ∧
    ((1 / 20000000 : ℝ) * (p.b : ℝ) ^ (-1 / 4 : ℝ) ≤ g) := by
  have hs := volumeSampler_progress_probability p hJ hD hcap ha hC he M hM x hm
  have hd := EligibleOneDenseFallback.sampler_progress_probability p.J p.S p.hi_le hJ
    p.e p.a M he ha hM x hm
  have h := denseAugmented_two_good_bounds (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (show (1 : ℝ) ≤ p.b by exact_mod_cast p.density.1)
    (volumeSampler p hJ D)
    (EligibleOneDenseFallback.sampler p.J p.S p.hi_le hJ p.e p.a) x
    (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) hs hd
  dsimp only at h ⊢
  constructor
  · convert h.1 using 1
    · ring
    · rfl
  · convert h.2 using 1
    · norm_num
    · rfl

/-- All positive-source inputs have positive useful-output probability, before
any exact purification and without conditioning on a successful random mask. -/
theorem augmentedSampler_progress_pos {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (hD : CarrierDensity p.b p.J p.S)
    {D : ℕ} (hcap : 1024 ≤ D) (ha : 0 < p.a) (hC : 64 ≤ p.C)
    (he : 8 ≤ p.e) (M : ℕ) (hM : 4 ≤ M) (x : M2Word n)
    (hm : 0 < CarrierBase.localResetCount x p.J p.S) :
    0 < prepEventMass (augmentedSampler p hJ D) x
      (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) := by
  apply lt_of_lt_of_le _ (augmentedSampler_progress_bounds p hJ hD hcap ha hC he M hM x hm).2
  have hb : (0 : ℝ) < p.b := by exact_mod_cast (show 0 < p.b by have := p.density.1; omega)
  positivity

end MonoidProduct.FixedHeight.EligibleOneIsolation
