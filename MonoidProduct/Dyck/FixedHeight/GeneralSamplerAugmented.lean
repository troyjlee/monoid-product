import MonoidProduct.Dyck.FixedHeight.GeneralSamplerFinishHistory
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostConfigured
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerDenseSemantics
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerValidity

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual configured height-parametric sparse/dense raw sampler

Every per-allowance branch here is the proved physical finished sampler, not
an assumed sampling interface. Query-charge profile hypotheses are separated
into the funding adapter until the corresponding quantitative bounds are supplied.
-/
namespace MonoidProduct.FixedHeight.GeneralAugmented
open MonoidProduct.M2 CarrierBase GeneralSamplerStage
open MonoidProduct.Infix.CappedQueryStopped

/-- Public configuration used for every actual finished per-W branch. Precision
is separated from physical scale so the dense branch retains original accuracy. -/
def parameters {G Δ n : ℕ} (J : Window) (S : PublicMask) (b precision W : ℕ)
    (hhi : J.hi ≤ n) (hD : GeneralCarrier G Δ b J S) : Parameters G Δ n where
  S := S
  b := b
  J := J
  B := 1
  C := 64
  W := W
  e := samplerAccuracy precision
  a := 8
  hi_le := hhi
  density := hD
  thinning_pos := by decide

/-- Actual finite per-W preparation with constants a=8, C=64, cap=1024. -/
noncomputable def branch {q G Δ n : ℕ}
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (J : Window) (S : PublicMask) (b precision W : ℕ) (hJ : J.lo ≤ J.hi)
    (hhi : J.hi ≤ n) (hD : GeneralCarrier G Δ b J S) :
    Preparation (Fin n) LazyLetter (EligibleLiftOutput n) :=
  GeneralFinish.sampler A B F (parameters J S b precision W hhi hD) hJ 1024

/-- Each configured actual branch has constant positive-source useful mass
on its actual cumulative-volume promise. -/
theorem branch_good_positive {q G Δ n M : ℕ}
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (J : Window) (S : PublicMask) (b precision W : ℕ) (hJ : J.lo ≤ J.hi)
    (hhi : J.hi ≤ n) (hD : GeneralCarrier G Δ b J S) (hM : 4 ≤ M)
    (x : M2Word n) (hm : 0 < liftCount q J S x) (hV : liftVolume (q+1) J S x ≤ W) :
    (1/10000000:ℝ) ≤ prepEventMass (branch A B F J S b precision W hJ hhi hD) x
      (fun o => o.Valid q J S x ∧ EligibleLiftProgress q M J S x o) := by
  exact GeneralFinish.sampler_progress_probability A B F _ hJ (by decide) (by norm_num [parameters])
    (by norm_num [parameters]) (by dsimp [parameters, samplerAccuracy]; omega) M hM x hm hV

/-- The actual sparse branch executes the complete finite public volume mixture. -/
noncomputable def sparse {q G Δ n : ℕ}
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (J : Window) (S : PublicMask) (b : ℕ) (hJ : J.lo ≤ J.hi)
    (hhi : J.hi ≤ n) (hD : GeneralCarrier G Δ b J S) :
    Preparation (Fin n) LazyLetter (EligibleLiftOutput n) :=
  GeneralMixture.sampler q G b (carrierSize J S)
    (fun W => branch A B F J S b b W hJ hhi hD)

/-- Dense scale one uses the same families and literally the original starts.
The same original-b confidence is retained for the original EMPTY verifier. -/
noncomputable def dense {q G Δ n : ℕ}
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (J : Window) (S : PublicMask) (precision : ℕ) (hG : 1 ≤ G) (hΔ : 1 ≤ Δ)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) :
    Preparation (Fin n) LazyLetter (EligibleLiftOutput n) :=
  branch A B F J (GeneralDense.mask J S) 1 precision
    (GeneralMixture.volumeFactor q*J.length) hJ hhi ((GeneralDense.density J S).mono hG hΔ)

/-- The actual dense preparation has unconditional positive-source progress,
measured with the original host validity and progress predicates. -/
theorem dense_good_positive {q G Δ n M : ℕ}
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (J : Window) (S : PublicMask) (precision : ℕ) (hG : 1 ≤ G) (hΔ : 1 ≤ Δ)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hM : 4 ≤ M)
    (x : M2Word n) (hm : 0 < liftCount q J S x) :
    (1/10000000:ℝ) ≤ prepEventMass (dense A B F J S precision hG hΔ hJ hhi) x
      (fun o => o.Valid q J S x ∧ EligibleLiftProgress q M J S x o) := by
  have hh := branch_good_positive A B F J (GeneralDense.mask J S) 1 precision
    (GeneralMixture.volumeFactor q*J.length) hJ hhi ((GeneralDense.density J S).mono hG hΔ)
    hM x (show 0 < liftCount q J (GeneralDense.mask J S) x from hm)
    (GeneralMixture.volume_le_length q (extendWord x) J S.starts)
  simpa only [dense, GeneralDense.valid_original, GeneralDense.progress_original] using hh

/-- Fully actual sparse/dense raw sampler with public dense weight c*b^(-alpha). -/
noncomputable def sampler {q G Δ n : ℕ}
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (J : Window) (S : PublicMask) (b : ℕ) (hG : 1 ≤ G) (hΔ : 1 ≤ Δ)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : GeneralCarrier G Δ b J S)
    (c α : ℝ) (hc : 0 < c) (hc1 : c ≤ 1/2) (hα : 0 ≤ α) :
    Preparation (Fin n) LazyLetter (EligibleLiftOutput n) :=
  GeneralDense.augmented c α b hc hc1 hα
    (by exact_mod_cast hD.scale_pos) (sparse A B F J S b hJ hhi hD)
    (dense A B F J S b hG hΔ hJ hhi)

/-- Both useful-mass estimates belong to the same fully actual preparation.
Only induction data for lower products and the same source witness are inputs. -/
theorem sampler_good_positive {q G Δ n M : ℕ}
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (J : Window) (S : PublicMask) (b : ℕ) (hG : 1 ≤ G) (hΔ : 1 ≤ Δ)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : GeneralCarrier G Δ b J S)
    (c α : ℝ) (hc : 0 < c) (hc1 : c ≤ 1/2) (hα : 0 ≤ α) (hM : 4 ≤ M)
    (x : M2Word n) (hm : 0 < liftCount q J S x) :
    let g := prepEventMass (sampler A B F J S b hG hΔ hJ hhi hD c α hc hc1 hα) x
      (fun o => o.Valid q J S x ∧ EligibleLiftProgress q M J S x o)
    ((1-GeneralMixture.ratio)/40000000)*finderRoot (carrierSize J S) 1/
      finderRoot (carrierSize J S+liftVolume (q+1) J S x:ℕ) 1 ≤ g ∧
    (c/10000000)*(b:ℝ)^(-α) ≤ g := by
  have hk := hm.trans_le (liftCount_le_carrierSize J S x)
  let E := fun o => o.Valid q J S x ∧ EligibleLiftProgress q M J S x o
  have hs := GeneralMixture.sampler_good_physical J S hD hk
    (fun W => branch A B F J S b b W hJ hhi hD) x E (by norm_num : (0:ℝ) ≤ 1/10000000)
    (fun j hv => branch_good_positive A B F J S b b _ hJ hhi hD hM x hm hv)
  have hd := dense_good_positive A B F J S b hG hΔ hJ hhi hM x hm
  have hh := GeneralDense.augmented_good hc hc1 hα (show (1:ℝ) ≤ b by exact_mod_cast hD.scale_pos)
    (sparse A B F J S b hJ hhi hD) (dense A B F J S b hG hΔ hJ hhi) x E hs hd
  dsimp only at hh ⊢
  constructor
  · convert hh.1 using 1 <;> first | rfl | ring | (simp only [sampler, sparse, E]; rfl)
  · convert hh.2 using 1 <;> first | rfl | ring | (simp only [sampler, sparse, E]; rfl)

/-- The shared total final verifier uses the original E witness even on dense
histories, never the dense or selected carrier's EMPTY load. -/
noncomputable def validity {n q : ℕ} {J : Window} {S : PublicMask}
    (E : EligibleLiftFamily n q J S) (H : GeneralTerminal.LowerProductDual q)
    (x : M2Word n) : EligibleLiftOutput n → ℝ := generalSamplerValidityCost E H x

end MonoidProduct.FixedHeight.GeneralAugmented
