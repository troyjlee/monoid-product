import MonoidProduct.Dyck.FixedHeight.EligibleOneSamplerChargeAverage

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Source-count and public logarithmic profiles for the concrete E₂ raw sampler -/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open MonoidProduct.M2 CarrierBase CarrierThinning MonoidProduct.ColoredInversion
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped CarrierDetectorStage

/-- The public fourth-root volume scale always pays the false-EMPTY √k factor. -/
theorem sqrt_carrier_le_volumeScale {b : ℕ} (hb : 1 ≤ b) (k W : ℕ) :
    Real.sqrt (k : ℝ) ≤ volumeScale b k W := by
  have h := sqrt_min_le_finderRoot k (k+W)
  rw [Nat.min_eq_left (Nat.le_add_right _ _),Nat.cast_add] at h
  have hb' : (1 : ℝ) ≤ (b : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hb) (by norm_num)
  have he := finderRoot_quarter (show (0 : ℝ) ≤ k by positivity)
    (show (0 : ℝ) ≤ (k : ℝ)+W by positivity)
  unfold volumeScale
  rw [← he]
  exact h.trans (le_mul_of_one_le_left (finderRoot_nonneg _ _) hb')

/-- Public constant for the real first-NO error contribution. -/
noncomputable def emptyErrorCoefficient (a z : ℕ) (K : ℝ) : ℝ :=
  ((2 : ℝ) ^ (a+1) * (1 / 2 : ℝ) ^ z) * K

/-- Every positive-source input has the requested eighth-power raw-charge saving,
without any guessed-volume or successful-sampling promise. -/
theorem sampler_charge_positive {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (hden : CarrierDensity p.b p.J p.S) (D z : ℕ) (hD : 0 < D) (ha : 0 < p.a)
    (he : p.e = Nat.log 2 p.b + z) {K : ℝ} (hK : 0 ≤ K) (x : M2Word n)
    (hs : 0 < CarrierBase.localResetCount x p.J p.S) :
    preparationCharge (sampler p hJ D) x (finalValidityCost K p.b p.J p.S x) ≤
      (samplerCoefficient p.C D p.e p.a + emptyErrorCoefficient p.a z K) *
        volumeScale p.b p.k p.W *
          countEnvelope (1 / 8) (CarrierBase.localResetCount x p.J p.S) := by
  have hk : 0 < p.k := hs.trans_le (CarrierBase.localResetCount_le_carrierSize x p.J p.S)
  have h := sampler_charge_separated p hJ hden D hD hk ha K x
  have hempty := firstNo_emptyOneValidityCost concreteFamily p D z ha he hK x hs
  have hroot := sqrt_carrier_le_volumeScale p.density.1 p.k p.W
  have hec : 0 ≤ emptyErrorCoefficient p.a z K := by
    unfold emptyErrorCoefficient
    positivity
  have hE := countEnvelope_pos (1/8) (CarrierBase.localResetCount x p.J p.S)
  have hemp : (boundedScalePreparation concreteFamily p D).prob x 0 *
      emptyOneValidityCost K p.b p.J p.S x ≤
      emptyErrorCoefficient p.a z K * volumeScale p.b p.k p.W *
        countEnvelope (1/8) (CarrierBase.localResetCount x p.J p.S) := by
    apply hempty.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hec) hE.le
  simp only [rootEnvelope,neg_div] at h
  calc
    _ ≤ _ := h
    _ ≤ _ := add_le_add le_rfl hemp
    _ = _ := by unfold countEnvelope; ring

/-- The zero-source case retains the asymmetric original EMPTY load explicitly;
it does not silently substitute a positive-source bound. -/
theorem sampler_charge_zero {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (hden : CarrierDensity p.b p.J p.S) (D : ℕ) (hD : 0 < D) (hk : 0 < p.k)
    (ha : 0 < p.a) {K : ℝ} (hK : 0 ≤ K) (x : M2Word n)
    (hs : CarrierBase.localResetCount x p.J p.S = 0) :
    preparationCharge (sampler p hJ D) x (finalValidityCost K p.b p.J p.S x) ≤
      samplerCoefficient p.C D p.e p.a * volumeScale p.b p.k p.W +
        K * Real.sqrt ((p.k : ℝ) + liftVolume 1 p.J p.S x) := by
  have h := sampler_charge_separated p hJ hden D hD hk ha K x
  have hs' : liftCount 1 p.J p.S x = 0 := by
    simpa only [liftCount,eventCount_one] using hs
  have hn := emptyOneValidityCost_nonneg hK p.b p.J p.S x
  have hp := mul_le_mul_of_nonneg_right
    ((boundedScalePreparation concreteFamily p D).prob_le_one x 0) hn
  rw [one_mul,emptyOneValidityCost,ite_eq_left hs'] at hp
  simp only [hs,rootEnvelope,Nat.cast_zero,zero_add,Real.one_rpow,mul_one] at h
  rw [emptyOneValidityCost,ite_eq_left hs'] at h
  exact h.trans (add_le_add le_rfl hp)

/-- An explicit coefficient independent of input length, density, and word.
Only the final logarithmic factor depends on the public density b. -/
noncomputable def samplerLogCoefficient (C D z a : ℕ) (K : ℝ) : ℝ :=
  2 * scaleCoefficient concreteFamily C (2*D) 1 0 * (z+a+1 : ℕ) +
    48 * isolationCoefficient 1073741824 (2048*D) 20 / (1-stageEnvelopeRatio) +
    24 * successorCoefficient D / (1-stageEnvelopeRatio) + emptyErrorCoefficient a z K

/-- All parts of the public logarithmic coefficient are nonnegative. -/
theorem samplerLogCoefficient_nonneg (C D z a : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ samplerLogCoefficient C D z a K := by
  have := scaleCoefficient_nonneg concreteFamily C (2*D) 1 0
  have := isolationCoefficient_nonneg 1073741824 (2048*D) 20
  have := successorCoefficient_nonneg D
  have := stageEnvelopeRatio_mem.2
  unfold samplerLogCoefficient emptyErrorCoefficient
  positivity

/-- The complete coefficient is bounded by one logarithm of public density. -/
theorem samplerCoefficient_log (C D b z a : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    samplerCoefficient C D (Nat.log 2 b+z) a + emptyErrorCoefficient a z K ≤
      samplerLogCoefficient C D z a K * ((Nat.log 2 b : ℝ)+1) := by
  have hS := scaleCoefficient_nonneg concreteFamily C (2*D) 1 0
  have hI := isolationCoefficient_nonneg 1073741824 (2048*D) 20
  have hQ := successorCoefficient_nonneg D
  have hr := stageEnvelopeRatio_mem.2
  have hL := Nat.cast_nonneg (α := ℝ) (Nat.log 2 b)
  have hza := Nat.cast_nonneg (α := ℝ) (z+a)
  have hec : 0 ≤ emptyErrorCoefficient a z K := by
    unfold emptyErrorCoefficient
    positivity
  have htail : 0 ≤ 48 * isolationCoefficient 1073741824 (2048*D) 20 /
      (1-stageEnvelopeRatio) + 24 * successorCoefficient D / (1-stageEnvelopeRatio) +
      emptyErrorCoefficient a z K := by positivity
  unfold samplerCoefficient samplerLogCoefficient
  rw [scaleCoefficient_linear]
  push_cast
  have hmul := mul_nonneg hL htail
  have hmul' := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 *
    scaleCoefficient concreteFamily C (2*D) 1 0) hL) hza
  push_cast at hmul'
  nlinarith

/-- Concrete all-input raw sampler charge with explicit public logarithm and
reciprocal eighth-power source-count saving, using one shared total verifier. -/
theorem sampler_charge_positive_log {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (hden : CarrierDensity p.b p.J p.S) (D z : ℕ) (hD : 0 < D) (ha : 0 < p.a)
    (he : p.e = Nat.log 2 p.b + z) {K : ℝ} (hK : 0 ≤ K) (x : M2Word n)
    (hs : 0 < CarrierBase.localResetCount x p.J p.S) :
    preparationCharge (sampler p hJ D) x (finalValidityCost K p.b p.J p.S x) ≤
      samplerLogCoefficient p.C D z p.a K * ((Nat.log 2 p.b : ℝ)+1) *
        volumeScale p.b p.k p.W * countEnvelope (1/8) (CarrierBase.localResetCount x p.J p.S) := by
  apply (sampler_charge_positive p hJ hden D z hD ha he hK x hs).trans
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (samplerCoefficient_log p.C D p.b z p.a hK)
      (volumeScale_nonneg _ _ _)) (countEnvelope_pos _ _).le

end MonoidProduct.FixedHeight.EligibleOneIsolation
