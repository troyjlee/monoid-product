import MonoidProduct.Dyck.FixedHeight.EligibleTwoScaleCost
import MonoidProduct.Dyck.M2.StratifiedScaleSuccess

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Constant-probability useful stops of the actual carrier scale preparation -/
namespace MonoidProduct.FixedHeight.EligibleTwoPhysicalStage
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- The actual finite schedule has the summable Chebyshev early-stopping tail. -/
theorem scale_early_probability (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (ha : 0 < p.a) (r N : ℕ) (hr : r ≤ N) (x : M2Word n)
    (hm : 0 < liftCount 2 p.J (denseMask p.J) x)
    (hscale : ((2 ^ r : ℕ) : ℝ) ≤ (liftCount 2 p.J (denseMask p.J) x : ℝ) / 2) :
    prepEventMass (scalePreparation F p N) x (fun i => i.val < r) ≤
      8 * (2 : ℝ) ^ r / liftCount 2 p.J (denseMask p.J) x := by
  have hm0 : (0 : ℝ) < liftCount 2 p.J (denseMask p.J) x := by exact_mod_cast hm
  have hsum := scalePreparation_early_le F p N r hr x
  have hpoint (i : Fin N) : (if i.val < r then
      (preparation F (p.atScale i.val)).prob x none else 0) ≤
      (8 / (liftCount 2 p.J (denseMask p.J) x : ℝ)) *
        (if i.val < r then (2 : ℝ) ^ i.val else 0) := by
    by_cases hi : i.val < r
    · simp only [ite_eq_left hi]
      have hpow : (2 : ℝ) ^ i.val ≤ (2 : ℝ) ^ r :=
        pow_le_pow_right₀ (by norm_num) hi.le
      have hμ : 2 ≤ (liftCount 2 p.J (denseMask p.J) x : ℝ) / (2 ^ i.val : ℕ) := by
        apply (le_div_iff₀ (by positivity : (0 : ℝ) < (2 ^ i.val : ℕ))).mpr
        push_cast at hscale ⊢
        linarith
      have h := preparation_no_envelope F (p.atScale i.val) ha x hμ
      dsimp only [Parameters.atScale] at h
      simp only [div_div_eq_mul_div] at h
      convert h using 1 <;> first | rfl | (push_cast; ring)
    · simp only [ite_eq_right hi, mul_zero, le_refl]
  calc
    _ ≤ _ := hsum
    _ ≤ ∑ i : Fin N, (8 / (liftCount 2 p.J (denseMask p.J) x : ℝ)) *
        (if i.val < r then (2 : ℝ) ^ i.val else 0) := Finset.sum_le_sum (fun i _ => hpoint i)
    _ = (8 / (liftCount 2 p.J (denseMask p.J) x : ℝ)) *
        (∑ i : Fin N, if i.val < r then (2 : ℝ) ^ i.val else 0) := by rw [Finset.mul_sum]
    _ ≤ (8 / (liftCount 2 p.J (denseMask p.J) x : ℝ)) * (2 : ℝ) ^ r :=
      mul_le_mul_of_nonneg_left (sum_early_two_pow_le r N hr) (by positivity)
    _ = _ := by ring

/-- A late fresh detector says YES with probability at most one quarter on the
original volume promise; larger public accuracy parameters remain valid. -/
theorem preparation_late_quarter (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (ha : 0 < p.a) (hC : 64 ≤ p.C) (he : 8 ≤ p.e)
    (hkW : 0 < p.k + p.W) (x : M2Word n)
    (hV : liftVolume 2 p.J (denseMask p.J) x ≤ p.W)
    (hscale : 16 * liftCount 2 p.J (denseMask p.J) x ≤ p.B) :
    (preparation F p).prob x (some ()) ≤ (1 / 4 : ℝ) := by
  have h := preparation_yes_of_volume F p ha (by omega) hkW x hV
  have hμ : (liftCount 2 p.J (denseMask p.J) x : ℝ) / p.B ≤ 1 / 16 := by
    apply (div_le_iff₀ (by exact_mod_cast p.thinning_pos : (0 : ℝ) < p.B)).mpr
    have hs : (16 : ℝ) * liftCount 2 p.J (denseMask p.J) x ≤ p.B := by
      exact_mod_cast hscale
    linarith
  have hCe : 1 / (p.C : ℝ) ≤ 1 / 64 := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 64)
    exact_mod_cast hC
  have hee : (1 / 2 : ℝ) ^ p.e ≤ (1 / 2 : ℝ) ^ 8 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) he
  norm_num at hee
  linarith

/-- Four fresh late stages give a `1/256` survival bound at an internal prefix. -/
theorem scale_late_probability (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (ha : 0 < p.a) (hC : 64 ≤ p.C) (he : 8 ≤ p.e)
    (hkW : 0 < p.k + p.W) (s N : ℕ) (hN : s + 4 ≤ N) (x : M2Word n)
    (hV : liftVolume 2 p.J (denseMask p.J) x ≤ p.W)
    (hscale : 16 * liftCount 2 p.J (denseMask p.J) x ≤ 2 ^ s) :
    prepEventMass (scalePreparation F p N) x (fun i => s + 4 ≤ i.val) ≤ (1 / 256 : ℝ) := by
  have h := firstNoPreparation_survive_suffix_le s 4 N hN
    (fun i => preparation F (p.atScale i.val)) x
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (fun i => by
      apply preparation_late_quarter F (p.atScale (s + i.val)) ha hC he hkW x hV
      have hp : 2 ^ s ≤ 2 ^ (s + i.val) :=
        pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (by omega)
      exact hscale.trans hp)
  norm_num at h
  exact h

/-- A sufficiently long public schedule returns a genuine stop within fixed
factors of the unknown positive source count with probability at least `9/10`. -/
theorem scalePreparation_good (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (ha : 0 < p.a) (hC : 64 ≤ p.C) (he : 8 ≤ p.e)
    (N : ℕ) (hN : scaleScheduleLength p.k ≤ N) (x : M2Word n)
    (hm : 0 < liftCount 2 p.J (denseMask p.J) x)
    (hV : liftVolume 2 p.J (denseMask p.J) x ≤ p.W) :
    (9 / 10 : ℝ) ≤ prepEventMass (scalePreparation F p N) x
      (GoodScale (liftCount 2 p.J (denseMask p.J) x)) := by
  classical
  have hmk : liftCount 2 p.J (denseMask p.J) x ≤ p.k := by
    have h := liftCount_le_carrierSize (q := 2) p.J (denseMask p.J) x
    simpa only [carrierSize_denseMask ⟨le_rfl, le_rfl⟩, Parameters.k] using h
  have hkW : 0 < p.k + p.W := by omega
  obtain ⟨r, s, hrs, hsN', hearly, hlower, hlate, hupper⟩ := exists_scale_cutoffs hm hmk
  have hsN := hsN'.trans hN
  let P := fun i : Fin N => preparation F (p.atScale i.val)
  have hearly' : prepEventMass (firstNoPreparation N P) x (fun i => i.val < r) ≤
      (1 / 16 : ℝ) := by
    rcases hearly with hr0 | hr
    · subst r
      simp [prepEventMass]
    · have hm0 : (0 : ℝ) < liftCount 2 p.J (denseMask p.J) x := by exact_mod_cast hm
      have h := scale_early_probability F p ha r N (hrs.trans hsN) x hm (by linarith)
      have hh : 8 * (2 : ℝ) ^ r / liftCount 2 p.J (denseMask p.J) x ≤ 1 / 16 := by
        apply (div_le_iff₀ hm0).mpr
        push_cast at hr
        linarith
      exact h.trans hh
  have hl : prepEventMass (firstNoPreparation N P) x (fun i => s + 4 ≤ i.val) ≤
      (1 / 256 : ℝ) := scale_late_probability F p ha hC he hkW s N hsN x hV hlate
  have hpart : prepEventMass (firstNoPreparation N P) x (fun i => i.val < r) +
      prepEventMass (firstNoPreparation N P) x (fun i => r ≤ i.val ∧ i.val < s + 4) +
      prepEventMass (firstNoPreparation N P) x (fun i => s + 4 ≤ i.val) = 1 := by
    rw [← (firstNoPreparation N P).sum_prob x]
    unfold prepEventMass
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hir : i.val < r
    · have hit : ¬ s + 4 ≤ i.val := by omega
      simp [hir, hit, Nat.not_le_of_lt hir]
    · by_cases hit : i.val < s + 4
      · simp [hir, hit, le_of_not_gt hir, Nat.not_le_of_lt hit]
      · simp [hir, hit, le_of_not_gt hit]
  have hsub : prepEventMass (firstNoPreparation N P) x (fun i => r ≤ i.val ∧ i.val < s + 4) ≤
      prepEventMass (firstNoPreparation N P) x (GoodScale (liftCount 2 p.J (denseMask p.J) x)) := by
    apply prepEventMass_mono
    intro i hi
    refine ⟨lt_of_lt_of_le hi.2 hsN, ?_, ?_⟩
    · have hh := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) hi.1
      exact hlower.trans_le (by exact_mod_cast hh)
    · have hh := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ))
        (show i.val ≤ s + 3 by omega)
      exact hh.trans hupper
  change (9 / 10 : ℝ) ≤ prepEventMass (firstNoPreparation N P) x
    (GoodScale (liftCount 2 p.J (denseMask p.J) x))
  linarith

/-- A cap multiplier at least `1024` includes the needed constant number of
late scales, while its largest tested factor remains at most `2Dk`. -/
theorem Parameters.scaleDepth_long {n : ℕ} (p : Parameters n) {D : ℕ}
    (hD : 1024 ≤ D) (hk : 0 < p.k) : scaleScheduleLength p.k ≤ p.scaleDepth D := by
  have hpow : 2 ^ (Nat.log 2 p.k + 10) ≤ D * p.k := by
    have h := Nat.pow_log_le_self 2 hk.ne'
    rw [pow_add]
    norm_num
    nlinarith
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hpow
  unfold scaleScheduleLength Parameters.scaleDepth
  omega

/-- The actual publicly bounded estimator returns a useful scale with constant
probability on `U₂≤W`; all random masks and erroneous detector paths are retained. -/
theorem boundedScalePreparation_good (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    {D : ℕ} (hD : 1024 ≤ D) (ha : 0 < p.a) (hC : 64 ≤ p.C) (he : 8 ≤ p.e)
    (x : M2Word n) (hm : 0 < liftCount 2 p.J (denseMask p.J) x)
    (hV : liftVolume 2 p.J (denseMask p.J) x ≤ p.W) :
    (9 / 10 : ℝ) ≤ prepEventMass (boundedScalePreparation F p D) x
      (GoodScale (liftCount 2 p.J (denseMask p.J) x)) := by
  apply scalePreparation_good F p ha hC he
  apply p.scaleDepth_long hD
  have h := liftCount_le_carrierSize (q := 2) p.J (denseMask p.J) x
  rw [carrierSize_denseMask ⟨le_rfl, le_rfl⟩] at h
  exact hm.trans_le h
  exact hm
  exact hV

end MonoidProduct.FixedHeight.EligibleTwoPhysicalStage
