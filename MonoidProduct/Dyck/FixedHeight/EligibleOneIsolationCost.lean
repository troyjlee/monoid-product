import MonoidProduct.Dyck.FixedHeight.EligibleOneIsolationProbability
import MonoidProduct.Dyck.M2.ScaleStopWeights

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # All-path public cost of stronger carrier isolation -/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped CarrierDetectorStage

/-- The finder's nested square roots are a fourth root of the length-volume product. -/
theorem finderRoot_quarter {L W : ℝ} (hL : 0 ≤ L) (hW : 0 ≤ W) :
    finderRoot L W = (L * W) ^ (1 / 4 : ℝ) := by
  unfold finderRoot
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg hL hW)]
  norm_num

/-- Original lower carrier density and deterministic selected caps normalize the
finder root at every tested public scale, without a word-volume promise. -/
theorem finderRoot_volumeScale {n : ℕ} (p : Parameters n) (D : ℕ)
    (hcap : p.B ≤ D * p.k) :
    finderRoot p.J.length (allowance p) ≤
      (16 * (1 + (p.C : ℝ) + 3 * D)) * volumeScale p.b p.k p.W *
        (p.B : ℝ) ^ (-1 / 4 : ℝ) := by
  have hB : (0 : ℝ) < p.B := by exact_mod_cast p.thinning_pos
  have hk : 0 < p.k := by have := p.thinning_pos; nlinarith
  have hlen : (p.J.length : ℝ) ≤ 16 * p.b * p.k := by
    exact_mod_cast p.density.2 p.J ⟨le_rfl, le_rfl⟩ hk
  have hbudget : (allowance p : ℝ) ≤ (1 + (p.C : ℝ) + 3 * D) * (p.k + p.W) / p.B := by
    apply (le_div_iff₀ hB).mpr
    have h := p.totalCap_mul_le D hcap
    exact_mod_cast (by nlinarith : (p.sizeCap + p.volumeBudget) * p.B ≤
      (1 + p.C + 3 * D) * (p.k + p.W))
  let L : ℝ := 16 * (1 + (p.C : ℝ) + 3 * D)
  have hL : 1 ≤ L := by
    dsimp [L]
    have := Nat.cast_nonneg (α := ℝ) p.C
    have := Nat.cast_nonneg (α := ℝ) D
    linarith
  have hprod : (p.J.length : ℝ) * allowance p ≤
      L * ((p.b : ℝ) * p.k * (p.k + p.W)) / p.B := by
    calc
      _ ≤ (16 * (p.b : ℝ) * p.k) *
          ((1 + (p.C : ℝ) + 3 * D) * (p.k + p.W) / p.B) := by gcongr
      _ = _ := by dsimp [L]; ring
  have hroot := Real.rpow_le_rpow (by positivity) hprod (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hbase : ((p.b : ℝ) * p.k * (p.k + p.W)) ^ (1 / 4 : ℝ) =
      volumeScale p.b p.k p.W := by
    unfold volumeScale
    rw [mul_assoc, Real.mul_rpow (by positivity) (by positivity)]
  have hfac : (L * ((p.b : ℝ) * p.k * (p.k + p.W)) / p.B) ^ (1 / 4 : ℝ) =
      L ^ (1 / 4 : ℝ) * volumeScale p.b p.k p.W * (p.B : ℝ) ^ (-1 / 4 : ℝ) := by
    rw [Real.div_rpow (by positivity) hB.le,
      Real.mul_rpow (x := L) (by positivity) (by positivity), hbase,
      show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.rpow_neg hB.le]
    ring
  rw [finderRoot_quarter (by positivity) (by positivity)]
  apply hroot.trans
  rw [hfac]
  have hLroot : L ^ (1 / 4 : ℝ) ≤ L := by
    calc
      _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = _ := Real.rpow_one _
  have := volumeScale_nonneg p.b p.k p.W
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLroot this) (by positivity)

/-- Public isolation coefficient, independent of host length, density, and word. -/
noncomputable def isolationCoefficient (C D t : ℕ) : ℝ :=
  16 * cappedFinderLocalConstant 48 * ((t : ℝ) + 32) * (16 * (1 + (C : ℝ) + 3 * D))

/-- The isolation coefficient is nonnegative. -/
theorem isolationCoefficient_nonneg (C D t : ℕ) : 0 ≤ isolationCoefficient C D t := by
  have := cappedFinderLocalConstant_nonneg (C := 48) (by norm_num)
  unfold isolationCoefficient
  positivity

/-- The actual fresh-mask finder has the required inverse-quarter-power public cap. -/
theorem preparation_cost_volumeScale {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (hD : CarrierDensity p.b p.J p.S) (t D : ℕ) (hcap : p.B ≤ D * p.k)
    (x : M2Word n) :
    (preparation p hJ t).cost x ≤ isolationCoefficient p.C D t *
      volumeScale p.b p.k p.W * (p.B : ℝ) ^ (-1 / 4 : ℝ) := by
  have h := preparation_cost_cap p hJ hD t x
  have hs := finderRoot_volumeScale p D hcap
  have hc := cappedFinderLocalConstant_nonneg (C := 48) (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 16 * cappedFinderLocalConstant 48 * ((t : ℝ) + 32) by positivity)
  exact h.trans (by convert hm using 1 <;> unfold isolationCoefficient <;> ring)

/-- Every real stopping label satisfies a reciprocal-eighth-power charge bound,
including erroneous premature stops, before a fresh stronger mask is sampled. -/
theorem scale_stop_weight (F : DetectorFamily) {n : ℕ} (p : Parameters n)
    (ha : 0 < p.a) (N : ℕ) (x : M2Word n) (i : Fin N) :
    (scalePreparation F p N).prob x i.castSucc * ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 4 : ℝ) ≤
      24 * rootEnvelope (CarrierBase.localResetCount x p.J p.S) *
        ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 8 : ℝ) := by
  apply stopping_weight_envelope (CarrierBase.localResetCount x p.J p.S)
    (2 ^ i.val) (Nat.two_pow_pos i.val) _
    ((scalePreparation F p N).prob_nonneg x i.castSucc)
    ((scalePreparation F p N).prob_le_one x i.castSucc)
  exact fun hμ => scalePreparation_stop_le F p N x ha i hμ

/-- All selected isolation-call charges sum independently of the public schedule length. -/
theorem scale_stop_weight_sum (F : DetectorFamily) {n : ℕ} (p : Parameters n)
    (ha : 0 < p.a) (N : ℕ) (x : M2Word n) :
    (∑ i : Fin N, (scalePreparation F p N).prob x i.castSucc *
      ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 4 : ℝ)) ≤
        24 * rootEnvelope (CarrierBase.localResetCount x p.J p.S) / (1 - stageEnvelopeRatio) := by
  have hr := rootEnvelope_pos (CarrierBase.localResetCount x p.J p.S)
  calc
    _ ≤ ∑ i : Fin N, 24 * rootEnvelope (CarrierBase.localResetCount x p.J p.S) *
        ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 8 : ℝ) :=
      Finset.sum_le_sum (fun i _ => scale_stop_weight F p ha N x i)
    _ = (24 * rootEnvelope (CarrierBase.localResetCount x p.J p.S)) *
        ∑ i : Fin N, ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 8 : ℝ) := by rw [Finset.mul_sum]
    _ ≤ (24 * rootEnvelope (CarrierBase.localResetCount x p.J p.S)) *
        (1 / (1 - stageEnvelopeRatio)) :=
      mul_le_mul_of_nonneg_left (scale_eighth_sum_le N) (by positivity)
    _ = _ := by ring

end MonoidProduct.FixedHeight.EligibleOneIsolation
