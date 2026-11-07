import MonoidProduct.Dyck.FixedHeight.GeneralSamplerFinishHistory
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerFinishCharge
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostStage

set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace MonoidProduct.FixedHeight.GeneralFinish
open MonoidProduct.M2 CarrierBase CarrierThinning GeneralSamplerStage GeneralIsolation
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped CarrierDetectorStage
variable {q G Δ : ℕ}

/-- Original lower carrier density and deterministic selected caps normalize the
finder root at every tested public scale, without a word-volume promise. -/
theorem finderRoot_volumeScale {n : ℕ} (p : Parameters G Δ n) (D : ℕ)
    (hcap : p.B ≤ D * p.k) :
    finderRoot p.J.length (allowance p) ≤
      (((G:ℝ)+1) * (1 + (p.C : ℝ) + 3 * D)) * volumeScale p.b p.k p.W *
        (p.B : ℝ) ^ (-1 / 4 : ℝ) := by
  have hB : (0 : ℝ) < p.B := by exact_mod_cast p.thinning_pos
  have hk : 0 < p.k := by have := p.thinning_pos; nlinarith
  have hlen : (p.J.length : ℝ) ≤ ((G:ℝ)+1) * p.b * p.k := by
    have h : (p.J.length:ℝ) ≤ (G:ℝ)*p.b*p.k := by
      exact_mod_cast p.density.lower p.J ⟨le_rfl,le_rfl⟩ hk
    nlinarith [Nat.cast_nonneg (α:=ℝ) p.b, Nat.cast_nonneg (α:=ℝ) p.k]
  have hbudget : (allowance p : ℝ) ≤ (1 + (p.C : ℝ) + 3 * D) * (p.k + p.W) / p.B := by
    apply (le_div_iff₀ hB).mpr
    have h := p.totalCap_mul_le D hcap
    exact_mod_cast (by nlinarith : (p.sizeCap + p.volumeBudget) * p.B ≤
      (1 + p.C + 3 * D) * (p.k + p.W))
  let L : ℝ := ((G:ℝ)+1) * (1 + (p.C : ℝ) + 3 * D)
  have hL : 1 ≤ L := by
    dsimp [L]
    have := Nat.cast_nonneg (α := ℝ) p.C
    have := Nat.cast_nonneg (α := ℝ) D
    have := Nat.cast_nonneg (α := ℝ) G
    nlinarith
  have hprod : (p.J.length : ℝ) * allowance p ≤
      L * ((p.b : ℝ) * p.k * (p.k + p.W)) / p.B := by
    calc
      _ ≤ (((G:ℝ)+1) * (p.b : ℝ) * p.k) *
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
  rw [EligibleOneIsolation.finderRoot_quarter (by positivity) (by positivity)]
  apply hroot.trans
  rw [hfac]
  have hLroot : L ^ (1 / 4 : ℝ) ≤ L := by
    calc
      _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = _ := Real.rpow_one _
  have := volumeScale_nonneg p.b p.k p.W
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLroot this) (by positivity)

/-- The stronger public mask stays within a fixed multiple of the local original
carrier count at every tested scale. -/
theorem stronger_block_cap {n : ℕ} (p : Parameters G Δ n) (D : ℕ) (hD : 0 < D)
    (hk : 0 < p.k) (i : Fin (p.scaleDepth D)) :
    (stronger p i.val).B ≤ (2048 * D) * (stronger p i.val).k := by
  have hi : i.val ≤ p.scaleDepth D - 1 := by have := i.isLt; omega
  have h := (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hi).trans (p.lastScale_le D hD hk)
  change 1024 * 2 ^ i.val ≤ 2048 * D * p.k
  nlinarith

/-- Stronger thinning can only decrease the reciprocal quarter-power weight. -/
theorem stronger_power_le {n : ℕ} (p : Parameters G Δ n) (j : ℕ) :
    ((stronger p j).B : ℝ) ^ (-1 / 4 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) ^ (-1 / 4 : ℝ) := by
  apply Real.rpow_le_rpow_of_nonpos (by positivity)
    (show ((2 ^ j : ℕ) : ℝ) ≤ (stronger p j).B by dsimp [stronger]; push_cast; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j])
    (by norm_num)

/-- Every real stopping label satisfies a reciprocal-eighth-power charge bound,
including erroneous premature stops, before a fresh stronger mask is sampled. -/
theorem scale_stop_weight (F : DetectorFamily q (4*G) (Δ+2)) {n : ℕ} (p : Parameters G Δ n)
    (ha : 0 < p.a) (N : ℕ) (x : M2Word n) (i : Fin N) :
    (scalePreparation F p N).prob x i.castSucc * ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 4 : ℝ) ≤
      24 * rootEnvelope (liftCount q p.J p.S x) *
        ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 8 : ℝ) := by
  apply stopping_weight_envelope (liftCount q p.J p.S x)
    (2 ^ i.val) (Nat.two_pow_pos i.val) _
    ((scalePreparation F p N).prob_nonneg x i.castSucc)
    ((scalePreparation F p N).prob_le_one x i.castSucc)
  exact fun hμ => scalePreparation_stop_le F p N x ha i hμ

/-- All selected isolation-call charges sum independently of the public schedule length. -/
theorem scale_stop_weight_sum (F : DetectorFamily q (4*G) (Δ+2)) {n : ℕ} (p : Parameters G Δ n)
    (ha : 0 < p.a) (N : ℕ) (x : M2Word n) :
    (∑ i : Fin N, (scalePreparation F p N).prob x i.castSucc *
      ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 4 : ℝ)) ≤
        24 * rootEnvelope (liftCount q p.J p.S x) / (1 - stageEnvelopeRatio) := by
  have hr := rootEnvelope_pos (liftCount q p.J p.S x)
  calc
    _ ≤ ∑ i : Fin N, 24 * rootEnvelope (liftCount q p.J p.S x) *
        ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 8 : ℝ) :=
      Finset.sum_le_sum (fun i _ => scale_stop_weight F p ha N x i)
    _ = (24 * rootEnvelope (liftCount q p.J p.S x)) *
        ∑ i : Fin N, ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 8 : ℝ) := by rw [Finset.mul_sum]
    _ ≤ (24 * rootEnvelope (liftCount q p.J p.S x)) *
        (1 / (1 - stageEnvelopeRatio)) :=
      mul_le_mul_of_nonneg_left (scale_eighth_sum_le N) (by positivity)
    _ = _ := by ring


end MonoidProduct.FixedHeight.GeneralFinish
