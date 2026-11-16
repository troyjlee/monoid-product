/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities

/-!
# The load potentials of the exact-certificate induction

The proofs of `lem:base` and `prop:lift` bound the loads of the assembled dual by potentials,
negative `F_- (A - B (s+1)^{-ε})` and positive `F_+ (A' r^{-ε} - B' (s+1)^{-ε})`. Here
`F_- = Φ sqrt (K + U)` and `F_+ = Φ' sqrt K` (`ε = 1/2` and `K = k` in `lem:base`). This file proves
the real inequalities of that potential calculation.

* `weighted_cs`: `eq:weightedcs`, `∑_j sqrt (K_j/K) sqrt (K_j + U_j) ≤ sqrt (K + U)` when masses
  and volumes do not increase.
* `positive_inequality`: `eq:positiveinequality`, `q ≤ p^{1-ε} ≤ ε + (1 - ε) p` for
  `p = ∑ a_j^2`, `q = ∑ a_j^{2-ε}` and probabilities `a_j`.
* `negative_continuation`: the weighted negative child potentials are at most the parent's with
  `(s+1)^{-ε}` replaced by any common lower bound `τ` of the children's.
* `positive_continuation`: the weighted positive child potentials (with `r_j = a_j r`) are at
  most the parent's minus `B' (κ - 1) (s+1)^{-ε}`, when every child has
  `(s_j+1)^{-ε} ≥ κ (s+1)^{-ε}` and `A' (1 - ε) ≥ B' κ`.
* `node_balance`: if the label probabilities sum to one, every valid continuation is at most the
  parent potential, useful labels save `S`, and the useful mass times `S` pays the preparation
  load, then the node's load is at most the parent potential.
-/

namespace MonoidProduct.Jones.CertificatePotential

open scoped BigOperators

/-- `eq:weightedcs`: non-increasing masses and volumes make the reciprocally scaled children's
negative scales sum to at most the parent's. -/
theorem weighted_cs {ι : Type*} (s : Finset ι) (K U : ι → ℝ) {K₀ U₀ : ℝ} (hK₀ : 0 < K₀)
    (hK : ∀ j ∈ s, 0 ≤ K j) (hU : ∀ j ∈ s, 0 ≤ U j) (hKs : ∑ j ∈ s, K j ≤ K₀)
    (hUs : ∑ j ∈ s, U j ≤ U₀) :
    ∑ j ∈ s, Real.sqrt (K j / K₀) * Real.sqrt (K j + U j) ≤ Real.sqrt (K₀ + U₀) := by
  have hsq : 0 < Real.sqrt K₀ := Real.sqrt_pos.mpr hK₀
  have hrw : ∀ j ∈ s, Real.sqrt (K j / K₀) * Real.sqrt (K j + U j) =
      Real.sqrt (K j) * Real.sqrt (K j + U j) / Real.sqrt K₀ := by
    intro j _
    rw [Real.sqrt_div' _ hK₀.le]
    ring
  rw [Finset.sum_congr rfl hrw, ← Finset.sum_div, div_le_iff₀ hsq]
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt s (fun j => Real.sqrt (K j))
    (fun j => Real.sqrt (K j + U j))
  have h1 : ∑ j ∈ s, Real.sqrt (K j) ^ 2 = ∑ j ∈ s, K j :=
    Finset.sum_congr rfl fun j hj => Real.sq_sqrt (hK j hj)
  have h2 : ∑ j ∈ s, Real.sqrt (K j + U j) ^ 2 = ∑ j ∈ s, (K j + U j) :=
    Finset.sum_congr rfl fun j hj => Real.sq_sqrt (add_nonneg (hK j hj) (hU j hj))
  rw [h1, h2] at hCS
  calc ∑ j ∈ s, Real.sqrt (K j) * Real.sqrt (K j + U j)
      ≤ Real.sqrt (∑ j ∈ s, K j) * Real.sqrt (∑ j ∈ s, (K j + U j)) := hCS
    _ ≤ Real.sqrt K₀ * Real.sqrt (K₀ + U₀) := by
        refine mul_le_mul (Real.sqrt_le_sqrt hKs) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
        rw [Finset.sum_add_distrib]
        linarith
    _ = Real.sqrt (K₀ + U₀) * Real.sqrt K₀ := mul_comm _ _

/-- `eq:positiveinequality`: for probabilities `a_j` and `0 < ε ≤ 1`,
`∑ a_j^{2-ε} ≤ (∑ a_j^2)^{1-ε} ≤ ε + (1 - ε) ∑ a_j^2`. -/
theorem positive_inequality {ι : Type*} (s : Finset ι) (a : ι → ℝ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (ha : ∀ j ∈ s, 0 ≤ a j) (hsum : ∑ j ∈ s, a j = 1) :
    ∑ j ∈ s, a j ^ (2 - ε) ≤ (∑ j ∈ s, a j ^ 2) ^ (1 - ε) ∧
      (∑ j ∈ s, a j ^ 2) ^ (1 - ε) ≤ ε + (1 - ε) * ∑ j ∈ s, a j ^ 2 := by
  have hp0 : 0 ≤ ∑ j ∈ s, a j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (a j)
  refine ⟨?_, ?_⟩
  · have hJ := (Real.concaveOn_rpow (p := 1 - ε) (by linarith) (by linarith)).le_map_sum
      (t := s) (w := a) (p := a) ha hsum (fun j hj => Set.mem_Ici.mpr (ha j hj))
    simp only [smul_eq_mul] at hJ
    have h1 : ∀ j ∈ s, a j ^ (2 - ε) = a j * a j ^ (1 - ε) := by
      intro j hj
      rw [show (2 : ℝ) - ε = 1 + (1 - ε) by ring, Real.rpow_add' (ha j hj) (by linarith),
        Real.rpow_one]
    have h2 : ∀ j ∈ s, a j * a j = a j ^ 2 := fun j _ => (sq (a j)).symm
    rw [Finset.sum_congr rfl h1, ← Finset.sum_congr rfl h2]
    exact hJ
  · have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - ε) (w₂ := ε)
      (p₁ := ∑ j ∈ s, a j ^ 2) (p₂ := 1) (by linarith) hε0.le hp0 zero_le_one (by ring)
    rw [Real.one_rpow, mul_one, mul_one] at h
    linarith

/-- Negative continuation: if `τ ≤ (s_j + 1)^{-ε}` for every child and `A - B τ ≥ 0`, the
reciprocally scaled child potentials `Φ sqrt (K_j + U_j) (A - B (s_j+1)^{-ε})` sum to at most
`Φ sqrt (K + U) (A - B τ)`. -/
theorem negative_continuation {ι : Type*} (s : Finset ι) (K U : ι → ℝ) (sj : ι → ℕ)
    {K₀ U₀ Φ A B τ ε : ℝ} (hK₀ : 0 < K₀) (hK : ∀ j ∈ s, 0 ≤ K j) (hU : ∀ j ∈ s, 0 ≤ U j)
    (hKs : ∑ j ∈ s, K j ≤ K₀) (hUs : ∑ j ∈ s, U j ≤ U₀) (hΦ : 0 ≤ Φ) (hB : 0 ≤ B)
    (hτ : ∀ j ∈ s, τ ≤ ((sj j : ℝ) + 1) ^ (-ε)) (hAB : 0 ≤ A - B * τ) :
    ∑ j ∈ s, Real.sqrt (K j / K₀) *
        (Φ * Real.sqrt (K j + U j) * (A - B * ((sj j : ℝ) + 1) ^ (-ε))) ≤
      Φ * Real.sqrt (K₀ + U₀) * (A - B * τ) := by
  have hterm : ∀ j ∈ s, Real.sqrt (K j / K₀) *
        (Φ * Real.sqrt (K j + U j) * (A - B * ((sj j : ℝ) + 1) ^ (-ε))) ≤
      Φ * (A - B * τ) * (Real.sqrt (K j / K₀) * Real.sqrt (K j + U j)) := by
    intro j hj
    have hw : 0 ≤ Real.sqrt (K j / K₀) * (Φ * Real.sqrt (K j + U j)) :=
      mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hΦ (Real.sqrt_nonneg _))
    have hle : A - B * ((sj j : ℝ) + 1) ^ (-ε) ≤ A - B * τ := by
      have := mul_le_mul_of_nonneg_left (hτ j hj) hB
      linarith
    calc Real.sqrt (K j / K₀) * (Φ * Real.sqrt (K j + U j) * (A - B * ((sj j : ℝ) + 1) ^ (-ε)))
        = Real.sqrt (K j / K₀) * (Φ * Real.sqrt (K j + U j)) *
            (A - B * ((sj j : ℝ) + 1) ^ (-ε)) := by ring
      _ ≤ Real.sqrt (K j / K₀) * (Φ * Real.sqrt (K j + U j)) * (A - B * τ) :=
          mul_le_mul_of_nonneg_left hle hw
      _ = Φ * (A - B * τ) * (Real.sqrt (K j / K₀) * Real.sqrt (K j + U j)) := by ring
  calc ∑ j ∈ s, Real.sqrt (K j / K₀) *
        (Φ * Real.sqrt (K j + U j) * (A - B * ((sj j : ℝ) + 1) ^ (-ε)))
      ≤ ∑ j ∈ s, Φ * (A - B * τ) * (Real.sqrt (K j / K₀) * Real.sqrt (K j + U j)) :=
        Finset.sum_le_sum hterm
    _ = Φ * (A - B * τ) * ∑ j ∈ s, Real.sqrt (K j / K₀) * Real.sqrt (K j + U j) := by
        rw [Finset.mul_sum]
    _ ≤ Φ * (A - B * τ) * Real.sqrt (K₀ + U₀) :=
        mul_le_mul_of_nonneg_left (weighted_cs s K U hK₀ hK hU hKs hUs) (mul_nonneg hΦ hAB)
    _ = Φ * Real.sqrt (K₀ + U₀) * (A - B * τ) := by ring

/-- Positive continuation: with probabilities `a_j` (the target fractions `r_j / r`), `r > 0`,
`r ≤ s + 1`, `κ (s+1)^{-ε} ≤ (s_j+1)^{-ε}` for every child, `κ ≥ 1` and `A' (1 - ε) ≥ B' κ`,
the weighted child potentials `a_j^2 (A' (a_j r)^{-ε} - B' (s_j+1)^{-ε})` sum to at most the
parent's `A' r^{-ε} - B' (s+1)^{-ε}` minus `B' (κ - 1) (s+1)^{-ε}`. -/
theorem positive_continuation {ι : Type*} (s : Finset ι) (a : ι → ℝ) (sj : ι → ℕ)
    {r s₀ ε A' B' κ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (ha : ∀ j ∈ s, 0 ≤ a j)
    (hsum : ∑ j ∈ s, a j = 1) (hr : 0 < r) (hrs : r ≤ s₀ + 1)
    (hκ : 1 ≤ κ) (hB' : 0 ≤ B') (hA' : B' * κ ≤ A' * (1 - ε))
    (hsj : ∀ j ∈ s, κ * (s₀ + 1) ^ (-ε) ≤ ((sj j : ℝ) + 1) ^ (-ε)) :
    ∑ j ∈ s, a j ^ 2 * (A' * (a j * r) ^ (-ε) - B' * ((sj j : ℝ) + 1) ^ (-ε)) ≤
      A' * r ^ (-ε) - B' * (s₀ + 1) ^ (-ε) - B' * (κ - 1) * (s₀ + 1) ^ (-ε) := by
  have ht0 : 0 < (s₀ + 1) ^ (-ε) := Real.rpow_pos_of_pos (by linarith) _
  have hRt : (s₀ + 1) ^ (-ε) ≤ r ^ (-ε) := Real.rpow_le_rpow_of_nonpos hr hrs (by linarith)
  have hterm : ∀ j ∈ s, a j ^ 2 * (A' * (a j * r) ^ (-ε) - B' * ((sj j : ℝ) + 1) ^ (-ε)) ≤
      A' * r ^ (-ε) * a j ^ (2 - ε) - B' * κ * (s₀ + 1) ^ (-ε) * a j ^ 2 := by
    intro j hj
    have haj := ha j hj
    have hpow : a j ^ 2 * (a j * r) ^ (-ε) = a j ^ (2 - ε) * r ^ (-ε) := by
      rw [Real.mul_rpow haj hr.le]
      rcases haj.eq_or_lt with h | h
      · have h2ε : (2 : ℝ) - ε ≠ 0 := by
          have : (0 : ℝ) < 2 - ε := by linarith
          exact this.ne'
        rw [← h]
        simp [Real.zero_rpow h2ε]
      · rw [sub_eq_add_neg, Real.rpow_add h, Real.rpow_two]
        ring
    have hy := mul_le_mul_of_nonneg_left (hsj j hj) (mul_nonneg hB' (sq_nonneg (a j)))
    have he : a j ^ 2 * (A' * (a j * r) ^ (-ε) - B' * ((sj j : ℝ) + 1) ^ (-ε)) =
        A' * (a j ^ 2 * (a j * r) ^ (-ε)) - B' * a j ^ 2 * ((sj j : ℝ) + 1) ^ (-ε) := by ring
    rw [he, hpow]
    linarith
  have hle : ∑ j ∈ s, a j ^ 2 * (A' * (a j * r) ^ (-ε) - B' * ((sj j : ℝ) + 1) ^ (-ε)) ≤
      A' * r ^ (-ε) * ∑ j ∈ s, a j ^ (2 - ε) -
        B' * κ * (s₀ + 1) ^ (-ε) * ∑ j ∈ s, a j ^ 2 := by
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine hle.trans ?_
  rcases hε1.eq_or_lt with h | h
  · -- `ε = 1`: then `B' = 0` and `∑ a_j^{2-ε} = ∑ a_j = 1`.
    have hB'0 : B' = 0 := by
      have h1 : B' ≤ B' * κ := le_mul_of_one_le_right hB' hκ
      rw [h, sub_self, mul_zero] at hA'
      linarith
    have hq : ∑ j ∈ s, a j ^ (2 - ε) = 1 := by
      rw [h]
      norm_num [hsum]
    rw [hq, hB'0]
    linarith
  · -- `ε < 1`: then `A' ≥ 0`.
    have hA'0 : 0 ≤ A' := by
      have h1 : 0 ≤ A' * (1 - ε) := le_trans (mul_nonneg hB' (by linarith)) hA'
      by_contra hneg
      have : A' * (1 - ε) < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) (by linarith)
      linarith
    have haj1 : ∀ j ∈ s, a j ^ 2 ≤ a j := by
      intro j hj
      have h1 : a j ≤ 1 := hsum ▸ Finset.single_le_sum ha hj
      nlinarith [ha j hj]
    have hp1 : ∑ j ∈ s, a j ^ 2 ≤ 1 := hsum ▸ Finset.sum_le_sum haj1
    obtain ⟨hq1, hq2⟩ := positive_inequality s a hε0 hε1 ha hsum
    have hq : (1 - ε) * (1 - ∑ j ∈ s, a j ^ 2) ≤ 1 - ∑ j ∈ s, a j ^ (2 - ε) := by
      linarith
    have hpos : 0 ≤ (1 - ε) * (1 - ∑ j ∈ s, a j ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hq
      (mul_nonneg hA'0 (Real.rpow_nonneg hr.le (-ε)))
    have h2 := mul_le_mul_of_nonneg_left hRt (mul_nonneg hA'0 hpos)
    have h3 := mul_le_mul_of_nonneg_left hA'
      (mul_nonneg ht0.le (by linarith : (0 : ℝ) ≤ 1 - ∑ j ∈ s, a j ^ 2))
    linarith

/-- Node balance: label probabilities `π` summing to one, continuations at most the parent
potential `Pot` with saving `S` on useful labels, and a preparation load `P` paid by the useful
mass times `S` give a total load `P + ∑ π_p cont_p ≤ Pot`. -/
theorem node_balance {O : Type*} [Fintype O] (π cont : O → ℝ) (useful : O → Bool)
    {Pot S P : ℝ} (hπ : ∀ p, 0 ≤ π p) (hsum : ∑ p, π p = 1)
    (hcont : ∀ p, 0 < π p → cont p ≤ Pot - (if useful p then S else 0))
    (hpay : P ≤ (∑ p, if useful p then π p else 0) * S) :
    P + ∑ p, π p * cont p ≤ Pot := by
  have h1 : ∀ p ∈ (Finset.univ : Finset O),
      π p * cont p ≤ π p * (Pot - (if useful p then S else 0)) := by
    intro p _
    rcases (hπ p).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hcont p h) h.le
  have h2 : ∑ p, π p * (Pot - (if useful p then S else 0)) =
      Pot - (∑ p, if useful p then π p else 0) * S := by
    have h3 : ∀ p ∈ (Finset.univ : Finset O), π p * (Pot - (if useful p then S else 0)) =
        Pot * π p - (if useful p then π p else 0) * S := by
      intro p _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h3, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hsum, mul_one]
  have := Finset.sum_le_sum h1
  rw [h2] at this
  linarith

end MonoidProduct.Jones.CertificatePotential
