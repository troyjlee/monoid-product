/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.DenseSamplerLedger

/-!
# The Jones sampler supplies the transfer (`jt:sampler-transfer`)

`square-root-products-and-optimization.tex`, Lemma `jt:sampler-transfer`: "Assume the level-`t`
invariant and the quotient algorithms through `R_t = J_r/I_{p_t}`, with `t ≥ 1`.  The minimal
`I_{p_t}` intervals satisfy Proposition `jt:transfer`, with
`h_t(m) = C_t (1 + log (m + 2))^{d_t} / (m + 1)^{ζ_t}`, `ζ_t = min (1/4 - θ_t/2, δ_t/2) > 0`.
Only quotients already available through `R_t` are used."

* **`exists_transferSampler`**: from the product families of `R_0, …, R_t` (`Ladder k t`), the
  level-`t` eligible-event dual (`DenseHost.LevelDual`) and the capped eligible finder
  (`DenseHost.EligibleFinder`), a `Transfer.TransferSampler` for the minimal `I_{p_t}` intervals of
  `J_{k+2}`, whose load profile is exactly `h_t` above.  The preparation of each host length is
  `DenseSampler.densePrep`; its bounds are `DenseSampler.densePrep_load`, `densePrep_valid_mass`,
  `densePrep_central_mass` (centrality `ε = 1/8` from `m₁ = 4` on) and `densePrep_pivot_mass`.
  The majorant is `H(m) = C' (m + 1)^{-ζ_t/2}` (the logarithm absorbed into half the exponent), and
  `∑ H(j)/(j + 1)` converges (`jt:summability`).
* **`rankLossInput_of_samplerInputs`**, **`jonesSqrtBound_of_samplerInputs`**: with
  `jt:transfer` and `jt:action` (`RankLadder.rankLossInput_of_transfer`), the level-`0` step
  (`ja:initial-quotient`) and, at every level `t ≥ 1`, the level-`t` dual and finder give the
  rank-loss input of the ladder, hence `JonesSqrtBound`.

Departure (same statement): a singleton host is not read directly; the sampler treats it like any
other host (its base is empty, every stage answers NO without queries, and EMPTY computes the
complete product).  The level-`t` dual and the finder are used only on the thinned dense hosts
(`js:profile` and `jf:eligible-finder` at those hosts); neither is constructed here.
-/

set_option linter.unusedSectionVars false

namespace MonoidProduct.Jones.SamplerTransfer

open QuantumQueryComplexity Transfer DenseHost DenseSampler SamplerBudget RankLadder RecordRecovery
open scoped BigOperators

/-- The profile `C ellog m ^ d / (m + 1)^ζ` has the nonincreasing majorant
`C M (m + 1)^{-ζ/2}`, and `∑ (j + 1)^{-ζ/2} / (j + 1)` converges (`jt:summability`). -/
private theorem profile_majorant {ζ C : ℝ} (hζ : 0 < ζ) (hC : 0 ≤ C) (d : ℕ) :
    ∃ H : ℕ → ℝ, (∀ m : ℕ, C * ellog m ^ d / ((m : ℝ) + 1) ^ ζ ≤ H m) ∧ Antitone H ∧
      Summable fun j : ℕ => H j / ((j : ℝ) + 1) := by
  obtain ⟨M, hM, hMb⟩ := ellog_pow_le_rpow (half_pos hζ) d
  refine ⟨fun m => C * M * ((m : ℝ) + 1) ^ (-(ζ / 2)), fun m => ?_, fun a b hab => ?_, ?_⟩
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hl : ellog (m : ℝ) ^ d ≤ M * ((m : ℝ) + 1) ^ (ζ / 2) :=
      (pow_le_pow_left₀ (by linarith [one_le_ellog (Nat.cast_nonneg (α := ℝ) m)])
        (ellog_mono (Nat.cast_nonneg _) (by linarith)) d).trans (hMb _ hm1)
    have hz : ((m : ℝ) + 1) ^ (ζ / 2) / ((m : ℝ) + 1) ^ ζ = ((m : ℝ) + 1) ^ (-(ζ / 2)) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hm0 ζ).ne', ← Real.rpow_add hm0]
      ring_nf
    calc C * ellog (m : ℝ) ^ d / ((m : ℝ) + 1) ^ ζ
        ≤ C * (M * ((m : ℝ) + 1) ^ (ζ / 2)) / ((m : ℝ) + 1) ^ ζ := by gcongr
      _ = C * M * (((m : ℝ) + 1) ^ (ζ / 2) / ((m : ℝ) + 1) ^ ζ) := by ring
      _ = C * M * ((m : ℝ) + 1) ^ (-(ζ / 2)) := by rw [hz]
  · have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha hab' (by linarith)) (by positivity)
  · have hs : Summable fun j : ℕ => ((j : ℝ) + 1) ^ (-(1 + ζ / 2)) := by
      have h := (Real.summable_nat_rpow (p := -(1 + ζ / 2))).mpr (by linarith)
      have h' := (summable_nat_add_iff 1).mpr h
      simpa using h'
    refine (hs.mul_left (C * M)).congr fun j => ?_
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [mul_div_assoc, show -(1 + ζ / 2) = -(ζ / 2) + -1 by ring, Real.rpow_add hj,
      Real.rpow_neg_one]
    field_simp

/-- **`jt:sampler-transfer`**: the level-`t` invariant on the dense hosts and the quotient
algorithms through `R_t` give a transfer sampler for the minimal `I_{p_t}` intervals, with load
profile `h_t(m) = C (1 + log (m + 2))^d / (m + 1)^{ζ_t}`, `ζ_t = min (1/4 - θ_t/2, δ_t/2)`. -/
theorem exists_transferSampler {k t : ℕ} (ht1 : 1 ≤ t) (ht : 2 * (t + 1) + k % 2 ≤ k)
    (L : Ladder k t) (I : LevelDual k t) (F : EligibleFinder k t I.θ) :
    haveI := levelFact (k := k) (t := t) (by omega)
    haveI : Fact (k - 2 * t < k + 2) := ⟨by omega⟩
    ∃ (Sm : TransferSampler (Diagram.hookLetter (k + 2))
        (Diagram.rankProjection (n := k + 2) (k - 2 * t))) (C : ℝ) (d : ℕ),
      ∀ m : ℕ, Sm.h m = C * ellog m ^ d / ((m : ℝ) + 1) ^ min (1 / 4 - I.θ / 2) (I.δ / 2) := by
  have := levelFact (k := k) (t := t) (by omega)
  have : Fact (k - 2 * t < k + 2) := ⟨by omega⟩
  obtain ⟨C, hC, d, hload⟩ := densePrep_load ht1 ht I L F
  obtain ⟨p₀, hp₀, hvalid⟩ := densePrep_valid_mass ht1 ht I L F
  obtain ⟨g₁, hg₁, hcentral⟩ := densePrep_central_mass ht1 ht I L F
  obtain ⟨g₂, hg₂, hpivot⟩ := densePrep_pivot_mass ht1 ht I L F
  obtain ⟨H, hH, hanti, hsum⟩ := profile_majorant (zeta_pos I) hC d
  refine ⟨{ C := 1
            p₀ := p₀
            g₀ := min g₁ g₂
            ε := 1 / 8
            m₁ := 4
            h := fun m => C * ellog m ^ d / ((m : ℝ) + 1) ^ zeta I
            H := H
            prep := fun N _ => densePrep I L F N
            C_nonneg := zero_le_one
            p₀_pos := hp₀
            g₀_pos := lt_min hg₁ hg₂
            ε_pos := by norm_num
            h_le := hH
            H_antitone := hanti
            H_summable := hsum
            load := fun N hN x => by
              refine (hload N hN x).trans (le_of_eq ?_)
              unfold decay
              ring
            valid_mass := hvalid
            central_mass := fun N hN x hm => (min_le_left _ _).trans (hcentral N hN x hm)
            pivot_mass := fun N hN x hm _ => (min_le_right _ _).trans (hpivot N hN x hm) },
    C, d, fun m => rfl⟩

/-- **The rank-loss input from the sampler inputs**: the level-`0` step and, at every level
`t ≥ 1` with the ladder through `R_t`, the level-`t` dual and finder on the dense hosts. -/
theorem rankLossInput_of_samplerInputs {k : ℕ}
    (h0 : 2 + k % 2 ≤ k → Nonempty (Ladder k 0) →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, HasDual (levelLoss k 0 n) (A * Real.sqrt n))
    (hI : ∀ t : ℕ, 1 ≤ t → 2 * (t + 1) + k % 2 ≤ k → Nonempty (Ladder k t) →
      ∃ I : LevelDual k t, Nonempty (EligibleFinder k t I.θ)) :
    RankLossInput k := by
  refine rankLossInput_of_transfer h0 fun t ht1 ht hlad => ?_
  obtain ⟨I, ⟨F⟩⟩ := hI t ht1 ht hlad
  obtain ⟨L⟩ := hlad
  obtain ⟨Sm, -⟩ := exists_transferSampler ht1 ht L I F
  exact ⟨Sm⟩

/-- **`JonesSqrtBound` from the sampler inputs** at every strand count. -/
theorem jonesSqrtBound_of_samplerInputs
    (h0 : ∀ k : ℕ, 2 + k % 2 ≤ k → Nonempty (Ladder k 0) →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, HasDual (levelLoss k 0 n) (A * Real.sqrt n))
    (hI : ∀ k t : ℕ, 1 ≤ t → 2 * (t + 1) + k % 2 ≤ k → Nonempty (Ladder k t) →
      ∃ I : LevelDual k t, Nonempty (EligibleFinder k t I.θ)) :
    BlockTriangular.JonesSqrtBound :=
  jonesSqrtBound_of_jonesRankLoss fun k => rankLossInput_of_samplerInputs (h0 k) (hI k)

end MonoidProduct.Jones.SamplerTransfer
