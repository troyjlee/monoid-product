/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.LevelZeroBounds
import MonoidProduct.Jones.SourceSamplerBuild
import MonoidProduct.Jones.Auinger.Generation

/-!
# The first eligible-event dual and its consequences (`ja:level-one`, `ja:initial-quotient`)

`square-root-products-and-optimization.tex`, section `ja:base`.

* `levelZeroSampler`: the level-zero sampler of `LevelZeroSampler` is a `SourceSampler k 0 0 (1/2)`
  (centrality fraction `1/8`, cutoff `m₁ = 4`): its useful mass is at least `1/4`
  (`zuseful_ge`) and its raw charge is at most `2^34 √(κ + U_1) / √(s + 1)` (`zcharge_le`), which
  gives both bounds with `β = 1/4`, `γ = 1/4` and no logarithm; for the second, `U_1 ≤ hi - lo`
  (`jonesVolume_le`) and `hi - lo < B (κ + 2)` (`length_lt_pieceBase`).
* `nodeDuals_levelOne` (`ja:level-one`): the lifting `jl:lifting` at source level zero turns the
  sampler into the level duals of `𝓘_1`, with `θ_1 = 1/4` and `δ_1 = 1/8`.  The manuscript proves
  `θ_1 = 0` and `δ_1 = 1/2` by the same Bellman recursion run directly; the weaker exponents are
  all `NodeDuals` needs.  No product family is used: the level-zero sampler queries letters only.
* `levelZeroStep`, `initialQuotient` (`ja:initial-quotient`, on `k + 2 ≥ 4` strands, i.e.
  `2 + k % 2 ≤ k`): the level-`0` rank-loss duals of cost `A √n`, from the level-one dual on the
  dense host at scale one (`levelZero_of_levelDual`), and the product family of
  `R_1 = J_{k+2} / I_{k-2}` (`Ladder k 1`, from the rank ladder).
* `rankLossInput`, `BlockTriangular.jonesSqrtBound`: the rank-loss input of every Jones monoid
  and the square-root family on the hook–identity alphabet, unconditionally.
* `BlockTriangular.productSqrtBound`, `BlockTriangular.hasRootFamily`: the block triangular
  theorem for every configuration, and square-root families for every finite aperiodic monoid
  (`cor:aperiodic`), with Auinger's generation theorem.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.LevelOne

open Finset QuantumQueryComplexity MonoidProduct.FixedHeight.CarrierThinning
open Continuation SourceDetector EligibleFinding Lifting Transfer DenseHost SamplerPurification
open SamplerBudget RecordRecovery RankLadder SourceSampling
open scoped BigOperators

variable {k : ℕ}

/-- The exponents of the level-zero sampler: `β = 1/4`. -/
private theorem beta_zero : beta 0 = 1 / 4 := by
  unfold beta
  norm_num

/-- The exponents of the level-zero sampler: `γ = 1/4`. -/
private theorem gamma_zero : gamma 0 (1 / 2) = 1 / 4 := by
  unfold gamma alpha
  norm_num

/-- Without a logarithm, `h(s) = (s + 1)^{-1/4} ≥ 1 / √(s + 1)`. -/
private theorem decay_ge (s : ℕ) :
    1 / Real.sqrt ((s : ℝ) + 1) ≤ decay 0 (gamma 0 (1 / 2)) s := by
  rw [gamma_zero]
  unfold decay
  rw [pow_zero, Real.sqrt_eq_rpow]
  have h1 : (1 : ℝ) ≤ s + 1 := by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  exact one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))

/-- The raw charge of the level-zero sampler against the useful mass:
`D ≤ 2^36 g √(κ + U_1) h(s)`. -/
private theorem zcharge_decay {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) {lo hi : ℕ}
    (E : Finset ℕ) (hhi : hi ≤ N - 1) (hE : E ⊆ pieceBase hB σ lo hi)
    (hne : (pieceBase hB σ lo hi).Nonempty) (w : Fin N → Option (Fin (k + 1))) :
    rawCharge (zprep hB σ lo hi E).P (zprep hB σ lo hi E).vload w ≤
      2 ^ 36 * eventMass (zprep hB σ lo hi E).P ((zprep hB σ lo hi E).useful (1 / 8) 4) w *
        Real.sqrt ((pieceBase hB σ lo hi).card + sourceVolume 1 (subHost hB σ lo hi E) w) *
          decay 0 (gamma 0 (1 / 2)) (sourceCount 0 (subHost hB σ lo hi E) w) := by
  have hD := zcharge_le hB σ E hhi hE hne w
  have hg := zuseful_ge hB σ E hhi hE hne w
  have hdec := decay_ge (sourceCount 0 (subHost hB σ lo hi E) w)
  set D := rawCharge (zprep hB σ lo hi E).P (zprep hB σ lo hi E).vload w
  set g := eventMass (zprep hB σ lo hi E).P ((zprep hB σ lo hi E).useful (1 / 8) 4) w
  set X := Real.sqrt ((pieceBase hB σ lo hi).card + sourceVolume 1 (subHost hB σ lo hi E) w)
  set h := decay 0 (gamma 0 (1 / 2)) (sourceCount 0 (subHost hB σ lo hi E) w)
  have hsq : 0 < Real.sqrt ((sourceCount 0 (subHost hB σ lo hi E) w : ℝ) + 1) :=
    Real.sqrt_pos.mpr (by positivity)
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hh : 0 ≤ h := le_trans (by positivity) hdec
  calc D ≤ 2 ^ 34 * X / Real.sqrt ((sourceCount 0 (subHost hB σ lo hi E) w : ℝ) + 1) :=
        (le_div_iff₀ hsq).mpr hD
    _ = 2 ^ 34 * X * (1 / Real.sqrt ((sourceCount 0 (subHost hB σ lo hi E) w : ℝ) + 1)) := by
        ring
    _ ≤ 2 ^ 34 * X * h := mul_le_mul_of_nonneg_left hdec (by positivity)
    _ ≤ 2 ^ 36 * g * X * h := by
        have : 0 ≤ X * h := mul_nonneg hX hh
        nlinarith

/-- **The level-zero source sampler** (`ja:search`, the sampler of `ja:level-one`): the sampler
`zprep` with constant `2^37`, no logarithm, centrality fraction `1/8` and cutoff `m₁ = 4`. -/
theorem levelZeroSampler : Nonempty (SourceSampler k 0 0 (1 / 2)) := by
  refine ⟨{ C := 2 ^ 37
            c := 0
            d := 0
            ε := 1 / 8
            m₁ := 4
            C_nonneg := by positivity
            ε_pos := by norm_num
            prep := fun N B hB σ lo hi E _ _ _ _ => zprep hB σ lo hi E
            useful_pos := fun N B hB σ lo hi E _ hhi hE hne w =>
              lt_of_lt_of_le (by norm_num) (zuseful_ge hB σ E hhi hE hne w)
            first := ?_
            second := ?_ }⟩
  · intro N B hB σ lo hi E _ hhi hE hne w
    refine (zcharge_decay hB σ E hhi hE hne w).trans ?_
    have hB1 : 1 ≤ (B : ℝ) ^ beta 0 :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ B from hB)) (by rw [beta_zero]; norm_num)
    have hg := eventMass_nonneg (zprep hB σ lo hi E).P ((zprep hB σ lo hi E).useful (1 / 8) 4) w
    have hh : 0 ≤ decay 0 (gamma 0 (1 / 2)) (sourceCount 0 (subHost hB σ lo hi E) w) :=
      le_trans (by positivity) (decay_ge _)
    have hX := Real.sqrt_nonneg
      ((pieceBase hB σ lo hi).card + sourceVolume 1 (subHost hB σ lo hi E) w)
    rw [pow_zero, mul_one]
    have h0 := mul_nonneg (mul_nonneg hg hX) hh
    nlinarith
  · intro N B hB σ lo hi E _ hhi hE hne w _
    refine (zcharge_decay hB σ E hhi hE hne w).trans ?_
    have hg := eventMass_nonneg (zprep hB σ lo hi E).P ((zprep hB σ lo hi E).useful (1 / 8) 4) w
    have hh : 0 ≤ decay 0 (gamma 0 (1 / 2)) (sourceCount 0 (subHost hB σ lo hi E) w) :=
      le_trans (by positivity) (decay_ge _)
    -- `κ + U_1 ≤ 4 B κ`: `U_1 ≤ hi - lo < B (κ + 2) ≤ 3 B κ`
    have hκ : (1 : ℝ) ≤ (pieceBase hB σ lo hi).card := by exact_mod_cast hne.card_pos
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
    have hU : sourceVolume 1 (subHost hB σ lo hi E) w ≤ 3 * B * (pieceBase hB σ lo hi).card := by
      have h1 := jonesVolume_le w 1 lo hi E
      have h2 := length_lt_pieceBase hB σ (lo := lo) hhi
      have h3 : jonesVolume w 1 lo hi E ≤ B * ((pieceBase hB σ lo hi).card + 2) := by omega
      have h4 : (jonesVolume w 1 lo hi E : ℝ) ≤ B * ((pieceBase hB σ lo hi).card + 2) := by
        exact_mod_cast h3
      change (jonesVolume w 1 lo hi E : ℝ) ≤ _
      nlinarith
    have hroot : Real.sqrt ((pieceBase hB σ lo hi).card + sourceVolume 1 (subHost hB σ lo hi E) w)
        ≤ 2 * Real.sqrt (B * (pieceBase hB σ lo hi).card) := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul
        (by norm_num)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    rw [pow_zero, one_mul]
    have h0 := mul_nonneg hg hh
    have hX := Real.sqrt_nonneg
      ((pieceBase hB σ lo hi).card + sourceVolume 1 (subHost hB σ lo hi E) w)
    nlinarith

/-- The level duals of `𝓘_0`: there is no level `1 ≤ q ≤ 0`. -/
private noncomputable def nodeDualsZero : NodeDuals k 0 where
  θ := 0
  δ := 1 / 2
  C := 1
  c := 0
  θ_nonneg := le_rfl
  θ_lt := by norm_num
  δ_pos := by norm_num
  C_pos := one_pos
  dual q hq1 hq0 := absurd (hq1.trans hq0) (by norm_num)
  neg q hq1 hq0 := absurd (hq1.trans hq0) (by norm_num)
  pos q hq1 hq0 := absurd (hq1.trans hq0) (by norm_num)

/-- **The level duals of `𝓘_1`** (`ja:level-one`), with `θ_1 = 1/4` and `δ_1 = 1/8`: the lifting
at source level zero (`nonempty_nodeDuals_succ` from the vacuous level duals of `𝓘_0`) applied to
the level-zero sampler. -/
theorem nodeDuals_levelOne : ∃ D : NodeDuals k 1, D.θ = 1 / 4 ∧ D.δ = 1 / 8 := by
  obtain ⟨Sm⟩ := levelZeroSampler (k := k)
  obtain ⟨D, hθ, hδ⟩ := nonempty_nodeDuals_succ (nodeDualsZero (k := k)) Sm
  refine ⟨D, ?_, ?_⟩
  · rw [hθ]
    exact beta_zero
  · rw [hδ]
    change gamma 0 (1 / 2) / 2 = 1 / 8
    rw [gamma_zero]
    norm_num

/-- **The level-`0` step** (`ja:initial-quotient`): total duals of cost `A √n` for level-`0` rank
loss, on `k + 2 ≥ 4` strands. -/
theorem levelZeroStep (hk : 2 + k % 2 ≤ k) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, HasDual (levelLoss k 0 n) (A * Real.sqrt n) :=
  levelZero_of_levelDual nodeDuals_levelOne.choose hk

/-- **The rank-loss input** of `J_{k+2}`. -/
theorem rankLossInput : RankLossInput k :=
  rankLossInput_of_levelDual fun _ => ⟨nodeDuals_levelOne.choose⟩

/-- **The first nontrivial rank quotient** (`ja:initial-quotient`): product families of `R_0` and
`R_1 = J_{k+2} / I_{k-2}` with root cost, on `k + 2 ≥ 4` strands. -/
theorem initialQuotient (hk : 2 + k % 2 ≤ k) : Nonempty (Ladder k 1) :=
  nonempty_ladder rankLossInput (by omega)

end MonoidProduct.Jones.LevelOne

namespace MonoidProduct.BlockTriangular

open MonoidProduct.Jones

/-- **The square-root family of every Jones monoid** on its hook–identity alphabet. -/
theorem jonesSqrtBound : JonesSqrtBound :=
  RankLadder.jonesSqrtBound_of_jonesRankLoss fun _ => LevelOne.rankLossInput

/-- **The block triangular theorem** for every configuration. -/
theorem productSqrtBound (cfg : BlockConfig) : ProductSqrtBound cfg :=
  productSqrtBound_of_jonesSqrtBound jonesSqrtBound cfg

/-- **Square-root families for every finite aperiodic monoid** (`cor:aperiodic`). -/
theorem hasRootFamily (M : Type) [Monoid M] [Finite M] [IsAperiodicMonoid M] :
    HasRootFamily M :=
  hasRootFamily_of_jonesSqrtBound jonesSqrtBound M

end MonoidProduct.BlockTriangular
