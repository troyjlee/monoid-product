/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.LiftNodes

/-!
# Lifting the eligible-event dual (`jl:lifting`, `jl:exponents`)

`square-root-products-and-optimization.tex`, Proposition `jl:lifting`: assume `𝓘_t`; the
eligible-event part of `𝓘_{t+1}` holds with
`θ_{t+1} = 1/4 + θ_t/2` and `δ_{t+1} = (1/2) min(1/4 - θ_t/2, δ_t/2)` (`jl:recurrence`), one exact
physical dual on every public base and eligible subset.  Here the hosts are those of `NodeDuals`
(the sub-hosts of the thinned dense hosts), and Lemma `js:sampler` enters through its conclusion
`SourceSampler k t θ δ` on these hosts.

* `exists_liftedDual`: from the sampler, one constant `A` and, on every host and eligible subset,
  one exact dual for `r_{t+1} > 0` with loads
  `A B^{θ_{t+1}} (1 + log(B + 2))^c √(k + U_{t+1})` when `r_{t+1} = 0` and
  `A (1 + log(B + 2))^c √(B k) / r_{t+1}^{δ_{t+1}}` when `r_{t+1} > 0`.
  Proof, as in the manuscript: on the thinned dense host the weighted continuation is the system
  `system` of `LiftNodes`; every node is a certificate node by `exists_node`, the payments coming
  from the two sampler bounds with `k ≤ 2^{t+1} K` on the weighted promise
  (`Node.mass_comparison`) and `h(s) ≤ M (s+1)^{-γ/2}` (`decay_le`, the logarithm absorbed into
  half the saving), so `ε = γ/2`; the constants come from `certificate_constants`, and
  `exists_rootDual` gives the dual at the depth-zero root, where `K = k`.  An empty base has a
  constant-false target predicate and the zero dual.  This holds at every source level `t`,
  `t = 0` included (sources the eligible active letters, `LevelOne`): a valid nontarget pair or
  END naming no child has only empty-base children, so it is a terminal with no target
  (`term_sign`).
* `nonempty_nodeDuals_succ`: `NodeDuals k t` and the sampler give `NodeDuals k (t+1)`, whose
  exponents are `θ_{t+1} = 1/4 + θ_t/2` and `δ_{t+1} = γ_t / 2` (`jl:recurrence`).
* `exponents_explicit` (`jl:exponents`): `θ_t = 1/2 - 2^{-t}` and `δ_t = 2^{1-2t}` satisfy the
  recurrence for `t ≥ 1` (with `θ_1 = 0`, `δ_1 = 1/2`).
* `nodeDuals_of_samplers`, `rankLossInput_of_samplers`, `jonesSqrtBound_of_samplers`: by induction
  on the level (the paired induction of `jt:jones`), the level duals at every level whose
  successor rank is admissible (the levels the rank-loss input needs) follow from `NodeDuals k 1`
  and the samplers, and with the level-`0` step they give the rank-loss input and
  `JonesSqrtBound`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.Lifting

open Finset QuantumQueryComplexity MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.Infix.CappedQueryStopped
open Continuation SourceDetector ThresholdDetector SamplerBudget DenseHost EligibleFinding
open SamplerPurification CertificateInduction RecordRecovery RankLadder
open scoped BigOperators

variable {k : ℕ}

/-! ### Real estimates -/

/-- The logarithm in `h` is absorbed into half the saving: `h(s) ≤ M (s + 1)^{-γ/2}`. -/
theorem decay_le (d : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℕ, decay d γ s ≤ M * ((s : ℝ) + 1) ^ (-(γ / 2)) := by
  obtain ⟨M, hM, hb⟩ := ellog_pow_le_rpow (half_pos hγ) d
  refine ⟨M, hM, fun s => ?_⟩
  have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hs0 : (0 : ℝ) < (s : ℝ) + 1 := by linarith
  have hlog : ellog s ^ d ≤ ellog ((s : ℝ) + 1) ^ d :=
    pow_le_pow_left₀ (by linarith [one_le_ellog (Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
      (ellog_mono (Nat.cast_nonneg s) (by linarith)) d
  unfold decay
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hs0 γ)]
  calc ellog s ^ d ≤ M * ((s : ℝ) + 1) ^ (γ / 2) := hlog.trans (hb _ hs1)
    _ = M * ((s : ℝ) + 1) ^ (-(γ / 2)) * ((s : ℝ) + 1) ^ γ := by
      rw [mul_assoc, ← Real.rpow_add hs0]
      congr 2
      ring

/-- `√(k + U) ≤ √(2^w) √(K + U)` when `k ≤ 2^w K` and `U ≥ 0`. -/
theorem sqrt_card_add_le {kk K U : ℝ} (w : ℕ) (hk : kk ≤ 2 ^ w * K) (hU : 0 ≤ U) :
    Real.sqrt (kk + U) ≤ Real.sqrt (2 ^ w) * Real.sqrt (K + U) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have h1 : (1 : ℝ) ≤ 2 ^ w := one_le_pow₀ (by norm_num)
  nlinarith

/-- At depth zero the public mass is the number of base addresses. -/
theorem mass_subHost {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ)
    (E : Finset ℕ) : (subHost hB σ lo hi E).mass = (pieceBase hB σ lo hi).card := by
  change ∑ z ∈ pieceBase hB σ lo hi, Jones.weight 0 = _
  simp [Jones.weight]

/-! ### The constants -/

/-- The centrality constant `ρ = max (1 - ε/2, m₁/(m₁+1), 1/2)` of the sampler. -/
noncomputable def SourceSampler.rho {t : ℕ} {θ δ : ℝ} (Sm : SourceSampler k t θ δ) : ℝ :=
  max (max (1 - Sm.ε / 2) ((Sm.m₁ : ℝ) / (Sm.m₁ + 1))) (1 / 2)

theorem SourceSampler.rho_pos {t : ℕ} {θ δ : ℝ} (Sm : SourceSampler k t θ δ) : 0 < Sm.rho :=
  lt_max_of_lt_right (by norm_num)

theorem SourceSampler.rho_lt_one {t : ℕ} {θ δ : ℝ} (Sm : SourceSampler k t θ δ) : Sm.rho < 1 := by
  refine max_lt (max_lt (by linarith [Sm.ε_pos]) ?_) (by norm_num)
  rw [div_lt_one (by positivity)]
  linarith

/-- `γ > 0`. -/
theorem gamma_pos {θ δ : ℝ} (hθ : θ < 1 / 2) (hδ : 0 < δ) : 0 < gamma θ δ :=
  lt_min (by unfold alpha; linarith) (by linarith)

/-- `γ ≤ 1/4 - θ/2`, `γ ≤ δ/2`. -/
theorem gamma_le {θ δ : ℝ} : gamma θ δ ≤ 1 / 4 - θ / 2 ∧ gamma θ δ ≤ δ / 2 :=
  ⟨min_le_left _ _, min_le_right _ _⟩

/-! ### The nodes -/

/-- **Every continuation node is a certificate node**, with `ε = γ/2`, `Φ = B^β (1+log(B+2))^c`,
`Φ' = (1 + log(B + 2))^c √B` and payment constant `C M √(2^{t+1})`. -/
theorem exists_nodes {t : ℕ} {θ δ : ℝ} (Sm : SourceSampler k t θ δ) {M : ℝ}
    (hM : ∀ s : ℕ, decay Sm.d (gamma θ δ) s ≤ M * ((s : ℝ) + 1) ^ (-(gamma θ δ / 2)))
    {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (ν : LNode hB σ) :
    Nonempty (CertificateInduction.Node (system (k := k) hB σ t) Sm.rho (gamma θ δ / 2)
      ((B : ℝ) ^ beta θ * ellog B ^ Sm.c) (ellog B ^ Sm.c * Real.sqrt B)
      (Sm.C * M * Real.sqrt (2 ^ (t + 1))) ν) := by
  have hE : ν.node.eligible ⊆ pieceBase hB σ ν.node.lo ν.node.hi := ν.base_eq ▸ ν.elig
  have hne : (pieceBase hB σ ν.node.lo ν.node.hi).Nonempty := ν.base_eq ▸ ν.base_ne
  set T := Sm.prep N B hB σ ν.node.lo ν.node.hi ν.node.eligible ν.lo_le ν.hi_le hE hne with hT
  have hcard : ((pieceBase hB σ ν.node.lo ν.node.hi).card : ℝ) = ν.node.base.card := by
    rw [ν.base_eq]
  have hC := Sm.C_nonneg
  have hBr : (0 : ℝ) ≤ (B : ℝ) ^ beta θ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hl : (0 : ℝ) ≤ ellog B ^ Sm.c :=
    pow_nonneg (by linarith [one_le_ellog (Nat.cast_nonneg B : (0 : ℝ) ≤ B)]) _
  have hdec0 : ∀ s : ℕ, 0 ≤ decay Sm.d (gamma θ δ) s := fun s => by
    unfold decay
    have : (0 : ℝ) ≤ ellog s := by linarith [one_le_ellog (Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
    positivity
  have hsq := Real.sqrt_nonneg ((2 : ℝ) ^ (t + 1))
  refine exists_node ν ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _)) T
    (Sm.useful_pos N B hB σ ν.node.lo ν.node.hi ν.node.eligible ν.lo_le ν.hi_le hE hne) ?_ ?_
  · intro w hA _
    have hg := eventMass_nonneg T.P (T.useful Sm.ε Sm.m₁) w
    have hfirst := Sm.first N B hB σ ν.node.lo ν.node.hi ν.node.eligible ν.lo_le ν.hi_le hE hne w
    rw [hcard] at hfirst
    have hk := (Node.mass_comparison hA).2
    have hroot := sqrt_card_add_le (t + 1) hk (U := (ν.node.outVolume w (t + 1) : ℝ))
      (Nat.cast_nonneg _)
    have hd := hM ((ν.node.sources w t).card)
    refine hfirst.trans ?_
    change Sm.C * eventMass T.P (T.useful Sm.ε Sm.m₁) w *
        ((B : ℝ) ^ beta θ * ellog B ^ Sm.c *
          Real.sqrt (ν.node.base.card + (ν.node.outVolume w (t + 1) : ℝ))) *
        decay Sm.d (gamma θ δ) ((ν.node.sources w t).card) ≤ _
    calc Sm.C * eventMass T.P (T.useful Sm.ε Sm.m₁) w *
          ((B : ℝ) ^ beta θ * ellog B ^ Sm.c *
            Real.sqrt (ν.node.base.card + (ν.node.outVolume w (t + 1) : ℝ))) *
          decay Sm.d (gamma θ δ) ((ν.node.sources w t).card)
        ≤ Sm.C * eventMass T.P (T.useful Sm.ε Sm.m₁) w *
          ((B : ℝ) ^ beta θ * ellog B ^ Sm.c *
            (Real.sqrt (2 ^ (t + 1)) *
              Real.sqrt (ν.node.mass + (ν.node.outVolume w (t + 1) : ℝ)))) *
          (M * (((ν.node.sources w t).card : ℝ) + 1) ^ (-(gamma θ δ / 2))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroot
            (mul_nonneg hBr hl)) (mul_nonneg hC hg)) hd (hdec0 _) ?_
          exact mul_nonneg (mul_nonneg hC hg) (mul_nonneg (mul_nonneg hBr hl)
            (mul_nonneg hsq (Real.sqrt_nonneg _)))
      _ = Sm.C * M * Real.sqrt (2 ^ (t + 1)) * eventMass T.P (T.useful Sm.ε Sm.m₁) w *
          ((B : ℝ) ^ beta θ * ellog B ^ Sm.c *
            Real.sqrt (ν.node.mass + (ν.node.outVolume w (t + 1) : ℝ))) *
          (((ν.node.sources w t).card : ℝ) + 1) ^ (-(gamma θ δ / 2)) := by ring
  · intro w hA hr
    have hg := eventMass_nonneg T.P (T.useful Sm.ε Sm.m₁) w
    have hs1 : 1 ≤ (ν.node.sources w t).card := sources_pos_of_targets_pos hr
    have hsecond := Sm.second N B hB σ ν.node.lo ν.node.hi ν.node.eligible ν.lo_le ν.hi_le hE
      hne w hs1
    rw [hcard] at hsecond
    have hk := (Node.mass_comparison hA).2
    have hroot : Real.sqrt (B * ν.node.base.card) ≤
        Real.sqrt B * (Real.sqrt (2 ^ (t + 1)) * Real.sqrt ν.node.mass) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _))
    have hd := hM ((ν.node.sources w t).card)
    refine hsecond.trans ?_
    change Sm.C * eventMass T.P (T.useful Sm.ε Sm.m₁) w *
        (ellog B ^ Sm.c * Real.sqrt (B * ν.node.base.card)) *
        decay Sm.d (gamma θ δ) ((ν.node.sources w t).card) ≤ _
    calc Sm.C * eventMass T.P (T.useful Sm.ε Sm.m₁) w *
          (ellog B ^ Sm.c * Real.sqrt (B * ν.node.base.card)) *
          decay Sm.d (gamma θ δ) ((ν.node.sources w t).card)
        ≤ Sm.C * eventMass T.P (T.useful Sm.ε Sm.m₁) w *
          (ellog B ^ Sm.c * (Real.sqrt B * (Real.sqrt (2 ^ (t + 1)) * Real.sqrt ν.node.mass))) *
          (M * (((ν.node.sources w t).card : ℝ) + 1) ^ (-(gamma θ δ / 2))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroot hl)
            (mul_nonneg hC hg)) hd (hdec0 _) ?_
          exact mul_nonneg (mul_nonneg hC hg) (mul_nonneg hl (mul_nonneg
            (Real.sqrt_nonneg _) (mul_nonneg hsq (Real.sqrt_nonneg _))))
      _ = Sm.C * M * Real.sqrt (2 ^ (t + 1)) * eventMass T.P (T.useful Sm.ε Sm.m₁) w *
          (ellog B ^ Sm.c * Real.sqrt B * Real.sqrt ν.node.mass) *
          (((ν.node.sources w t).card : ℝ) + 1) ^ (-(gamma θ δ / 2)) := by ring

/-! ### The lifted dual -/

/-- The zero dual of a host with an empty base. -/
private def emptyDual {t N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ)
    (E : Finset ℕ) (hE : E ⊆ pieceBase hB σ lo hi) (h : pieceBase hB σ lo hi = ∅) :
    SourceDual (sourceCount (k := k) (N := N) (t + 1) (subHost hB σ lo hi E)) where
  dim := Unit
  vec _ _ _ := 0
  feasible x _ hx _ := by
    exfalso
    have hE0 : (subHost hB σ lo hi E).eligible ⊆ (subHost hB σ lo hi E).base := hE
    have : (subHost hB σ lo hi E).sources x (t + 1) = ∅ := sources_eq_empty_of_base hE0 h
    unfold sourceCount at hx
    rw [this, card_empty] at hx
    exact lt_irrefl 0 hx

/-- **`jl:lifting`, the eligible-event part of `𝓘_{t+1}`**: from the source sampler at any level
`t`, one constant `A` and, on every host of `NodeDuals` and every eligible subset, one exact
dual for `r_{t+1} > 0` with loads `A B^{θ_{t+1}} (1 + log(B + 2))^c √(k + U_{t+1})` when
`r_{t+1} = 0` and `A (1 + log(B + 2))^c √(B k) / r_{t+1}^{δ_{t+1}}` when `r_{t+1} > 0`, where
`θ_{t+1} = 1/4 + θ/2` and `δ_{t+1} = γ/2 = (1/2) min(1/4 - θ/2, δ/2)`. -/
theorem exists_liftedDual {t : ℕ} {θ δ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2)
    (hδ : 0 < δ)
    (Sm : SourceSampler k t θ δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ)
      (E : Finset ℕ), lo ≤ hi → hi ≤ N - 1 → E ⊆ pieceBase hB σ lo hi →
      ∃ F : SourceDual (sourceCount (k := k) (N := N) (t + 1) (subHost hB σ lo hi E)),
        (∀ w, sourceCount (t + 1) (subHost hB σ lo hi E) w = 0 →
          F.load w ≤ A * (B : ℝ) ^ beta θ * ellog B ^ Sm.c *
            Real.sqrt ((pieceBase hB σ lo hi).card +
              sourceVolume (t + 1) (subHost hB σ lo hi E) w)) ∧
        (∀ w, 0 < sourceCount (t + 1) (subHost hB σ lo hi E) w →
          F.load w ≤ A * ellog B ^ Sm.c * Real.sqrt (B * (pieceBase hB σ lo hi).card) /
            (sourceCount (t + 1) (subHost hB σ lo hi E) w : ℝ) ^ (gamma θ δ / 2)) := by
  have hγ := gamma_pos hθ hδ
  have hε0 : 0 < gamma θ δ / 2 := half_pos hγ
  have hε1 : gamma θ δ / 2 < 1 := by
    have := (gamma_le (θ := θ) (δ := δ)).1
    linarith
  obtain ⟨M, hM0, hM⟩ := decay_le Sm.d hγ
  have hCp : 0 ≤ Sm.C * M * Real.sqrt (2 ^ (t + 1)) :=
    mul_nonneg (mul_nonneg Sm.C_nonneg hM0.le) (Real.sqrt_nonneg _)
  obtain ⟨A₀, B₀, A₁, hB₀, hBC, hA₀, hA₁⟩ :=
    certificate_constants Sm.rho_pos Sm.rho_lt_one hε0 hε1 hCp
  refine ⟨max (max A₀ A₁) 1, lt_max_of_lt_right one_pos, ?_⟩
  intro N B hB σ lo hi E hlh hhi hE
  have hA0 : A₀ ≤ max (max A₀ A₁) 1 := (le_max_left _ _).trans (le_max_left _ _)
  have hA1 : A₁ ≤ max (max A₀ A₁) 1 := (le_max_right _ _).trans (le_max_left _ _)
  have hl : (0 : ℝ) ≤ ellog B ^ Sm.c :=
    pow_nonneg (by linarith [one_le_ellog (Nat.cast_nonneg B : (0 : ℝ) ≤ B)]) _
  have hBr : (0 : ℝ) ≤ (B : ℝ) ^ beta θ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases hne : (pieceBase hB σ lo hi).Nonempty
  · let ν : LNode hB σ :=
      { node := subHost hB σ lo hi E, tag := false, base_eq := rfl, base_ne := hne,
        elig := hE, lo_le := hlh, hi_le := hhi }
    have nodes := fun μ => (exists_nodes Sm hM hB σ (k := k) μ).some
    obtain ⟨F, hneg, hpos⟩ := exists_rootDual (system (k := k) hB σ t) (system_wf t) Sm.rho_pos
      Sm.rho_lt_one hε0 hε1 (mul_nonneg hBr hl) (mul_nonneg hl (Real.sqrt_nonneg _)) hB₀ hB₀
      hBC hBC hA₀ hA₁ nodes ν (fun w => root_admissible w t lo hi _ E)
    have hK : (system (k := k) hB σ t).K ν = (pieceBase hB σ lo hi).card :=
      mass_subHost hB σ lo hi E
    refine ⟨⟨F.dim, F.vec, F.feasible⟩, fun w hw => ?_, fun w hw => ?_⟩
    · have h := hneg w hw
      rw [hK] at h
      refine h.trans ?_
      have hs : (0 : ℝ) ≤ Real.sqrt ((pieceBase hB σ lo hi).card +
          (system (k := k) hB σ t).U ν w) := Real.sqrt_nonneg _
      calc A₀ * ((B : ℝ) ^ beta θ * ellog B ^ Sm.c) *
            Real.sqrt ((pieceBase hB σ lo hi).card + (system (k := k) hB σ t).U ν w)
          ≤ max (max A₀ A₁) 1 * ((B : ℝ) ^ beta θ * ellog B ^ Sm.c) *
            Real.sqrt ((pieceBase hB σ lo hi).card + (system (k := k) hB σ t).U ν w) := by
            gcongr
        _ = _ := by
            change _ = max (max A₀ A₁) 1 * (B : ℝ) ^ beta θ * ellog B ^ Sm.c *
              Real.sqrt ((pieceBase hB σ lo hi).card + (system (k := k) hB σ t).U ν w)
            ring
    · have h := hpos w hw
      rw [hK] at h
      refine h.trans ?_
      have hr : (0 : ℝ) < ((system (k := k) hB σ t).r ν w : ℝ) ^ (gamma θ δ / 2) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hw) _
      rw [Real.sqrt_mul (Nat.cast_nonneg B)]
      change _ ≤ max (max A₀ A₁) 1 * ellog B ^ Sm.c *
        (Real.sqrt B * Real.sqrt (pieceBase hB σ lo hi).card) /
          ((system (k := k) hB σ t).r ν w : ℝ) ^ (gamma θ δ / 2)
      rw [div_le_div_iff_of_pos_right hr]
      have hs := Real.sqrt_nonneg (B : ℝ)
      have hs' := Real.sqrt_nonneg ((pieceBase hB σ lo hi).card : ℝ)
      calc A₁ * (ellog B ^ Sm.c * Real.sqrt B) * Real.sqrt (pieceBase hB σ lo hi).card
          ≤ max (max A₀ A₁) 1 * (ellog B ^ Sm.c * Real.sqrt B) *
            Real.sqrt (pieceBase hB σ lo hi).card := by gcongr
        _ = _ := by ring
  · have h0 : pieceBase hB σ lo hi = ∅ := not_nonempty_iff_eq_empty.mp hne
    refine ⟨emptyDual hB σ lo hi E hE h0, fun w _ => ?_, fun w hw => ?_⟩
    · have : (emptyDual (k := k) (t := t) hB σ lo hi E hE h0).load w = 0 := by
        simp [SourceDual.load, emptyDual]
      rw [this]
      positivity
    · exfalso
      have hE0 : (subHost hB σ lo hi E).eligible ⊆ (subHost hB σ lo hi E).base := hE
      have : (subHost hB σ lo hi E).sources w (t + 1) = ∅ := sources_eq_empty_of_base hE0 h0
      unfold sourceCount at hw
      rw [this, card_empty] at hw
      exact lt_irrefl 0 hw

/-! ### The level duals at the next level -/

/-- Raising the exponent: `B^θ ≤ B^{θ'}` for `θ ≤ θ'` and `B ≥ 1`. -/
private theorem rpow_le_of_le {B : ℕ} (hB : 0 < B) {θ θ' : ℝ} (h : θ ≤ θ') :
    (B : ℝ) ^ θ ≤ (B : ℝ) ^ θ' :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hB) h

/-- Raising the logarithm power: `ellog(B)^c ≤ ellog(B)^{c'}` for `c ≤ c'`. -/
private theorem ellog_pow_le_of_le (B : ℕ) {c c' : ℕ} (h : c ≤ c') :
    ellog B ^ c ≤ ellog B ^ c' :=
  pow_le_pow_right₀ (one_le_ellog (Nat.cast_nonneg B)) h

/-- Lowering the saving: `1/r^δ ≤ 1/r^{δ'}` for `δ' ≤ δ` and `r ≥ 1`. -/
private theorem div_rpow_le {X : ℝ} (hX : 0 ≤ X) {r : ℕ} (hr : 0 < r) {δ δ' : ℝ}
    (h : δ' ≤ δ) : X / (r : ℝ) ^ δ ≤ X / (r : ℝ) ^ δ' := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  exact div_le_div_of_nonneg_left hX (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_le_rpow_of_exponent_le hr1 h)

/-- **`NodeDuals` at the next level** (`jl:lifting`): the level duals of `𝓘_t` and the source
sampler at level `t` give the level duals of `𝓘_{t+1}`, with exponents
`θ_{t+1} = 1/4 + θ_t/2` and `δ_{t+1} = (1/2) min(1/4 - θ_t/2, δ_t/2)` (`jl:recurrence`). -/
theorem nonempty_nodeDuals_succ {t : ℕ} (D : NodeDuals k t)
    (Sm : SourceSampler k t D.θ D.δ) :
    ∃ D' : NodeDuals k (t + 1), D'.θ = beta D.θ ∧ D'.δ = gamma D.θ D.δ / 2 := by
  obtain ⟨A, hA, hF⟩ := exists_liftedDual D.θ_nonneg D.θ_lt D.δ_pos Sm
  choose F hFneg hFpos using hF
  have hγ := gamma_pos D.θ_lt D.δ_pos
  have hθθ : D.θ ≤ beta D.θ := by unfold beta; linarith [D.θ_lt]
  have hδδ : gamma D.θ D.δ / 2 ≤ D.δ := by
    have := (gamma_le (θ := D.θ) (δ := D.δ)).2
    linarith [D.δ_pos]
  have hCD : D.C ≤ max D.C A := le_max_left _ _
  have hCA : A ≤ max D.C A := le_max_right _ _
  have hcD : D.c ≤ max D.c Sm.c := le_max_left _ _
  have hcS : Sm.c ≤ max D.c Sm.c := le_max_right _ _
  refine ⟨{ θ := beta D.θ
            δ := gamma D.θ D.δ / 2
            C := max D.C A
            c := max D.c Sm.c
            θ_nonneg := by unfold beta; linarith [D.θ_nonneg]
            θ_lt := by unfold beta; linarith [D.θ_lt]
            δ_pos := half_pos hγ
            C_pos := lt_max_of_lt_right hA
            dual := fun q hq1 hqt N B hB σ lo hi E hlh hhi hE =>
              if h : q ≤ t then D.dual q hq1 h N B hB σ lo hi E hlh hhi hE
              else (show t + 1 = q by omega) ▸ F N B hB σ lo hi E hlh hhi hE
            neg := ?_
            pos := ?_ }, rfl, rfl⟩
  · intro q hq1 hqt N B hB σ lo hi E hlh hhi hE w hw
    have hl : ∀ c : ℕ, (0 : ℝ) ≤ ellog B ^ c := fun c =>
      pow_nonneg (by linarith [one_le_ellog (Nat.cast_nonneg B : (0 : ℝ) ≤ B)]) _
    have hl0 := hl D.c
    have hl1 := hl Sm.c
    have hS := Real.sqrt_nonneg ((pieceBase hB σ lo hi).card +
      sourceVolume q (subHost hB σ lo hi E) w)
    by_cases h : q ≤ t
    · simp only [dite_eq_left h]
      refine (D.neg q hq1 h N B hB σ lo hi E hlh hhi hE w hw).trans ?_
      have hBθ := rpow_le_of_le hB hθθ
      have hlc := ellog_pow_le_of_le B hcD
      have hBr : (0 : ℝ) ≤ (B : ℝ) ^ D.θ := Real.rpow_nonneg (Nat.cast_nonneg _) _
      gcongr
    · obtain rfl : q = t + 1 := by omega
      simp only [dite_eq_right h]
      refine (hFneg N B hB σ lo hi E hlh hhi hE w hw).trans ?_
      have hlc := ellog_pow_le_of_le B hcS
      gcongr
  · intro q hq1 hqt N B hB σ lo hi E hlh hhi hE w hw
    have hl : ∀ c : ℕ, (0 : ℝ) ≤ ellog B ^ c := fun c =>
      pow_nonneg (by linarith [one_le_ellog (Nat.cast_nonneg B : (0 : ℝ) ≤ B)]) _
    have hX : ∀ c : ℕ, ∀ C : ℝ, 0 ≤ C →
        (0 : ℝ) ≤ C * ellog B ^ c * Real.sqrt (B * (pieceBase hB σ lo hi).card) := fun c C hC =>
      mul_nonneg (mul_nonneg hC (hl c)) (Real.sqrt_nonneg _)
    have hl0 := hl D.c
    have hl1 := hl Sm.c
    by_cases h : q ≤ t
    · simp only [dite_eq_left h]
      refine (D.pos q hq1 h N B hB σ lo hi E hlh hhi hE w hw).trans ?_
      refine (div_rpow_le (hX _ _ D.C_pos.le) hw hδδ).trans ?_
      have hlc := ellog_pow_le_of_le B hcD
      have hr : (0 : ℝ) < (sourceCount q (subHost hB σ lo hi E) w : ℝ) ^ (gamma D.θ D.δ / 2) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hw) _
      gcongr
    · obtain rfl : q = t + 1 := by omega
      simp only [dite_eq_right h]
      refine (hFpos N B hB σ lo hi E hlh hhi hE w hw).trans ?_
      have hlc := ellog_pow_le_of_le B hcS
      have hr : (0 : ℝ) < (sourceCount (t + 1) (subHost hB σ lo hi E) w : ℝ) ^
          (gamma D.θ D.δ / 2) := Real.rpow_pos_of_pos (by exact_mod_cast hw) _
      gcongr

/-! ### The explicit exponent sequence -/

/-- **`jl:exponents`**: `θ_t = 1/2 - 2^{-t}` and `δ_t = 2^{1-2t} = 2 · 4^{-t}` satisfy the
recurrence `θ_{t+1} = 1/4 + θ_t/2`, `δ_{t+1} = (1/2) min(1/4 - θ_t/2, δ_t/2)` for `t ≥ 1`; at
`t = 1` they are `θ_1 = 0` and `δ_1 = 1/2`. -/
theorem exponents_explicit {t : ℕ} (ht : 1 ≤ t) :
    beta (1 / 2 - (1 / 2 : ℝ) ^ t) = 1 / 2 - (1 / 2 : ℝ) ^ (t + 1) ∧
      gamma (1 / 2 - (1 / 2 : ℝ) ^ t) (2 * (1 / 4 : ℝ) ^ t) / 2 = 2 * (1 / 4 : ℝ) ^ (t + 1) := by
  refine ⟨by unfold beta; rw [pow_succ]; ring, ?_⟩
  have hα : alpha (1 / 2 - (1 / 2 : ℝ) ^ t) = (1 / 2 : ℝ) ^ (t + 1) := by
    unfold alpha
    rw [pow_succ]
    ring
  have hle : 2 * (1 / 4 : ℝ) ^ t / 2 ≤ (1 / 2 : ℝ) ^ (t + 1) := by
    have h4 : (1 / 4 : ℝ) ^ t = (1 / 2 : ℝ) ^ (2 * t) := by
      rw [pow_mul]
      norm_num
    rw [h4]
    have : (1 / 2 : ℝ) ^ (2 * t) ≤ (1 / 2 : ℝ) ^ (t + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  unfold gamma
  rw [hα, min_eq_right hle, pow_succ]
  ring

/-- The first exponents: `θ_1 = 0` and `δ_1 = 1/2`. -/
theorem exponents_one : 1 / 2 - (1 / 2 : ℝ) ^ 1 = 0 ∧ 2 * (1 / 4 : ℝ) ^ 1 = 1 / 2 := by
  norm_num

/-! ### The induction over the levels -/

/-- A ladder restricts to every lower level. -/
noncomputable def ladderRestrict {q q' : ℕ} (L : Ladder k q) (h : q' ≤ q) : Ladder k q' where
  levelOK := by have := L.levelOK; omega
  coefficient := L.coefficient
  family t ht := L.family t (ht.trans h)
  coefficient_le t ht := L.coefficient_le t (ht.trans h)

/-- **The level duals at every level `RankLossInput` needs** from `NodeDuals k 1` and the source
samplers, by induction on the level (the paired induction of `jt:jones`): the levels `t ≥ 1` whose
successor rank is admissible (`2(t + 1) + k mod 2 ≤ k`).  At each such level below `t` the sampler
is supplied from the level duals of `𝓘_t` and the quotient families through `R_t`.  The duals at
the last admissible level itself follow by one more `nonempty_nodeDuals_succ`. -/
theorem nodeDuals_of_samplers
    (h1 : 2 * 2 + k % 2 ≤ k → Nonempty (Ladder k 1) → Nonempty (NodeDuals k 1))
    (hS : ∀ t : ℕ, 1 ≤ t → 2 * (t + 2) + k % 2 ≤ k → Nonempty (Ladder k t) →
      ∀ D : NodeDuals k t, Nonempty (SourceSampler k t D.θ D.δ)) :
    ∀ t : ℕ, 1 ≤ t → 2 * (t + 1) + k % 2 ≤ k → Nonempty (Ladder k t) →
      Nonempty (NodeDuals k t) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h1
  | succ t ht ih =>
    intro hk ⟨L⟩
    obtain ⟨D⟩ := ih (by omega) ⟨ladderRestrict L (Nat.le_succ t)⟩
    obtain ⟨Sm⟩ := hS t ht (by omega) ⟨ladderRestrict L (Nat.le_succ t)⟩ D
    obtain ⟨D', -⟩ := nonempty_nodeDuals_succ D Sm
    exact ⟨D'⟩

/-- **The rank-loss input** from the level-`0` step, `NodeDuals k 1` and the source samplers. -/
theorem rankLossInput_of_samplers
    (h0 : 2 + k % 2 ≤ k → Nonempty (Ladder k 0) →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, HasDual (levelLoss k 0 n) (A * Real.sqrt n))
    (h1 : 2 * 2 + k % 2 ≤ k → Nonempty (Ladder k 1) → Nonempty (NodeDuals k 1))
    (hS : ∀ t : ℕ, 1 ≤ t → 2 * (t + 2) + k % 2 ≤ k → Nonempty (Ladder k t) →
      ∀ D : NodeDuals k t, Nonempty (SourceSampler k t D.θ D.δ)) :
    RankLossInput k :=
  rankLossInput_of_nodeDuals h0 (nodeDuals_of_samplers h1 hS)

/-- **`JonesSqrtBound`** from the level-`0` step, `NodeDuals k 1` and the source samplers at every
strand count. -/
theorem jonesSqrtBound_of_samplers
    (h0 : ∀ k : ℕ, 2 + k % 2 ≤ k → Nonempty (Ladder k 0) →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, HasDual (levelLoss k 0 n) (A * Real.sqrt n))
    (h1 : ∀ k : ℕ, 2 * 2 + k % 2 ≤ k → Nonempty (Ladder k 1) → Nonempty (NodeDuals k 1))
    (hS : ∀ k t : ℕ, 1 ≤ t → 2 * (t + 2) + k % 2 ≤ k → Nonempty (Ladder k t) →
      ∀ D : NodeDuals k t, Nonempty (SourceSampler k t D.θ D.δ)) :
    BlockTriangular.JonesSqrtBound :=
  jonesSqrtBound_of_jonesRankLoss fun k => rankLossInput_of_samplers (h0 k) (h1 k) (hS k)

end MonoidProduct.Jones.Lifting
