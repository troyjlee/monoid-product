/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.ThresholdDetector
import MonoidProduct.Jones.Continuation

/-!
# Threshold detectors on Jones continuation nodes

A fresh public mask at block size `B` thins a continuation node: the selected carrier becomes
its base and eligibility is thinned to it, while the interval and depths stay (`thin`). The
thinned node's level-`t` sources are exactly the node's sources whose starts are selected
(`thin_sources`), and its outgoing volume averages to `U_t / B` (`thin_outVolume_average`).

`jonesStage` is the stage of `lem:sampler` for the actual Jones events: after each mask it runs
the cascade of the native dyadic detectors built from a supplied lower dual of the thinned node
(`ThresholdDetector.DyadicDetectors`). Its native procedure has a deterministic cap after every
mask (`jonesStage_native_cap`), and it obeys `eq:premature` and the late-YES bound on every word
(`jonesStage_prob_none_le`, `jonesStage_prob_some_le`).
-/

namespace MonoidProduct.Jones.SourceDetector

open Finset QuantumQueryComplexity MonoidProduct.M2 MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Jones.Continuation MonoidProduct.Jones.SourceIsolation
open MonoidProduct.Jones.ThresholdCascade MonoidProduct.Jones.ScaleEstimation
open MonoidProduct.Jones.ThresholdDetector
open scoped BigOperators

variable {k N : ℕ}

/-- A continuation node after a fresh public mask at block size `B`: the base becomes the
selected carrier and eligibility is thinned to it; the interval and depths are unchanged. -/
noncomputable def thin (x : Node) {B : ℕ} (hB : 0 < B) (σ : Mask x.base B) : Node :=
  { x with
    base := selectedCarrier x.base hB σ
    eligible := x.eligible ∩ selectedCarrier x.base hB σ }

/-- The thinned node's sources are exactly the node's sources with selected starts. -/
theorem thin_sources (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (x : Node) {B : ℕ}
    (hB : 0 < B) (σ : Mask x.base B) :
    (thin x hB σ).sources w t = selectedSources (x.sources w t) hB σ := by
  ext e
  simp only [Node.sources, selectedSources, eligibleSources, thin, Finset.mem_filter,
    Finset.mem_inter, and_assoc]

/-- Thinning preserves validity. -/
theorem thin_valid (x : Node) (hx : x.Valid) {B : ℕ} (hB : 0 < B) (σ : Mask x.base B) :
    (thin x hB σ).Valid := by
  obtain ⟨h1, h2, -⟩ := hx
  exact ⟨h1, fun z hz => h2 z (selectedCarrier_subset _ hB σ hz), Finset.inter_subset_right⟩

/-- The sources of a valid node start in its public base. -/
theorem sources_start_mem (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (x : Node)
    (hx : x.Valid) : ∀ e ∈ x.sources w t, e.start ∈ x.base := by
  intro e he
  exact hx.2.2 (Finset.mem_filter.mp he).2

/-- Distinct sources have distinct starts. -/
theorem sources_start_inj (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (x : Node) :
    ∀ e ∈ x.sources w t, ∀ f ∈ x.sources w t, e.start = f.start → e = f := by
  intro e he f hf
  exact (intervalEvents_strictlyOrdered w t x.lo x.hi).1 e (Finset.mem_filter.mp he).1 f
    (Finset.mem_filter.mp hf).1

/-- The thinned outgoing volume averages to `U / B` over the fresh masks. -/
theorem thin_outVolume_average (w : Fin N → Option (Fin (k + 1))) (u : ℕ) (x : Node)
    (hx : x.eligible ⊆ x.base) {B : ℕ} (hB : 0 < B) :
    stratifiedAverage (fun σ : Mask x.base B => ((thin x hB σ).outVolume w u : ℝ)) =
      (x.outVolume w u : ℝ) / B := by
  exact jonesVolume_average w hB u x.lo x.hi hx

/-- The number of level-`t` sources of a node, as a function of the word. -/
def sourceCount (t : ℕ) (x : Node) (w : Fin N → Option (Fin (k + 1))) : ℕ :=
  (x.sources w t).card

/-- The outgoing volume `U_t` of a node, as a function of the word. -/
def sourceVolume (t : ℕ) (x : Node) (w : Fin N → Option (Fin (k + 1))) : ℝ :=
  x.outVolume w t

/-- The Jones detector stage at level `t`, node `x` and block size `B`: after mask `σ`, the
cascade of the native dyadic detectors of the thinned node, on thresholds `2 ^ h`, `h < M`. -/
noncomputable def jonesStage (t : ℕ) (x : Node) {B : ℕ} (hB : 0 < B) (M : ℕ)
    {A₀ A₁ κ δ W : ℝ} {e a : ℕ}
    (D : (σ : Mask x.base B) → DyadicDetectors (sourceCount (k := k) (N := N) t (thin x hB σ))
      (sourceVolume t (thin x hB σ)) A₀ A₁ κ δ W e a) :
    Preparation (Fin N) (Option (Fin (k + 1))) (Option Unit) :=
  stage x.base hB M (fun σ h => Preparation.ofTrial ((D σ).trial h))

/-- After each mask, the Jones stage has exactly the outcome law of its native procedure. -/
theorem jonesStage_native_law (t : ℕ) (x : Node) {B : ℕ} (hB : 0 < B) (M : ℕ)
    {A₀ A₁ κ δ W : ℝ} {e a : ℕ}
    (D : (σ : Mask x.base B) → DyadicDetectors (sourceCount (k := k) (N := N) t (thin x hB σ))
      (sourceVolume t (thin x hB σ)) A₀ A₁ κ δ W e a)
    (w : Fin N → Option (Fin (k + 1))) (o : Option Unit) :
    (jonesStage t x hB M D).prob w o =
      stratifiedAverage (fun σ =>
        (nativeBranch x.base hB M (fun σ h => (D σ).trial h) σ).pr w o) := by
  exact stage_ofTrial_prob x.base hB M (fun σ h => (D σ).trial h) w o

/-- Deterministic cap: after every mask, every execution of the native procedure makes at most
`K / (1 - q) ^ 2` queries, `q = 2 ^ (-δ/2)`, when every threshold's balanced cost is at least
one. Sampling the mask makes no queries. -/
theorem jonesStage_native_cap (t : ℕ) (x : Node) {B : ℕ} (hB : 0 < B) (M : ℕ)
    {A₀ A₁ κ δ W : ℝ} {e a : ℕ}
    (D : (σ : Mask x.base B) → DyadicDetectors (sourceCount (k := k) (N := N) t (thin x hB σ))
      (sourceVolume t (thin x hB σ)) A₀ A₁ κ δ W e a)
    (hδ : 0 < δ) (hone : ∀ h < M, 1 ≤ A₁ / ((2 : ℝ) ^ h) ^ δ * (A₀ * Real.sqrt (κ + W)))
    (σ : Mask x.base B) :
    ((nativeBranch x.base hB M (fun σ h => (D σ).trial h) σ).q : ℝ) ≤
      detectorScale A₀ A₁ κ W e a / (1 - (2 : ℝ) ^ (-(δ / 2))) ^ 2 := by
  have hq0 : 0 ≤ (2 : ℝ) ^ (-(δ / 2)) := by positivity
  have hq1 : (2 : ℝ) ^ (-(δ / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hK : 0 ≤ detectorScale A₀ A₁ κ W e a := by
    unfold detectorScale
    positivity
  exact nativeBranch_cap x.base hB M _ hK hq0 hq1
    (fun σ h hh => (D σ).budget_geometric h (hone h hh)) σ

/-- `eq:premature` for the Jones stage: on every word with `1 ≤ s < 2 ^ M` level-`t` sources,
the stage answers NO with probability at most `exp (-μ / 8) + 4 ^ a (1/2) ^ e / μ ^ a`,
`μ = s / B`, with no volume promise. -/
theorem jonesStage_prob_none_le (t : ℕ) (x : Node) (hx : x.Valid) {B : ℕ} (hB : 0 < B)
    (M : ℕ) {A₀ A₁ κ δ W : ℝ} {e a : ℕ}
    (D : (σ : Mask x.base B) → DyadicDetectors (sourceCount (k := k) (N := N) t (thin x hB σ))
      (sourceVolume t (thin x hB σ)) A₀ A₁ κ δ W e a)
    (w : Fin N → Option (Fin (k + 1))) (hs : 0 < (x.sources w t).card)
    (hsM : (x.sources w t).card < 2 ^ M) :
    (jonesStage t x hB M D).prob w none ≤
      Real.exp (-((((x.sources w t).card : ℝ) / B) / 8)) +
        4 ^ a * (1 / 2 : ℝ) ^ e / (((x.sources w t).card : ℝ) / B) ^ a := by
  unfold jonesStage
  refine stage_prob_none_le x.base hB M _ w (x.sources w t) (sources_start_mem w t x hx)
    (sources_start_inj w t x) hs hsM (by positivity) a ?_
  intro σ h _ hcount
  rw [Preparation.ofTrial_prob]
  have hc : 2 ^ h ≤ sourceCount t (thin x hB σ) w := by
    rw [sourceCount, thin_sources]
    exact hcount
  have hpos := (D σ).positive h w hc
  rw [eligibleTargetError] at hpos
  push_cast at hpos
  exact hpos

/-- The late-YES bound for the Jones stage: with detector allowance `W > 0`, the stage answers
YES with probability at most `s / B + U_t / (B W) + 2 (1/2) ^ e`, for `a ≥ 1`. -/
theorem jonesStage_prob_some_le (t : ℕ) (x : Node) (hx : x.Valid) {B : ℕ} (hB : 0 < B)
    (M : ℕ) {A₀ A₁ κ δ W : ℝ} {e a : ℕ}
    (D : (σ : Mask x.base B) → DyadicDetectors (sourceCount (k := k) (N := N) t (thin x hB σ))
      (sourceVolume t (thin x hB σ)) A₀ A₁ κ δ W e a)
    (w : Fin N → Option (Fin (k + 1))) (ha : 1 ≤ a) (hW : 0 < W) :
    (jonesStage t x hB M D).prob w (some ()) ≤
      ((x.sources w t).card : ℝ) / B + (x.outVolume w t : ℝ) / (B * W) +
        2 * (1 / 2 : ℝ) ^ e := by
  unfold jonesStage
  refine stage_prob_some_le x.base hB M _ w (x.sources w t) (sources_start_mem w t x hx)
    (fun σ => ((thin x hB σ).outVolume w t : ℝ)) (fun σ => by positivity)
    (thin_outVolume_average w t x hx.2.2 hB).le hW (by positivity) ha ?_
  intro σ hσ hv h _
  rw [Preparation.ofTrial_prob]
  have hc : sourceCount t (thin x hB σ) w = 0 := by
    rw [sourceCount, thin_sources]
    exact hσ
  have hneg := (D σ).negative h w hc hv
  rw [eligibleTargetError] at hneg
  push_cast at hneg
  exact hneg

end MonoidProduct.Jones.SourceDetector
