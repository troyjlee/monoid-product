/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.SourceDetector

/-!
# Regression checks for the threshold detectors

* The one-bit existence problem has an exact one-coordinate dual of load one (`bitDual`,
  `bitDual_load`), every input satisfies its promise at threshold one with allowance zero
  (`bit_promise`), and it yields a native detector of budget at most `65536` with error
  `1/16` (`bit_detector`).
* Thinning a valid node at block size one keeps all of its sources (`thin_one_sources`).
-/

namespace MonoidProduct.Jones.SamplerDetectorChecks

open QuantumQueryComplexity MonoidProduct.Jones.ThresholdDetector
open MonoidProduct.Jones.SourceDetector MonoidProduct.Jones.Continuation
open MonoidProduct.FixedHeight.CarrierThinning

/-- The one-bit source count: one source exactly when the bit is `true`. -/
def bitCount (x : Fin 1 → Bool) : ℕ := if x 0 then 1 else 0

/-- The exact dual of the one-bit existence problem: one unit vector at the only coordinate. -/
def bitDual : SourceDual bitCount where
  dim := Unit
  vec _ _ _ := 1
  feasible := by
    intro x y hx hy
    have hx0 : x 0 = true := by
      unfold bitCount at hx
      cases h : x 0 <;> simp_all
    have hy0 : y 0 = false := by
      unfold bitCount at hy
      cases h : y 0 <;> simp_all
    simp [filteredSum, hx0, hy0]

theorem bitDual_load (x : Fin 1 → Bool) : bitDual.load x = 1 := by
  change ∑ _ : Fin 1, ∑ _ : Unit, (1 : ℝ) * 1 = 1
  simp

theorem bit_promise (x : Fin 1 → Bool) : Promise bitCount (fun _ => 0) 1 0 x := by
  unfold Promise bitCount
  cases x 0 <;> simp

theorem bit_detector : ∃ T : OTrial (Fin 1) Bool Unit, (T.q : ℝ) ≤ 65536 ∧
    (∀ x, 1 ≤ bitCount x → T.pr x none ≤ 1 / 16) ∧
    (∀ x, bitCount x = 0 → T.pr x (some ()) ≤ 1 / 16) := by
  obtain ⟨T, hq, hpos, hneg⟩ := exists_promiseTrial bitDual (fun _ => 0) (R := 1) one_pos
    (W := 0) (P := 1) (N := 1) one_pos one_pos (fun x _ => (bitDual_load x).le)
    (fun x _ _ => (bitDual_load x).le) 2
  refine ⟨T, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · calc (T.q : ℝ) ≤ 16384 * ((2 : ℕ) : ℝ) * (1 + Real.sqrt (1 * 1)) := hq
      _ = 65536 := by norm_num
  · calc T.pr x none ≤ (1 / 4 : ℝ) ^ 2 := hpos x hx
      _ = 1 / 16 := by norm_num
  · calc T.pr x (some ()) ≤ (1 / 4 : ℝ) ^ 2 := hneg x hx le_rfl
      _ = 1 / 16 := by norm_num

theorem thin_one_sources {k N : ℕ} (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (x : Node)
    (hx : x.Valid) (σ : Mask x.base 1) :
    (thin x Nat.one_pos σ).sources w t = x.sources w t := by
  rw [thin_sources]
  exact MonoidProduct.Jones.ScaleEstimation.selectedSources_one x.base _
    (sources_start_mem w t x hx) σ

end MonoidProduct.Jones.SamplerDetectorChecks
