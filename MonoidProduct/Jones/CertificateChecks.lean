/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.CertificateInduction
import MonoidProduct.Jones.DetectorChecks

/-!
# Regression checks for the exact-certificate induction

The one-bit existence problem is a single terminal node. Its two labels are YES and NO, each
valid exactly on its own inputs, and its preparation vector is one unit vector.

* The assembled dual has load exactly one (`bit_assemble_load`).
* The induction with `ρ = ε = 1/2`, `Φ = Φ' = C = 1`, `A = 5`, `B = B' = 3`, `A' = 9` gives one
  exact dual with negative load at most `2` and positive load at most `6` (`bit_certificate`).
-/

namespace MonoidProduct.Jones.CertificateChecks

open QuantumQueryComplexity MonoidProduct.Infix.QueryGram MonoidProduct.Jones.ThresholdDetector
open MonoidProduct.Jones.CertificateAssembly MonoidProduct.Jones.CertificateInduction
open MonoidProduct.Jones.SamplerDetectorChecks

private theorem bitCount_pos {x : Fin 1 → Bool} (hx : 0 < bitCount x) : x 0 = true := by
  unfold bitCount at hx
  cases h : x 0 <;> simp_all

private theorem bitCount_zero {x : Fin 1 → Bool} (hx : bitCount x = 0) : x 0 = false := by
  unfold bitCount at hx
  cases h : x 0 <;> simp_all

/-- The one-bit system: a single node, no children, one possible target, no sources. -/
def bitSystem : System (Fin 1) Bool Unit where
  r _ := bitCount
  s _ _ := 0
  U _ _ := 0
  K _ := 1
  rel _ _ := False
  K_pos _ := one_pos
  U_nonneg _ _ := le_rfl
  r_le _ x := by
    unfold bitCount
    split <;> norm_num

/-- The one-bit terminal node. -/
noncomputable def bitNode : Node bitSystem (1 / 2) (1 / 2) 1 1 1 () where
  H := Unit
  pvec _ _ _ := 1
  O := Bool
  L _ := Unit
  σ x b _ := if x 0 = b then 1 else 0
  kids _ := ∅
  prep := by
    intro x y hx hy
    have hx0 := bitCount_pos hx
    have hy0 := bitCount_zero hy
    simp [filteredSum, dot, hx0, hy0]
  term := by
    intro p _ x y hx hy
    have hx0 := bitCount_pos hx
    have hy0 := bitCount_zero hy
    cases p
    · left
      funext
      simp [hx0]
    · right
      funext
      simp [hy0]
  useful _ _ := true
  norm := by
    intro x
    cases x 0 <;> simp [dot]
  cons_pos := by
    intro _ _ _ _ h
    exact absurd h Finset.not_nonempty_empty
  cons_neg := by
    intro _ _ _ _ _ h
    exact absurd h (Finset.notMem_empty _)
  dec := by
    intro _ _ h
    exact absurd h (Finset.notMem_empty _)
  mass := by
    intro _
    simp [bitSystem]
  vol := by
    intro _ _ _
    simp [bitSystem]
  src := by
    intro _ _ _ _ h
    exact absurd h (Finset.notMem_empty _)
  central := by
    intro _ _ _ _ _ h
    exact absurd h (Finset.notMem_empty _)
  pay_neg := by
    intro x _
    cases x 0 <;> simp [bitSystem, dot]
  pay_pos := by
    intro x _
    cases x 0 <;> simp [bitSystem, dot]

theorem bit_assemble_load (x : Fin 1 → Bool) :
    (assemble bitNode.toStep bitSystem.r (fun _ _ h => absurd h (Finset.notMem_empty _))
      (fun _ => 1) (fun _ _ h => absurd h (Finset.notMem_empty _)) bitNode.cons_pos
      bitNode.cons_neg).load x = 1 := by
  rw [assemble_load, Finset.sum_eq_zero, add_zero]
  · simp [Step.pload, bitNode]
    rfl
  · intro p _
    rw [Finset.sum_eq_zero fun μ _ => absurd μ.2 (Finset.notMem_empty _), mul_zero]

theorem bit_certificate : ∃ F : SourceDual bitCount,
    (∀ x, bitCount x = 0 → F.load x ≤ 2) ∧ (∀ x, 0 < bitCount x → F.load x ≤ 6) := by
  have h2 : ((1 : ℝ) / 2) ^ (-((1 : ℝ) / 2)) = Real.sqrt 2 := by
    rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv,
      Real.sqrt_eq_rpow, one_div]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hlo : 4 / 3 ≤ Real.sqrt 2 := by nlinarith
  have hhi : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  obtain ⟨F, hneg, hpos⟩ := exists_certificate bitSystem
    ⟨fun a => ⟨a, fun _ h => (h : False).elim⟩⟩
    (ρ := 1 / 2) (ε := 1 / 2) (Φ := 1) (Φ' := 1) (C := 1) (A := 5) (B := 3) (A' := 9) (B' := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one zero_le_one
    (by norm_num) (by norm_num) (by rw [h2]; linarith) (by rw [h2]; linarith)
    (by rw [h2]; linarith) (by rw [h2]; linarith) (fun _ => bitNode) ()
  refine ⟨F, fun x hx => ?_, fun x hx => ?_⟩
  · have := hneg x hx
    norm_num [bitSystem] at this
    exact this
  · have := hpos x hx
    have h1 : bitCount x = 1 := by simp [bitCount, bitCount_pos hx]
    norm_num [bitSystem, h1] at this
    exact this

end MonoidProduct.Jones.CertificateChecks
