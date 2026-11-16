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

The three-letter problem (`Fin 1 → Fin 3`, a target exactly at the letter `2`) has two nodes.
The root has every input; its labels are ZERO, a terminal valid at the letter `0`, and CONT,
valid elsewhere, continuing to one child. The child is a terminal node on the promise
`x 0 ≠ 0`, with YES at `2` and NO at `1`; off the promise no label is valid.

* The child's promise is proper and nonempty (`tri_child_promise`).
* `exists_rootDual` with `ρ = ε = 1/2`, `Φ = Φ' = 1`, `C = 2`, `A = 8`, `B = B' = 5`, `A' = 15`
  gives one exact dual on every input with negative load at most `8` and positive load at most
  `15` (`tri_root_dual`).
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
  dom _ _ := True
  K_pos _ := one_pos
  U_nonneg _ _ _ := le_rfl
  r_le _ x _ := by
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
    intro x y _ _ hx hy
    have hx0 := bitCount_pos hx
    have hy0 := bitCount_zero hy
    simp [filteredSum, dot, hx0, hy0]
  term := by
    intro p _ x y _ _ hx hy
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
    intro x _
    cases x 0 <;> simp [dot]
  cons_pos := by
    intro _ _ _ _ _ h
    exact absurd h Finset.not_nonempty_empty
  cons_neg := by
    intro _ _ _ _ _ _ h
    exact absurd h (Finset.notMem_empty _)
  dom_kids := by
    intro _ _ _ _ _ h
    exact absurd h (Finset.notMem_empty _)
  dec := by
    intro _ _ h
    exact absurd h (Finset.notMem_empty _)
  mass := by
    intro _
    simp [bitSystem]
  vol := by
    intro _ _ _ _
    simp [bitSystem]
  src := by
    intro _ _ _ _ _ h
    exact absurd h (Finset.notMem_empty _)
  central := by
    intro _ _ _ _ _ _ h
    exact absurd h (Finset.notMem_empty _)
  pay_neg := by
    intro x _ _
    cases x 0 <;> simp [bitSystem, dot]
  pay_pos := by
    intro x _ _
    cases x 0 <;> simp [bitSystem, dot]

theorem bit_assemble_load (x : Fin 1 → Bool) :
    (assemble bitNode.toStep bitSystem.r bitSystem.dom
      (fun _ _ h => absurd h (Finset.notMem_empty _)) (fun _ => 1)
      (fun _ _ h => absurd h (Finset.notMem_empty _)) bitNode.cons_pos bitNode.cons_neg
      (fun _ _ _ _ _ h => absurd h (Finset.notMem_empty _))).load x = 1 := by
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
  refine ⟨F.toSourceDual fun _ => trivial, fun x hx => ?_, fun x hx => ?_⟩
  · have := hneg x trivial hx
    norm_num [bitSystem] at this
    exact this
  · have := hpos x trivial hx
    have h1 : bitCount x = 1 := by simp [bitCount, bitCount_pos hx]
    norm_num [bitSystem, h1] at this
    exact this

/-- The target count of the three-letter problem: one target exactly when the letter is `2`. -/
def triCount (x : Fin 1 → Fin 3) : ℕ := if x 0 = 2 then 1 else 0

private theorem fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

private theorem triCount_pos {x : Fin 1 → Fin 3} (hx : 0 < triCount x) : x 0 = 2 := by
  unfold triCount at hx
  by_contra h
  simp [h] at hx

private theorem triCount_zero {x : Fin 1 → Fin 3} (hx : triCount x = 0) : x 0 ≠ 2 := by
  unfold triCount at hx
  intro h
  simp [h] at hx

private theorem triCount_le (x : Fin 1 → Fin 3) : triCount x ≤ 1 := by
  unfold triCount
  split <;> norm_num

/-- The three-letter system: the root `true` has every input and one source; its child `false`
has the proper promise `x 0 ≠ 0` and no sources. -/
def triSystem : System (Fin 1) (Fin 3) Bool where
  r _ := triCount
  s ν _ := if ν then 1 else 0
  U _ _ := 0
  K _ := 1
  rel μ ν := μ = false ∧ ν = true
  dom
    | true, _ => True
    | false, x => x 0 ≠ 0
  K_pos _ := one_pos
  U_nonneg _ _ _ := le_rfl
  r_le ν x _ := by
    have h : (triCount x : ℝ) ≤ 1 := by exact_mod_cast triCount_le x
    have h0 : (0 : ℝ) ≤ (if ν then 1 else 0 : ℕ) := Nat.cast_nonneg _
    change (triCount x : ℝ) ≤ ((if ν then 1 else 0 : ℕ) : ℝ) + 1
    linarith

private theorem tri_wf : WellFounded triSystem.rel := by
  have hf : Acc triSystem.rel false := ⟨_, fun _ h => absurd h.2 Bool.false_ne_true⟩
  refine ⟨fun ν => ?_⟩
  cases ν
  · exact hf
  · exact ⟨_, fun μ h => h.1 ▸ hf⟩

/-- `1/2 ≤ 2^{-1/2}`, which pays the root's preparation. -/
private theorem half_le_rpow : (1 / 2 : ℝ) ≤ ((1 : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 1 + 1 by norm_num)
    (show (-1 : ℝ) ≤ -(1 / 2) by norm_num)
  rw [Real.rpow_neg_one] at h
  linarith

/-- The child of the three-letter root: a terminal node on the promise `x 0 ≠ 0`, with YES valid
exactly at the letter `2` and NO exactly at the letter `1`. -/
noncomputable def triChild : Node triSystem (1 / 2) (1 / 2) 1 1 2 false where
  H := Unit
  pvec _ _ _ := 1
  O := Bool
  L _ := Unit
  σ x b _ := if b then (if x 0 = 2 then 1 else 0) else (if x 0 = 1 then 1 else 0)
  kids _ := ∅
  prep := by
    intro x y _ hy hx hy0
    have hx0 := triCount_pos hx
    have hy1 : y 0 = 1 := by
      rcases fin3_cases (y 0) with h | h | h
      · exact absurd h hy
      · exact h
      · exact absurd h (triCount_zero hy0)
    simp [filteredSum, dot, hx0, hy1]
  term := by
    intro p _ x y _ hy hx hy0
    have hx0 := triCount_pos hx
    have hy1 : y 0 = 1 := by
      rcases fin3_cases (y 0) with h | h | h
      · exact absurd h hy
      · exact h
      · exact absurd h (triCount_zero hy0)
    cases p
    · left
      funext
      simp [hx0]
    · right
      funext
      simp [hy1]
  useful _ _ := true
  norm := by
    intro x hx
    rcases fin3_cases (x 0) with h | h | h
    · exact absurd h hx
    all_goals simp [dot, h]
  cons_pos := by
    intro _ _ _ _ _ h
    exact absurd h Finset.not_nonempty_empty
  cons_neg := by
    intro _ _ _ _ _ _ h
    exact absurd h (Finset.notMem_empty _)
  dom_kids := by
    intro _ _ _ _ _ h
    exact absurd h (Finset.notMem_empty _)
  dec := by
    intro _ _ h
    exact absurd h (Finset.notMem_empty _)
  mass := by
    intro _
    simp [triSystem]
  vol := by
    intro _ _ _ _
    simp [triSystem]
  src := by
    intro _ _ _ _ _ h
    exact absurd h (Finset.notMem_empty _)
  central := by
    intro _ _ _ _ _ _ h
    exact absurd h (Finset.notMem_empty _)
  pay_neg := by
    intro x hx _
    rcases fin3_cases (x 0) with h | h | h
    · exact absurd h hx
    all_goals norm_num [triSystem, dot, h]
  pay_pos := by
    intro x hx _
    rcases fin3_cases (x 0) with h | h | h
    · exact absurd h hx
    all_goals norm_num [triSystem, dot, h]

/-- The three-letter root: ZERO (`false`) is a terminal valid exactly at the letter `0`; CONT
(`true`) is valid elsewhere and continues to the child. -/
noncomputable def triRoot : Node triSystem (1 / 2) (1 / 2) 1 1 2 true where
  H := Unit
  pvec x _ _ := if x 0 = 1 then 0 else 1
  O := Bool
  L _ := Unit
  σ x b _ := if b then (if x 0 = 0 then 0 else 1) else (if x 0 = 0 then 1 else 0)
  kids b := if b then {false} else ∅
  prep := by
    intro x y _ _ hx hy0
    have hx0 := triCount_pos hx
    rcases fin3_cases (y 0) with h | h | h
    · simp [filteredSum, dot, hx0, h]
    · simp [filteredSum, dot, hx0, h]
    · exact absurd h (triCount_zero hy0)
  term := by
    intro p hp x y _ _ hx _
    have hx0 := triCount_pos hx
    cases p
    · left
      funext
      simp [hx0]
    · simp at hp
  useful _ _ := true
  norm := by
    intro x _
    rcases fin3_cases (x 0) with h | h | h <;> simp [dot, h]
  cons_pos := by
    intro p x _ _ _ hne
    cases p
    · simp at hne
    · simp [triSystem]
  cons_neg := by
    intro p x _ hx _ μ hμ
    cases p
    · simp at hμ
    · simp only [↓reduceIte, Finset.mem_singleton] at hμ
      subst hμ
      exact hx
  dom_kids := by
    intro p x _ hσ μ hμ
    cases p
    · simp at hμ
    · simp only [↓reduceIte, Finset.mem_singleton] at hμ
      subst hμ
      intro h
      apply hσ
      funext
      simp [h]
  dec := by
    intro p μ hμ
    cases p
    · simp at hμ
    · simp only [↓reduceIte, Finset.mem_singleton] at hμ
      exact ⟨hμ, rfl⟩
  mass := by
    intro p
    cases p <;> simp [triSystem]
  vol := by
    intro p _ _ _
    cases p <;> simp [triSystem]
  src := by
    intro p _ _ _ μ hμ
    cases p
    · simp at hμ
    · simp only [↓reduceIte, Finset.mem_singleton] at hμ
      subst hμ
      simp [triSystem]
  central := by
    intro p _ _ _ _ μ hμ
    cases p
    · simp at hμ
    · simp only [↓reduceIte, Finset.mem_singleton] at hμ
      subst hμ
      norm_num [triSystem]
  pay_neg := by
    intro x _ _
    have := half_le_rpow
    rcases fin3_cases (x 0) with h | h | h <;> norm_num [triSystem, dot, h] <;> linarith
  pay_pos := by
    intro x _ _
    have := half_le_rpow
    rcases fin3_cases (x 0) with h | h | h <;> norm_num [triSystem, dot, h] <;> linarith

/-- The nodes of the three-letter system. -/
noncomputable def triNode : ∀ ν, Node triSystem (1 / 2) (1 / 2) 1 1 2 ν
  | true => triRoot
  | false => triChild

theorem tri_child_promise : (∃ x, triSystem.dom false x) ∧ ¬ ∀ x, triSystem.dom false x :=
  ⟨⟨fun _ => 1, (by decide : (1 : Fin 3) ≠ 0)⟩, fun h => h (fun _ => 0) rfl⟩

theorem tri_root_dual : ∃ F : SourceDual triCount,
    (∀ x, triCount x = 0 → F.load x ≤ 8) ∧ (∀ x, 0 < triCount x → F.load x ≤ 15) := by
  have h2 : ((1 : ℝ) / 2) ^ (-((1 : ℝ) / 2)) = Real.sqrt 2 := by
    rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv,
      Real.sqrt_eq_rpow, one_div]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hlo : 1.41 ≤ Real.sqrt 2 := by nlinarith
  have hhi : Real.sqrt 2 ≤ 1.42 := by nlinarith
  obtain ⟨F, hneg, hpos⟩ := exists_rootDual triSystem tri_wf
    (ρ := 1 / 2) (ε := 1 / 2) (Φ := 1) (Φ' := 1) (C := 2) (A := 8) (B := 5) (A' := 15) (B' := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one zero_le_one
    (by norm_num) (by norm_num) (by rw [h2]; linarith) (by rw [h2]; linarith)
    (by rw [h2]; linarith) (by rw [h2]; linarith) triNode true fun _ => trivial
  refine ⟨F, fun x hx => ?_, fun x hx => ?_⟩
  · have := hneg x hx
    norm_num [triSystem] at this
    exact this
  · have := hpos x hx
    have h1 : triCount x = 1 := by simp [triCount, triCount_pos hx]
    norm_num [triSystem, h1] at this
    exact this

end MonoidProduct.Jones.CertificateChecks
