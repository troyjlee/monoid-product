import MonoidProduct.Dyck.Concat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-!
# Weighted edges of the sign cube

Use functions on actual words so that a change of a fixed coordinate
always gives a matching, even after recursive composition.
-/

namespace MonoidProduct.DyckSharp

noncomputable section

/-- Parenthesis words with the repository convention that false opens. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- Real amplitudes on words. -/
abbrev Vec (n : ℕ) := Word n → ℝ

variable {n : ℕ}

/-- Reverse just the sign in coordinate i. -/
def flip (i : Fin n) (x : Word n) : Word n := Function.update x i (!(x i))

/-- The queried bit changes. -/
@[simp] theorem flip_same (i : Fin n) (x : Word n) : flip i x i = !(x i) := by simp [flip]

/-- A sign outside the changed coordinate is preserved. -/
theorem flip_ne {i j : Fin n} (h : j ≠ i) (x : Word n) : flip i x j = x j := by
  simp [flip, h]

/-- Changing the same bit twice recovers the word. -/
@[simp] theorem flip_flip (i : Fin n) (x : Word n) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · simp [h]
  · simp only [flip_ne h]

/-- Squared Euclidean norm on the sign cube. -/
def normSq (a : Vec n) : ℝ := ∑ x, a x ^ 2

/-- Bilinear form of the one-coordinate change graph. -/
def energy (a b : Vec n) : ℝ := ∑ i : Fin n, ∑ x, a x * b (flip i x)

/-- Nonnegative amplitudes give nonnegative energy. -/
theorem energy_nonneg {a b : Vec n} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ energy a b :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (ha _) (hb _)

end
end MonoidProduct.DyckSharp
