import MonoidProduct.Dyck.Sharp.Core
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

set_option linter.style.header false

/-!
# Weighted sign-word witnesses

The positive and negative blocks for the exponential construction have
totals 1 and -1. For the smooth construction their totals are 0 and -2.
-/

namespace MonoidProduct.DyckSharp

noncomputable section

variable {m n : ℕ}

/-- Overlap of two amplitude functions. -/
def dot (a b : Vec n) : ℝ := ∑ x, a x * b x

/-- Tensor product, using the concatenation of the word coordinates. -/
def tensor (a : Vec m) (b : Vec n) : Vec (m + n) :=
  fun z => a (fun i => z (Fin.castAdd n i)) * b (fun j => z (Fin.natAdd m j))

/-- Words of total sign s with all prefixes in the allowed interval. -/
def Good (r : ℕ) (s : Bool) (x : Word n) : Prop :=
  totalBalance x = parenStep s ∧ ∀ t, -(r : ℤ) + min 0 (parenStep s) ≤ prefixBalance x t ∧
    prefixBalance x t ≤ r + max 0 (parenStep s)

/-- One normalized pair of sign blocks and its energy lower bound. -/
def Branch (n r : ℕ) (E : ℝ) : Prop :=
  ∃ a : Bool → Vec n, (∀ s, 0 ≤ a s) ∧ (∀ s, normSq (a s) = 1) ∧
    (∀ s x, a s x ≠ 0 → Good r s x) ∧ E ≤ energy (a false) (a true)

/-- A balanced block and a block of total -2, before padding. -/
def Smooth (n r : ℕ) (E : ℝ) : Prop :=
  ∃ a b : Vec n, 0 ≤ a ∧ 0 ≤ b ∧ normSq a = 1 ∧ normSq b = 1 ∧
    (∀ x, a x ≠ 0 → totalBalance x = 0 ∧
      ∀ t, -(r : ℤ) ≤ prefixBalance x t ∧ prefixBalance x t ≤ r) ∧
    (∀ x, b x ≠ 0 → totalBalance x = -2) ∧ E ≤ energy a b

/-- An accepting and a rejecting unit vector with a specified energy lower bound. -/
def Witness (h n : ℕ) (E : ℝ) : Prop :=
  ∃ a b : Vec n, 0 ≤ a ∧ 0 ≤ b ∧ normSq a = 1 ∧ normSq b = 1 ∧
    (∀ x, a x ≠ 0 → IsDyck h x) ∧ (∀ x, b x ≠ 0 → ¬ IsDyck h x) ∧ E ≤ energy a b

end
end MonoidProduct.DyckSharp
