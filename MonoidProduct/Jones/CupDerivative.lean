/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.CupBridgeSeparated

/-! # A concrete local cup derivative

The bridge is a diagram on two fewer strands, independent of the outer cup
positions. Its two branches agree with the paper's formula. Reinserting the
outer cups gives the exact two-factor product and preserves rank. The general
nonempty-word factorization remains a separate theorem.
-/

namespace MonoidProduct.Jones.Diagram

variable {n : ℕ}

/-- The smaller middle diagram obtained by contracting the outer cups of a
product of two concrete one-cup diagrams. -/
noncomputable def contractedOneCupProduct (a b c z : Fin (n + 1)) : Diagram n :=
  (oneCup a b * oneCup c z).deflateCups a z
    (paired_upper_mul _ _ ((identity n).inflateCups_upper_cup a b))
    (paired_lower_mul _ _ ((identity n).inflateCups_lower_cup c z))

/-- The contracted middle diagram depends only on the two middle cup
positions, not the positions of the two outer cups. -/
theorem contractedOneCupProduct_independent (a b c z a' z' : Fin (n + 1)) :
    contractedOneCupProduct a b c z = contractedOneCupProduct a' b c z' := by
  by_cases hclose : b.val ≤ c.val + 1 ∧ c.val ≤ b.val + 1
  · exact (deflate_oneCup_mul_of_close a b c z hclose.1 hclose.2).trans
      (deflate_oneCup_mul_of_close a' b c z' hclose.1 hclose.2).symm
  · have hb := b.isLt
    have hc := c.isLt
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ k =>
        have hsep : b.val + 2 ≤ c.val ∨ c.val + 2 ≤ b.val := by omega
        exact (deflate_oneCup_mul_of_separated a b c z hsep).trans
          (deflate_oneCup_mul_of_separated a' b c z' hsep).symm

/-- The concrete cup derivative bridge on two fewer strands. It uses fixed
outer positions only to construct the diagram; the independence theorem
shows that this choice has no effect. -/
noncomputable def cupDerivativeBridge (b c : Fin (n + 1)) : Diagram n :=
  contractedOneCupProduct 0 b c 0

/-- Coincident or adjacent cups give the vertical identity bridge. -/
theorem cupDerivativeBridge_of_close (b c : Fin (n + 1))
    (hbc : b.val ≤ c.val + 1) (hcb : c.val ≤ b.val + 1) :
    cupDerivativeBridge b c = identity n :=
  deflate_oneCup_mul_of_close 0 b c 0 hbc hcb

/-- Separated cups give exactly the paper's smaller one-cup diagram, with
upper index `c` or `c-2` and lower index `b` or `b-2`. -/
theorem cupDerivativeBridge_of_separated (b c : Fin (n + 3))
    (h : b.val + 2 ≤ c.val ∨ c.val + 2 ≤ b.val) :
    cupDerivativeBridge b c = oneCup (separatedUpper b c h) (separatedLower b c h) :=
  deflate_oneCup_mul_of_separated 0 b c 0 h

/-- Exact two-factor cup-derivative factorization: insert the outer cups around
the concrete bridge determined solely by the two middle cups. -/
theorem oneCup_mul_factorization (a b c z : Fin (n + 1)) :
    oneCup a b * oneCup c z = (cupDerivativeBridge b c).inflateCups a z := by
  have h := congrArg (fun d : Diagram n => d.inflateCups a z)
    (contractedOneCupProduct_independent a b c z 0 0)
  exact (inflateCups_deflateCups _ _ _ _ _).symm.trans h

/-- The local derivative bridge has exactly the rank of the original product. -/
theorem rank_oneCup_mul_eq_bridge (a b c z : Fin (n + 1)) :
    (oneCup a b * oneCup c z).rank = (cupDerivativeBridge b c).rank := by
  rw [oneCup_mul_factorization, rank_inflateCups]

/-- The neighboring-hook absorption relation follows from the concrete local
cup derivative. Equality of positions is also allowed. -/
theorem hook_mul_hook_mul_of_close (a b : Fin (n + 1))
    (hab : a.val ≤ b.val + 1) (hba : b.val ≤ a.val + 1) :
    hook (n + 2) a.val (by omega) * hook (n + 2) b.val (by omega) *
      hook (n + 2) a.val (by omega) = hook (n + 2) a.val (by omega) := by
  rw [← oneCup_self_eq_hook a, ← oneCup_self_eq_hook b,
    oneCup_mul_of_close a a b b hab hba, oneCup_mul_of_close a b a a hba hab]

end MonoidProduct.Jones.Diagram
