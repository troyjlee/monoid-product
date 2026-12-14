import MonoidProduct.Dyck.Sharp.Core
import MonoidProduct.Dyck.Monoid.Reduce

set_option linter.style.header false

/-!
# Reading two parentheses at once

Every even prefix of a live run at cap `2*h+1` ends at an even height.
Dividing these heights by two turns each pair of letters into one element
of `DyckNF h`. An opening followed by a closing is always safe. The reverse
pair must still exclude the starting height zero.
-/

namespace MonoidProduct.DyckSharp

variable {n h : ℕ}

/-- The partial translation on half-heights induced by two signs. -/
def pairLetter (h : ℕ) : Bool → Bool → DyckNF h
  | false, false => dyckLetter h false
  | false, true => 1
  | true, false => dyckLetter h true * dyckLetter h false
  | true, true => dyckLetter h true

private def doubleState : DyckState h → DyckState (2 * h + 1)
  | none => none
  | some j => some ⟨2 * j.val, by omega⟩

private theorem doubleState_zero (s : DyckState h) :
    doubleState s = some 0 ↔ s = some 0 := by
  cases s with
  | none => simp [doubleState]
  | some j =>
    simp only [doubleState, Option.some.injEq, Fin.ext_iff, Fin.val_zero]
    omega

private theorem pair_step (a b : Bool) (s : DyckState h) :
    (letterE (2 * h + 1) b).run ((letterE (2 * h + 1) a).run (doubleState s)) =
      doubleState ((pairLetter h a b).toEnd.run s) := by
  cases s with
  | none => simp [doubleState, letterE_run_none]
  | some j =>
    cases a <;> cases b <;>
      simp only [pairLetter, doubleState, DyckNF.toEnd_one, ThenEnd.one_run,
        DyckNF.toEnd_mul, ThenEnd.mul_run, toEnd_dyckLetter, letterE_true, letterE_false,
        upE_run_some, downE_run_some] <;>
      split_ifs <;>
      simp only [upE_run_some, downE_run_some, upE_run_none, downE_run_none]
    all_goals try split_ifs
    all_goals try simp only [Option.some.injEq, Fin.ext_iff]
    all_goals omega

/-- Group the signs in `x` in consecutive pairs. Each encoded symbol depends
only on the two corresponding source coordinates. -/
def pairRead (h : ℕ) (x : Word (2 * n)) (j : Fin n) : DyckNF h :=
  pairLetter h (x ⟨2 * j.val, by omega⟩) (x ⟨2 * j.val + 1, by omega⟩)

private theorem pair_prefix (h : ℕ) (x : Word (2 * n)) (t : ℕ) (ht : t ≤ n) :
    (rangeProd (fun i => letterE (2 * h + 1) (x i)) 0 (2 * t)).run (some 0) =
      doubleState ((rangeProd (fun i => (pairRead h x i).toEnd) 0 t).run (some 0)) := by
  induction t with
  | zero =>
    rw [Nat.mul_zero, rangeProd_self, rangeProd_self, ThenEnd.one_run, ThenEnd.one_run]
    rfl
  | succ t ih =>
    rw [Nat.mul_succ, rangeProd_succ_right _ (Nat.zero_le (2 * t + 1)),
      rangeProd_succ_right _ (Nat.zero_le (2 * t)), rangeProd_succ_right _ (Nat.zero_le t),
      ThenEnd.mul_run, ThenEnd.mul_run, ThenEnd.mul_run, ih (by omega)]
    rw [padAt_of_lt _ (show 2 * t + 1 < 2 * n by omega),
      padAt_of_lt _ (show 2 * t < 2 * n by omega), padAt_of_lt _ (show t < n by omega)]
    exact pair_step _ _ _

/-- Acceptance of the odd-height language is determined by the shorter
product at half height. -/
theorem dyck_eq_paired (h : ℕ) (x : Word (2 * n)) :
    dyck (2 * h + 1) (2 * n) x = dyckAccept (orderedProd (pairRead h x)) := by
  rw [dyck_eq_accept_product, Bool.eq_iff_iff, dyckAccept_eq_true_iff,
    dyckAccept_eq_true_iff, toEnd_dyckProduct, toEnd_orderedProd,
    orderedProd_eq_rangeProd, orderedProd_eq_rangeProd]
  change (rangeProd (fun i => letterE (2 * h + 1) (x i)) 0 (2 * n)).run (some 0) =
      some 0 ↔ (rangeProd (fun i => (pairRead h x i).toEnd) 0 n).run (some 0) = some 0
  rw [pair_prefix h x n le_rfl, doubleState_zero]

end MonoidProduct.DyckSharp
