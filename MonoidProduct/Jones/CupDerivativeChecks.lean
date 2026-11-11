/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.CupDerivative

/-! # Axiom and concrete boundary checks for the local cup derivative -/

/-- info: 'MonoidProduct.Jones.Diagram.insertCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.insertCup

/-- info: 'MonoidProduct.Jones.Diagram.removeCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.removeCup

/-- info: 'MonoidProduct.Jones.Diagram.removeCup_insertCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.removeCup_insertCup

/-- info: 'MonoidProduct.Jones.Diagram.insertCup_removeCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.insertCup_removeCup

/-- info: 'MonoidProduct.Jones.Diagram.existsUnique_insertCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.existsUnique_insertCup

/-- info: 'MonoidProduct.Jones.Diagram.rank_inflateCups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rank_inflateCups

/-- info: 'MonoidProduct.Jones.Diagram.inflateCups_paired_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.inflateCups_paired_iff

/-- info: 'MonoidProduct.Jones.Diagram.inflateCups_deflateCups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.inflateCups_deflateCups

/-- info: 'MonoidProduct.Jones.Diagram.deflateCups_inflateCups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.deflateCups_inflateCups

/-- info: 'MonoidProduct.Jones.Diagram.rank_deflateCups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rank_deflateCups

/-- info: 'MonoidProduct.Jones.Diagram.existsUnique_inflateCups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.existsUnique_inflateCups

/-- info: 'MonoidProduct.Jones.Diagram.eq_oneCup_of_rank_and_cups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.eq_oneCup_of_rank_and_cups

/-- info: 'MonoidProduct.Jones.Diagram.oneCup_self_eq_hook' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.oneCup_self_eq_hook

/-- info: 'MonoidProduct.Jones.Diagram.oneCup_mul_of_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.oneCup_mul_of_close

/-- info: 'MonoidProduct.Jones.Diagram.deflate_oneCup_mul_of_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.deflate_oneCup_mul_of_close

/-- info: 'MonoidProduct.Jones.Diagram.columnSkip_separated_commute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.columnSkip_separated_commute

/-- info: 'MonoidProduct.Jones.Diagram.deflate_oneCup_mul_of_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.deflate_oneCup_mul_of_separated

/-- info: 'MonoidProduct.Jones.Diagram.oneCup_mul_of_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.oneCup_mul_of_separated

/-- info: 'MonoidProduct.Jones.Diagram.rank_oneCup_mul_of_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rank_oneCup_mul_of_separated

/-- info: 'MonoidProduct.Jones.Diagram.contractedOneCupProduct_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.contractedOneCupProduct_independent

/-- info: 'MonoidProduct.Jones.Diagram.cupDerivativeBridge_of_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.cupDerivativeBridge_of_close

/-- info: 'MonoidProduct.Jones.Diagram.cupDerivativeBridge_of_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.cupDerivativeBridge_of_separated

/-- info: 'MonoidProduct.Jones.Diagram.oneCup_mul_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.oneCup_mul_factorization

/-- info: 'MonoidProduct.Jones.Diagram.rank_oneCup_mul_eq_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rank_oneCup_mul_eq_bridge

/-- info: 'MonoidProduct.Jones.Diagram.hook_mul_hook_mul_of_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.hook_mul_hook_mul_of_close

namespace MonoidProduct.Jones.CupDerivativeChecks

open Diagram

example (d : Diagram 0) :
    (d.insertCup 0).removeCup 0 (d.insertCup_mate_left 0) = d := removeCup_insertCup d 0

example : ((identity 0).insertCup 0).mate 0 = 1 := by decide
example : ((identity 0).insertCup 0).rank = 1 := by decide
example : (oneCup (0 : Fin 1) 0).rank = 0 := by decide
example : (oneCup (1 : Fin 4) 3).rank = 3 := by decide
example : (oneCup (1 : Fin 4) 3).Paired (.inl 1) (.inl 2) := by decide
example : (oneCup (1 : Fin 4) 3).Paired (.inr 3) (.inr 4) := by decide
example : (oneCup (1 : Fin 4) 3).Paired (.inl 3) (.inr 1) := by decide

example : cupDerivativeBridge (0 : Fin 1) 0 = identity 0 :=
  cupDerivativeBridge_of_close _ _ (by decide) (by decide)
example : cupDerivativeBridge (0 : Fin 2) 1 = identity 1 :=
  cupDerivativeBridge_of_close _ _ (by decide) (by decide)
example : cupDerivativeBridge (1 : Fin 2) 0 = identity 1 :=
  cupDerivativeBridge_of_close _ _ (by decide) (by decide)
example : cupDerivativeBridge (0 : Fin 3) 2 = oneCup (0 : Fin 1) 0 :=
  cupDerivativeBridge_of_separated _ _ (Or.inl (by decide))
example : cupDerivativeBridge (2 : Fin 3) 0 = oneCup (0 : Fin 1) 0 :=
  cupDerivativeBridge_of_separated _ _ (Or.inr (by decide))
example : cupDerivativeBridge (1 : Fin 5) 4 = oneCup (2 : Fin 3) 1 :=
  cupDerivativeBridge_of_separated _ _ (Or.inl (by decide))
example : cupDerivativeBridge (4 : Fin 5) 1 = oneCup (1 : Fin 3) 2 :=
  cupDerivativeBridge_of_separated _ _ (Or.inr (by decide))

example : oneCup (0 : Fin 4) 1 * oneCup (2 : Fin 4) 3 = oneCup 0 3 :=
  oneCup_mul_adjacent _ _ _ _ (Or.inl (by decide))
example : (oneCup (0 : Fin 5) 1 * oneCup (4 : Fin 5) 2).rank = 2 :=
  rank_oneCup_mul_of_separated _ _ _ _ (Or.inl (by decide))
example : oneCup (1 : Fin 3) 0 * oneCup (2 : Fin 3) 1 =
    (oneCup (0 : Fin 1) 0).inflateCups 1 1 :=
  oneCup_mul_of_separated _ _ _ _ (Or.inl (by decide))

example : hook 5 1 (by decide) * hook 5 2 (by decide) * hook 5 1 (by decide) =
    hook 5 1 (by decide) :=
  hook_mul_hook_mul_of_close (1 : Fin 4) 2 (by decide) (by decide)

end MonoidProduct.Jones.CupDerivativeChecks
