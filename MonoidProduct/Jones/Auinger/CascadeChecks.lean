/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Auinger.Cascade

/-!
# Regression checks for the reset cascade induction

* The first Jones widths are `3, 25, 135, 685` (`width_values`).
* Rotation applies to the one-bit cascade: its opposite also divides `J_3`
  (`resetCascade_one_op`).
-/

namespace MonoidProduct.Jones.Auinger.CascadeChecks

open MonoidProduct.BlockTriangular MonoidProduct.KrohnRhodes

theorem width_values : width 1 = 3 ∧ width 2 = 25 ∧ width 3 = 135 ∧ width 4 = 685 := by
  decide

theorem resetCascade_one_op : Divides (resetCascade 1)ᵐᵒᵖ (Diagram 3) :=
  divides_resetCascade_one_jones.jones_op

end MonoidProduct.Jones.Auinger.CascadeChecks
