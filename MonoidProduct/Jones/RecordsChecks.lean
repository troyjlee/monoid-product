/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.EventRecordsHook
import MonoidProduct.Jones.Aperiodic

/-!
# Regressions for derivative records

Concrete hook–identity words: level-zero records are the hooks; adjacent cups bridge to the
identity; the record of a level-one event depends on the order of its two hooks; a level-two
record on six strands.  The commuting hooks `h_0 h_3 = h_3 h_0` of `J_5` give two level-one
events with the same actual product but different records, so the product label does not
determine the record label (`lem:records`).
-/

namespace MonoidProduct.Jones.RecordsChecks

/-- The level-zero record of the hook `h_3` at position `1`. -/
theorem record_zero : jonesRecord (k := 3) ![some 0, some 3] 0 ⟨1, 1⟩ = some (3, 3) := by
  decide

/-- An identity letter has no record. -/
theorem record_zero_identity : jonesRecord (k := 3) ![some 0, none] 0 ⟨1, 1⟩ = none := by
  decide

/-- Adjacent cups bridge to the identity. -/
theorem bridge_adjacent : recordBridge (m := 3) (0, 1) (2, 0) = none := by
  decide

/-- `h_0 h_3` on five strands: the level-one record is `D_{1,0}`. -/
theorem record_one_forward : jonesRecord (k := 3) ![some 0, some 3] 1 ⟨0, 1⟩ = some (1, 0) := by
  decide

/-- `h_3 h_0` on five strands: the level-one record is `D_{0,1}`. -/
theorem record_one_reverse : jonesRecord (k := 3) ![some 3, some 0] 1 ⟨0, 1⟩ = some (0, 1) := by
  decide

/-- The two words have the same actual product on `[0, 1]`. -/
theorem product_forward_eq_reverse :
    hookProd (k := 3) ![some 0, some 3] 0 1 = hookProd (k := 3) ![some 3, some 0] 0 1 := by
  have h := Diagram.hook_mul_hook_comm (n := 5) (a := 0) (b := 3) (by norm_num) (by norm_num)
    (Or.inl (by norm_num))
  simpa [hookProd, List.finRange, Diagram.hookLetter] using h

/-- **The product label does not determine the record label**: the same actual product on the
level-one event `[0, 1]`, with different derivative records. -/
theorem product_does_not_determine_record :
    hookProd (k := 3) ![some 0, some 3] 0 1 = hookProd (k := 3) ![some 3, some 0] 0 1 ∧
      jonesRecord (k := 3) ![some 0, some 3] 1 ⟨0, 1⟩ ≠
        jonesRecord (k := 3) ![some 3, some 0] 1 ⟨0, 1⟩ := by
  refine ⟨product_forward_eq_reverse, ?_⟩
  rw [record_one_forward, record_one_reverse]
  decide

/-- `h_0 h_2 h_4` on six strands: the level-two record is `D_{0,0}`. -/
theorem record_two : jonesRecord (k := 4) ![some 0, some 2, some 4] 2 ⟨0, 2⟩ = some (0, 0) := by
  decide

/-- Its two defining level-one events carry the records `D_{0,0}` and `D_{2,2}`. -/
theorem record_two_children :
    jonesRecord (k := 4) ![some 0, some 2, some 4] 1 ⟨0, 1⟩ = some (0, 0) ∧
      jonesRecord (k := 4) ![some 0, some 2, some 4] 1 ⟨1, 2⟩ = some (2, 2) := by
  decide

end MonoidProduct.Jones.RecordsChecks
