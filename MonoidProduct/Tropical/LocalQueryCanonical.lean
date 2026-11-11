import MonoidProduct.Tropical.LocalQueryBase
import QuantumQueryComplexity.Promise.Max
import Mathlib.Data.Prod.Lex

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Earliest attaining maximum as a concrete clean output

A lexicographic value-position maximum chooses the earliest attaining local
position. An order-preserving address map gives the earliest original position.
Missing fields map to a single bottom label, including empty arenas.
This gives canonical one-transition outputs directly from the per-coordinate
weighted random-scan dual, with no numerical search or unproved validation
hypothesis. It does not provide the width-three ordered two-transition maximum.
-/

namespace MonoidProduct.Tropical.LocalQuery

open QuantumQueryComplexity
open scoped BigOperators

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The per-coordinate weighted scan gives an actual `16√m` dual for a maximum
of field values. Finite-range recoding removes any finiteness requirement on
the ambient numerical order. -/
theorem hasDual_max_field_family {J B : Type} [Fintype J] [DecidableEq J]
    [Nonempty J] [DecidableEq B] [LinearOrder B] (field : J → S → B) :
    HasDual (fun x : J → S => maxFun fun j => field j (x j))
      (16 * Real.sqrt (Fintype.card J)) := by
  classical
  let vals : Finset B := Finset.univ.image (fun p : J × S => field p.1 p.2)
  let field₀ : J → S → {b // b ∈ vals} := fun j a =>
    ⟨field j a, Finset.mem_image_of_mem _ (Finset.mem_univ (j, a))⟩
  obtain ⟨Q, hQ⟩ := exists_maxMapFam_dual_isWeightedCostLe field₀ (fun _ => 1)
    (fun _ => by norm_num)
  have hQ' : Q.IsCostLe (16 * Real.sqrt (Fintype.card J)) := by
    simpa [costNorm_const (by norm_num : (0 : ℝ) ≤ 1)] using
      (DualPair.isCostLe_of_isWeightedCostLe_one hQ)
  have hcoe (x : J → S) :
      ((maxFun fun j => field₀ j (x j) : {b // b ∈ vals}) : B) =
        maxFun fun j => field j (x j) := by
    exact (maxFun_strictMono (φ := fun b : {b // b ∈ vals} => (b : B))
      (fun _ _ h => h) (fun j => field₀ j (x j))).symm
  exact (hasDual_of_dualPair Q hQ').ofKer fun x y =>
    ⟨fun h => by rw [← hcoe x, ← hcoe y, h],
      fun h => Subtype.ext (by rw [hcoe x, hcoe y, h])⟩

/-- Per-coordinate field suprema, with a zero-cost empty arena. -/
theorem hasDual_sup_field_family {J B : Type} [Fintype J] [DecidableEq J]
    [DecidableEq B] [LinearOrder B] [OrderBot B] (field : J → S → B) :
    HasDual (fun x : J → S => Finset.univ.sup fun j => field j (x j))
      (16 * Real.sqrt (Fintype.card J)) := by
  classical
  cases isEmpty_or_nonempty J with
  | inl hJ =>
    let := hJ
    simpa using (hasDual_const (f := fun x : J → S =>
      Finset.univ.sup fun j => field j (x j)) (fun x y => by simp))
  | inr hJ =>
    let := hJ
    refine (hasDual_max_field_family field).ofEq fun x => ?_
    apply le_antisymm
    · exact maxFun_le fun j => Finset.le_sup (f := fun j => field j (x j))
        (Finset.mem_univ j)
    · exact Finset.sup_le fun j _ => le_maxFun (fun j => field j (x j)) j

/-- A finite maximum record consists of its real value and its attaining local
position, ordered by value and then reverse position; bottom means missing. -/
abbrev MaxRecord (m : ℕ) := WithBot (ℝ ×ₗ (Fin m)ᵒᵈ)

/-- A finite maximum record packages a real value and its local position. -/
def finiteMaxRecord {m : ℕ} (v : ℝ) (i : Fin m) : MaxRecord m :=
  WithBot.some (toLex (v, OrderDual.toDual i))

/-- Turn a queried field into a candidate value-position record. Missing
fields produce only bottom, so no spurious witness is returned. -/
noncomputable def maxRecordField {m : ℕ} (field : S → Trop) (i : Fin m) (a : S) :
    MaxRecord m := (field a).map (fun v => toLex (v, OrderDual.toDual i))

/-- The earliest attaining maximum, with a single missing label. -/
noncomputable def canonicalMaxRecord {m : ℕ} (field : S → Trop) (x : Fin m → S) :
    MaxRecord m := Finset.univ.sup fun i => maxRecordField field i (x i)

/-- The canonical value-position record has exact clean cost `16√m`.
The record includes its numerical value and hence also its raw path value. -/
theorem hasDual_canonicalMaxRecord (field : S → Trop) (m : ℕ) :
    HasDual (canonicalMaxRecord (m := m) field) (16 * Real.sqrt m) := by
  classical
  unfold canonicalMaxRecord
  simpa only [Fintype.card_fin] using
    (hasDual_sup_field_family (fun i : Fin m => maxRecordField field i))

/-- A candidate lies below a finite value-position record precisely when its
value is no larger and, in a tie, its position is no earlier. -/
theorem maxRecordField_le_iff {m : ℕ} (field : S → Trop) (i j : Fin m)
    (a : S) (v : ℝ) :
    maxRecordField field j a ≤ (finiteMaxRecord v i : MaxRecord m) ↔
      field a ≤ (v : Trop) ∧ (field a = (v : Trop) → i ≤ j) := by
  cases h : field a using WithBot.recBotCoe with
  | bot => simp [maxRecordField, h, finiteMaxRecord]
  | coe w => simp [maxRecordField, h, finiteMaxRecord, Prod.Lex.toLex_le_toLex']

/-- Equality of finite candidate records identifies both the queried value and
its attaining position. -/
theorem maxRecordField_eq_iff {m : ℕ} (field : S → Trop) (i j : Fin m)
    (a : S) (v : ℝ) :
    maxRecordField field j a = (finiteMaxRecord v i : MaxRecord m) ↔
      field a = (v : Trop) ∧ j = i := by
  cases h : field a using WithBot.recBotCoe with
  | bot => simp [maxRecordField, h, finiteMaxRecord]
  | coe w => simp [maxRecordField, h, finiteMaxRecord]

/-- Missing output is equivalent to every queried field being missing. This
also covers the empty interval, whose universal condition is vacuous. -/
theorem canonicalMaxRecord_eq_bot_iff {m : ℕ} (field : S → Trop) (x : Fin m → S) :
    canonicalMaxRecord field x = ⊥ ↔ ∀ i, field (x i) = ⊥ := by
  simp [canonicalMaxRecord, Finset.sup_eq_bot_iff, maxRecordField]

/-- Complete mathematical validation of a claimed finite maximum record:
the field at the claimed position attains the value, no value is larger, and
no earlier position attains it. This is a logical characterization, not a
separately costed validation algorithm. -/
theorem canonicalMaxRecord_eq_iff {m : ℕ} (field : S → Trop) (x : Fin m → S)
    (i : Fin m) (v : ℝ) :
    canonicalMaxRecord field x = (finiteMaxRecord v i : MaxRecord m) ↔
      field (x i) = (v : Trop) ∧ (∀ j, field (x j) ≤ (v : Trop)) ∧
        (∀ j, field (x j) = (v : Trop) → i ≤ j) := by
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ
      ⟨i, Finset.mem_univ i⟩ (fun j => maxRecordField field j (x j))
    have hj' := (maxRecordField_eq_iff field i j (x j) v).1 (hj.symm.trans h)
    have hb (j : Fin m) := (maxRecordField_le_iff field i j (x j) v).1
      ((Finset.le_sup (f := fun j => maxRecordField field j (x j))
        (Finset.mem_univ j)).trans h.le)
    exact ⟨hj'.2 ▸ hj'.1, fun j => (hb j).1, fun j => (hb j).2⟩
  · rintro ⟨hi, hb, hearly⟩
    apply le_antisymm
    · exact Finset.sup_le fun j _ =>
        (maxRecordField_le_iff field i j (x j) v).2 ⟨hb j, hearly j⟩
    · have hv := (maxRecordField_eq_iff field i i (x i) v).2 ⟨hi, rfl⟩
      rw [← hv]
      exact Finset.le_sup (f := fun j => maxRecordField field j (x j)) (Finset.mem_univ i)

/-- Read just the value component of a canonical maximum record. -/
noncomputable def maxRecordValue {m : ℕ} (r : MaxRecord m) : Trop :=
  r.map (fun p => (ofLex p).1)

/-- The canonical record's value is the actual scalar maximum, with bottom
preserved when every field is missing. -/
theorem maxRecordValue_canonicalMaxRecord {m : ℕ} (field : S → Trop)
    (x : Fin m → S) :
    maxRecordValue (canonicalMaxRecord field x) =
      Finset.univ.sup (fun i => field (x i)) := by
  cases hr : canonicalMaxRecord field x using WithBot.recBotCoe with
  | bot =>
    have hm := (canonicalMaxRecord_eq_bot_iff field x).1 hr
    simp [maxRecordValue, hm]
  | coe p =>
    obtain ⟨⟨v, i⟩, rfl⟩ := toLex.surjective p
    have hs := (canonicalMaxRecord_eq_iff field x (OrderDual.ofDual i) v).1 hr
    change (v : Trop) = _
    apply le_antisymm
    · rw [← hs.1]
      exact Finset.le_sup (f := fun j => field (x j)) (Finset.mem_univ (OrderDual.ofDual i))
    · exact Finset.sup_le fun j _ => hs.2.1 j

/-- The full width-two product, together with its one-transition canonical
record. Known diagonal entries need no extra path or raw value records. -/
noncomputable def canonicalWidthTwo {m : ℕ} (letter : S → TMat 2)
    (x : Fin m → S) : TMat 2 × MaxRecord m :=
  (linProd letter m x, canonicalMaxRecord (fun a => letter a 0 1) x)

/-- A canonical full width-two output has concrete clean cost `16√m`.
The joint matrix-and-record output and the record alone have the same equality
kernel, since the record determines the matrix. No masking or validation
hypothesis is assumed. -/
theorem hasDual_canonicalWidthTwo {letter : S → TMat 2}
    (hL : ∀ a, IsUtri (letter a)) (m : ℕ) :
    HasDual (canonicalWidthTwo (m := m) letter) (16 * Real.sqrt m) := by
  classical
  apply (hasDual_canonicalMaxRecord (fun a => letter a 0 1) m).ofKer
  intro x y
  constructor
  · intro h
    apply Prod.ext
    · apply (widthTwo_product_eq_iff hL x y).2
      rw [linProd_apply_adjacent hL (by decide : (1 : Fin 2).val = (0 : Fin 2).val + 1),
        linProd_apply_adjacent hL (by decide : (1 : Fin 2).val = (0 : Fin 2).val + 1),
        ← maxRecordValue_canonicalMaxRecord (fun a => letter a 0 1) x,
        ← maxRecordValue_canonicalMaxRecord (fun a => letter a 0 1) y, h]
    · exact h
  · exact fun h => congrArg Prod.snd h

/-- Canonical full width-two factors on the original physical addresses.
The witness index is local and maps to the original address by the known `e`.
For an order-preserving `e`, earliest local and earliest physical coincide. -/
theorem supported_canonicalWidthTwo {I X : Type} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] {letter : S → TMat 2}
    (hL : ∀ a, IsUtri (letter a)) {m : ℕ} {e : Fin m → I}
    (he : Function.Injective e) (read : X → I → S) :
    HasSupportedDual read (fun x => canonicalWidthTwo letter (fun j => read x (e j)))
      (Set.range e) (16 * Real.sqrt m) := by
  classical
  exact supported_of_local he read (hasDual_canonicalWidthTwo hL m)

/-- Canonical records for both strict proper entries of a width-three product,
together with every proper matrix value. This excludes the top entry `(0,2)`. -/
noncomputable def canonicalProperWidthThree {m : ℕ} (letter : S → TMat 3)
    (x : Fin m → S) : TMat 3 × (MaxRecord m × MaxRecord m) :=
  (properWidthThree (linProd letter m x),
    canonicalMaxRecord (fun a => letter a 0 1) x,
    canonicalMaxRecord (fun a => letter a 1 2) x)

open Classical in
/-- The complete proper width-three output, including canonical one-transition
witnesses and their raw values, has clean cost `32√m`. The two-transition top
objective is deliberately absent. -/
theorem hasDual_canonicalProperWidthThree {letter : S → TMat 3}
    (hL : ∀ a, IsUtri (letter a)) (m : ℕ) :
    HasDual (canonicalProperWidthThree (m := m) letter) (32 * Real.sqrt m) := by
  classical
  have h01 := hasDual_canonicalMaxRecord (fun a => letter a 0 1) m
  have h12 := hasDual_canonicalMaxRecord (fun a => letter a 1 2) m
  have hpair := hasDual_pair h01 h12
  have h : HasDual (canonicalProperWidthThree (m := m) letter)
      (16 * Real.sqrt m + 16 * Real.sqrt m) := by
    apply hpair.ofKer
    intro x y
    constructor
    · intro h
      apply Prod.ext
      · apply (properWidthThree_eq_iff (isUtri_linProd hL m x)
          (isUtri_linProd hL m y)).2
        have hrec01 := congrArg Prod.fst h
        have hrec12 := congrArg Prod.snd h
        apply Prod.ext
        · rw [linProd_apply_adjacent hL (by decide : (1 : Fin 3).val = (0 : Fin 3).val + 1),
            linProd_apply_adjacent hL (by decide : (1 : Fin 3).val = (0 : Fin 3).val + 1),
            ← maxRecordValue_canonicalMaxRecord (fun a => letter a 0 1) x,
            ← maxRecordValue_canonicalMaxRecord (fun a => letter a 0 1) y]
          exact congrArg maxRecordValue hrec01
        · rw [linProd_apply_adjacent hL (by decide : (2 : Fin 3).val = (1 : Fin 3).val + 1),
            linProd_apply_adjacent hL (by decide : (2 : Fin 3).val = (1 : Fin 3).val + 1),
            ← maxRecordValue_canonicalMaxRecord (fun a => letter a 1 2) x,
            ← maxRecordValue_canonicalMaxRecord (fun a => letter a 1 2) y]
          exact congrArg maxRecordValue hrec12
      · exact h
    · exact fun h => congrArg Prod.snd h
  convert h using 1; ring

open Classical in
/-- Canonical proper width-three factors with both families supported on the
selected original record addresses, at clean cost `32√m`. -/
theorem supported_canonicalProperWidthThree {I X : Type} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] {letter : S → TMat 3}
    (hL : ∀ a, IsUtri (letter a)) {m : ℕ} {e : Fin m → I}
    (he : Function.Injective e) (read : X → I → S) :
    HasSupportedDual read
      (fun x => canonicalProperWidthThree letter (fun j => read x (e j)))
      (Set.range e) (32 * Real.sqrt m) := by
  classical
  exact supported_of_local he read (hasDual_canonicalProperWidthThree hL m)

end MonoidProduct.Tropical.LocalQuery
