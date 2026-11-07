import MonoidProduct.Dyck.M2.EligibleCodeDual
import QuantumQueryComplexity.Adaptive

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact active endpoint records at square-root cost -/

namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix.SuccessorSearch

/-- First active physical coordinate, or none. -/
def firstActive {n : ℕ} (x : Fin n → LazyLetter) : Option (Fin n) :=
  firstMarked (fun _ a => decide (a ≠ none)) x

/-- Read a selected physical symbol, returning idle for an absent coordinate. -/
def selectedLetter {n : ℕ} (i : Option (Fin n)) (x : Fin n → LazyLetter) : LazyLetter :=
  i.elim none x

/-- Keep the endpoint coordinate and its symbol as a joint output. -/
def firstActiveRecord {n : ℕ} (x : Fin n → LazyLetter) : Option (Fin n) × LazyLetter :=
  (firstActive x, selectedLetter (firstActive x) x)

/-- Reverse-coordinate first record, representing the last physical active letter. -/
def lastActiveRecord {n : ℕ} (x : Fin n → LazyLetter) : Option (Fin n) × LazyLetter :=
  firstActiveRecord (fun i => x (Fin.rev i))

theorem firstActive_none {n : ℕ} (x : Fin n → LazyLetter) :
    firstActive x = none ↔ ∀ i, x i = none := by
  simp [firstActive, firstMarked_none]

theorem firstActive_some {n : ℕ} (x : Fin n → LazyLetter) (i : Fin n)
    (hi : firstActive x = some i) : x i ≠ none ∧ ∀ j, j < i → x j = none := by
  simpa using firstMarked_some (fun _ a => decide (a ≠ none)) x i hi

theorem firstActive_eq_some {n : ℕ} (x : Fin n → LazyLetter) (i : Fin n)
    (hi : x i ≠ none) (hbefore : ∀ j, j < i → x j = none) : firstActive x = some i := by
  exact firstMarked_eq_some _ x i (by simpa using hi) (by simpa using hbefore)

/-- A selected-symbol query has constant cost, even when no coordinate is selected. -/
theorem selectedLetter_hasDual (n : ℕ) (i : Option (Fin n)) :
    HasDual (selectedLetter i) 2 := by
  cases i with
  | none => exact (hasDual_const (fun _ _ => rfl)).mono (by norm_num)
  | some i => exact hasDual_ofCoord i id

/-- The complete endpoint record, without dropping the query descriptor. -/
theorem firstActiveRecord_hasDual (n : ℕ) :
    HasDual (firstActiveRecord (n := n)) (8 * Real.sqrt (n : ℝ) + 2) := by
  exact (hasDual_firstMarked (fun (_ : Fin n) (a : LazyLetter) => decide (a ≠ none))).adaptiveCall
    (selectedLetter_hasDual n)

/-- The last endpoint is the same scan under a known coordinate permutation. -/
theorem lastActiveRecord_hasDual (n : ℕ) :
    HasDual (lastActiveRecord (n := n)) (8 * Real.sqrt (n : ℝ) + 2) :=
  (firstActiveRecord_hasDual n).pullback Fin.rev_injective

/-- Positive-length endpoint records have a pure square-root bound. -/
theorem firstActiveRecord_hasDual_sqrt (n : ℕ) (hn : 0 < n) :
    HasDual (firstActiveRecord (n := n)) (10 * Real.sqrt (n : ℝ)) := by
  apply (firstActiveRecord_hasDual n).mono
  have := Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  linarith

theorem lastActiveRecord_hasDual_sqrt (n : ℕ) (hn : 0 < n) :
    HasDual (lastActiveRecord (n := n)) (10 * Real.sqrt (n : ℝ)) := by
  exact (firstActiveRecord_hasDual_sqrt n hn).pullback Fin.rev_injective

/-- The reported first record carries the actual active letter. -/
theorem firstActiveRecord_some {n : ℕ} (x : Fin n → LazyLetter) (i : Fin n)
    (hi : (firstActiveRecord x).1 = some i) :
    (firstActiveRecord x).2 = x i ∧ x i ≠ none ∧ ∀ j, j < i → x j = none := by
  refine ⟨?_, firstActive_some x i hi⟩
  change firstActive x = some i at hi
  simp only [firstActiveRecord, selectedLetter, hi, Option.elim_some]

/-- The reverse-coordinate last record carries the actual active letter. -/
theorem lastActiveRecord_some {n : ℕ} (x : Fin n → LazyLetter) (i : Fin n)
    (hi : (lastActiveRecord x).1 = some i) :
    (lastActiveRecord x).2 = x (Fin.rev i) ∧ x (Fin.rev i) ≠ none ∧
      ∀ j, Fin.rev i < j → x j = none := by
  obtain ⟨hv, ha, hb⟩ := firstActiveRecord_some (fun j => x (Fin.rev j)) i hi
  refine ⟨hv, ha, fun j hj => ?_⟩
  have hr : Fin.rev j < i := by
    have := i.isLt
    have := j.isLt
    simp only [Fin.lt_def, Fin.val_rev] at *
    omega
  simpa using hb (Fin.rev j) hr

end MonoidProduct.M2
