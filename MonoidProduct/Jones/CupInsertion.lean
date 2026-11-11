/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Diagram

/-! # Inserting and removing a concrete adjacent boundary cup

Insertion adds a paired adjacent pair in the cyclic boundary order and
preserves every old connection via an explicit order embedding. Removal
contracts a specified adjacent pair. Both constructions preserve all diagram
invariants, and the two operations are mutually inverse.

A single boundary insertion changes the chosen square row cut. Later
row-preserving insertion uses one upper and one lower boundary insertion.
-/

namespace MonoidProduct.Jones

namespace CupIndex

/-- Insert two positions starting at `p`, shifting every old index at least `p`. -/
def skipVal (p x : ℕ) : ℕ := if x < p then x else x + 2

/-- Remove the two positions starting at `p` from an index outside that pair. -/
def unskipVal (p x : ℕ) : ℕ := if x < p then x else x - 2

/-- Skipping two positions preserves and reflects strict order. -/
theorem skipVal_lt_iff (p x y : ℕ) : skipVal p x < skipVal p y ↔ x < y := by
  unfold skipVal
  split_ifs <;> omega

/-- An old index never becomes either inserted position. -/
theorem skipVal_avoids (p x : ℕ) : skipVal p x ≠ p ∧ skipVal p x ≠ p + 1 := by
  unfold skipVal
  split_ifs <;> omega

/-- Removing the inserted gap recovers an old index. -/
@[simp] theorem unskipVal_skipVal (p x : ℕ) : unskipVal p (skipVal p x) = x := by
  unfold skipVal unskipVal
  split_ifs <;> omega

/-- Every index outside the pair is recovered after removal and insertion. -/
theorem skipVal_unskipVal (p x : ℕ) (h₀ : x ≠ p) (h₁ : x ≠ p + 1) :
    skipVal p (unskipVal p x) = x := by
  unfold skipVal unskipVal
  split_ifs <;> omega

end CupIndex

namespace Diagram

open CupIndex

variable {n : ℕ}

/-- The first endpoint of a new adjacent cup in boundary order. -/
def cupLeft (p : Fin (2 * n + 1)) : Fin (2 * (n + 1)) := ⟨p.val, by omega⟩

/-- The second endpoint of a new adjacent cup in boundary order. -/
def cupRight (p : Fin (2 * n + 1)) : Fin (2 * (n + 1)) := ⟨p.val + 1, by omega⟩

/-- The order-preserving embedding of old boundary vertices past a new cup. -/
def cupSkip (p : Fin (2 * n + 1)) (i : Fin (2 * n)) : Fin (2 * (n + 1)) :=
  ⟨skipVal p.val i.val, by
    have hi := i.isLt
    unfold skipVal
    split_ifs <;> omega⟩

/-- The old boundary position of a vertex outside the inserted cup. -/
def cupUnskip (p : Fin (2 * n + 1)) (i : Fin (2 * (n + 1)))
    (h₀ : i ≠ cupLeft p) (h₁ : i ≠ cupRight p) : Fin (2 * n) :=
  ⟨unskipVal p.val i.val, by
    have hi := i.isLt
    have hp := p.isLt
    have he₀ : i.val ≠ p.val := fun h => h₀ (Fin.ext h)
    have he₁ : i.val ≠ p.val + 1 := fun h => h₁ (Fin.ext h)
    unfold unskipVal
    split_ifs <;> omega⟩

/-- The inserted cup has distinct endpoints. -/
theorem cupLeft_ne_right (p : Fin (2 * n + 1)) : cupLeft p ≠ cupRight p := by
  intro h
  have := congrArg Fin.val h
  simp only [cupLeft, cupRight] at this
  omega

/-- Embedded old vertices avoid the new cup. -/
theorem cupSkip_avoids (p : Fin (2 * n + 1)) (i : Fin (2 * n)) :
    cupSkip p i ≠ cupLeft p ∧ cupSkip p i ≠ cupRight p := by
  exact ⟨fun h => (skipVal_avoids p.val i.val).1 (congrArg Fin.val h),
    fun h => (skipVal_avoids p.val i.val).2 (congrArg Fin.val h)⟩

/-- The old boundary embedding preserves and reflects strict order. -/
@[simp] theorem cupSkip_lt_iff (p : Fin (2 * n + 1)) (i j : Fin (2 * n)) :
    cupSkip p i < cupSkip p j ↔ i < j := skipVal_lt_iff p.val i.val j.val

/-- Boundary insertion is injective on old vertices. -/
theorem cupSkip_injective (p : Fin (2 * n + 1)) : Function.Injective (cupSkip p) :=
  (show StrictMono (cupSkip p) from fun _ _ h => (cupSkip_lt_iff p _ _).2 h).injective

/-- Removing the new cup from an old embedded vertex returns that vertex. -/
@[simp] theorem cupUnskip_skip (p : Fin (2 * n + 1)) (i : Fin (2 * n))
    (h₀ h₁) : cupUnskip p (cupSkip p i) h₀ h₁ = i :=
  Fin.ext (unskipVal_skipVal p.val i.val)

/-- Reembedding a vertex outside the new cup returns the original vertex. -/
@[simp] theorem cupSkip_unskip (p : Fin (2 * n + 1)) (i : Fin (2 * (n + 1)))
    (h₀ h₁) : cupSkip p (cupUnskip p i h₀ h₁) = i := by
  apply Fin.ext
  exact skipVal_unskipVal p.val i.val (fun h => h₀ (Fin.ext h)) (fun h => h₁ (Fin.ext h))

/-- Every enlarged boundary vertex is new or comes from a unique old vertex. -/
theorem cupBoundary_cases (p : Fin (2 * n + 1)) (i : Fin (2 * (n + 1))) :
    i = cupLeft p ∨ i = cupRight p ∨ ∃ j, i = cupSkip p j := by
  by_cases h₀ : i = cupLeft p
  · exact Or.inl h₀
  by_cases h₁ : i = cupRight p
  · exact Or.inr (Or.inl h₁)
  exact Or.inr (Or.inr ⟨cupUnskip p i h₀ h₁, (cupSkip_unskip p i h₀ h₁).symm⟩)

private def insertedMate (d : Diagram n) (p : Fin (2 * n + 1))
    (i : Fin (2 * (n + 1))) : Fin (2 * (n + 1)) :=
  if h₀ : i = cupLeft p then cupRight p
  else if h₁ : i = cupRight p then cupLeft p
  else cupSkip p (d.mate (cupUnskip p i h₀ h₁))

private theorem insertedMate_left (d : Diagram n) (p : Fin (2 * n + 1)) :
    insertedMate d p (cupLeft p) = cupRight p := by simp [insertedMate]

private theorem insertedMate_right (d : Diagram n) (p : Fin (2 * n + 1)) :
    insertedMate d p (cupRight p) = cupLeft p := by
  simp [insertedMate, (cupLeft_ne_right p).symm]

private theorem insertedMate_skip (d : Diagram n) (p : Fin (2 * n + 1))
    (i : Fin (2 * n)) : insertedMate d p (cupSkip p i) = cupSkip p (d.mate i) := by
  simp [insertedMate, (cupSkip_avoids p i).1, (cupSkip_avoids p i).2]

private theorem insertedMate_involutive (d : Diagram n) (p : Fin (2 * n + 1)) :
    Function.Involutive (insertedMate d p) := by
  intro i
  rcases cupBoundary_cases p i with rfl | rfl | ⟨j, rfl⟩
  · rw [insertedMate_left, insertedMate_right]
  · rw [insertedMate_right, insertedMate_left]
  · rw [insertedMate_skip, insertedMate_skip, d.involutive]

private theorem insertedMate_no_fixed (d : Diagram n) (p : Fin (2 * n + 1)) :
    ∀ i, insertedMate d p i ≠ i := by
  intro i
  rcases cupBoundary_cases p i with rfl | rfl | ⟨j, rfl⟩
  · rw [insertedMate_left]
    exact (cupLeft_ne_right p).symm
  · rw [insertedMate_right]
    exact cupLeft_ne_right p
  · rw [insertedMate_skip]
    exact fun h => d.no_fixed j (cupSkip_injective p h)

private theorem insertedMate_noncrossing (d : Diagram n) (p : Fin (2 * n + 1)) :
    ∀ a b, a < b → b < insertedMate d p a →
      a < insertedMate d p b ∧ insertedMate d p b < insertedMate d p a := by
  intro a b hab hba
  rcases cupBoundary_cases p a with rfl | rfl | ⟨i, rfl⟩
  · rw [insertedMate_left] at hba
    change p.val < b.val at hab
    change b.val < p.val + 1 at hba
    omega
  · rw [insertedMate_right] at hba
    change p.val + 1 < b.val at hab
    change b.val < p.val at hba
    omega
  rw [insertedMate_skip] at hba ⊢
  rcases cupBoundary_cases p b with rfl | rfl | ⟨j, rfl⟩
  · rw [insertedMate_left]
    have he := skipVal_avoids p.val (d.mate i).val
    change skipVal p.val i.val < p.val at hab
    change p.val < skipVal p.val (d.mate i).val at hba
    change skipVal p.val i.val < p.val + 1 ∧ p.val + 1 < skipVal p.val (d.mate i).val
    omega
  · rw [insertedMate_right]
    have he := skipVal_avoids p.val i.val
    change skipVal p.val i.val < p.val + 1 at hab
    change p.val + 1 < skipVal p.val (d.mate i).val at hba
    change skipVal p.val i.val < p.val ∧ p.val < skipVal p.val (d.mate i).val
    omega
  · rw [insertedMate_skip]
    simp only [cupSkip_lt_iff] at hab hba ⊢
    exact d.noncrossing i j hab hba

/-- Insert an adjacent cup at any gap in the cyclic boundary order. All old
strings are retained through `cupSkip`; planarity is proved for the result. -/
def insertCup (d : Diagram n) (p : Fin (2 * n + 1)) : Diagram (n + 1) where
  mate := insertedMate d p
  involutive := insertedMate_involutive d p
  no_fixed := insertedMate_no_fixed d p
  noncrossing := insertedMate_noncrossing d p

/-- The new cup connects its left endpoint to its right endpoint. -/
@[simp] theorem insertCup_mate_left (d : Diagram n) (p : Fin (2 * n + 1)) :
    (d.insertCup p).mate (cupLeft p) = cupRight p := insertedMate_left d p

/-- The new cup can be followed in reverse. -/
@[simp] theorem insertCup_mate_right (d : Diagram n) (p : Fin (2 * n + 1)) :
    (d.insertCup p).mate (cupRight p) = cupLeft p := insertedMate_right d p

/-- Insertion retains every old string exactly, with endpoints shifted. -/
@[simp] theorem insertCup_mate_skip (d : Diagram n) (p : Fin (2 * n + 1))
    (i : Fin (2 * n)) : (d.insertCup p).mate (cupSkip p i) = cupSkip p (d.mate i) :=
  insertedMate_skip d p i

end Diagram
end MonoidProduct.Jones
