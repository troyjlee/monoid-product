/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.CupInsertion

/-! # Removing a specified adjacent cup

The complement of a specified cup is closed under the actual mate map.
Restricting and reindexing that map gives a smaller planar diagram. Insertion
and removal are inverse operations, including the empty-diagram boundary case.
-/

namespace MonoidProduct.Jones.Diagram

variable {n : ℕ}

private theorem mate_skip_avoids (d : Diagram (n + 1)) (p : Fin (2 * n + 1))
    (hp : d.mate (cupLeft p) = cupRight p) (i : Fin (2 * n)) :
    d.mate (cupSkip p i) ≠ cupLeft p ∧ d.mate (cupSkip p i) ≠ cupRight p := by
  have hr : d.mate (cupRight p) = cupLeft p := (d.mate_eq_iff _ _).1 hp
  constructor
  · intro h
    exact (cupSkip_avoids p i).2 (d.mate_injective (h.trans hr.symm))
  · intro h
    exact (cupSkip_avoids p i).1 (d.mate_injective (h.trans hp.symm))

private def removedMate (d : Diagram (n + 1)) (p : Fin (2 * n + 1))
    (hp : d.mate (cupLeft p) = cupRight p) (i : Fin (2 * n)) : Fin (2 * n) :=
  cupUnskip p (d.mate (cupSkip p i)) (mate_skip_avoids d p hp i).1
    (mate_skip_avoids d p hp i).2

private theorem skip_removedMate (d : Diagram (n + 1)) (p : Fin (2 * n + 1))
    (hp : d.mate (cupLeft p) = cupRight p) (i : Fin (2 * n)) :
    cupSkip p (removedMate d p hp i) = d.mate (cupSkip p i) :=
  cupSkip_unskip p _ _ _

private theorem removedMate_involutive (d : Diagram (n + 1)) (p : Fin (2 * n + 1))
    (hp : d.mate (cupLeft p) = cupRight p) : Function.Involutive (removedMate d p hp) := by
  intro i
  apply cupSkip_injective p
  rw [skip_removedMate, skip_removedMate, d.involutive]

private theorem removedMate_no_fixed (d : Diagram (n + 1)) (p : Fin (2 * n + 1))
    (hp : d.mate (cupLeft p) = cupRight p) (i : Fin (2 * n)) : removedMate d p hp i ≠ i := by
  intro he
  have h := skip_removedMate d p hp i
  rw [he] at h
  exact d.no_fixed (cupSkip p i) h.symm

private theorem removedMate_noncrossing (d : Diagram (n + 1)) (p : Fin (2 * n + 1))
    (hp : d.mate (cupLeft p) = cupRight p) (a b : Fin (2 * n))
    (hab : a < b) (hba : b < removedMate d p hp a) :
    a < removedMate d p hp b ∧ removedMate d p hp b < removedMate d p hp a := by
  have hab' := (cupSkip_lt_iff p a b).2 hab
  have hba' := (cupSkip_lt_iff p b (removedMate d p hp a)).2 hba
  rw [skip_removedMate] at hba'
  have h := d.noncrossing (cupSkip p a) (cupSkip p b) hab' hba'
  rw [← skip_removedMate d p hp a, ← skip_removedMate d p hp b] at h
  simpa only [cupSkip_lt_iff] using h

/-- Delete a specified adjacent boundary cup and retain every other string.
The required hypothesis is an actual connection in the input diagram. -/
def removeCup (d : Diagram (n + 1)) (p : Fin (2 * n + 1))
    (hp : d.mate (cupLeft p) = cupRight p) : Diagram n where
  mate := removedMate d p hp
  involutive := removedMate_involutive d p hp
  no_fixed := removedMate_no_fixed d p hp
  noncrossing := removedMate_noncrossing d p hp

/-- Reembedding any string after removal gives its original connection. -/
@[simp] theorem cupSkip_removeCup_mate (d : Diagram (n + 1)) (p : Fin (2 * n + 1))
    (hp : d.mate (cupLeft p) = cupRight p) (i : Fin (2 * n)) :
    cupSkip p ((d.removeCup p hp).mate i) = d.mate (cupSkip p i) :=
  skip_removedMate d p hp i

/-- Removing a cup just inserted returns the original diagram. -/
@[simp] theorem removeCup_insertCup (d : Diagram n) (p : Fin (2 * n + 1)) :
    (d.insertCup p).removeCup p (d.insertCup_mate_left p) = d := by
  apply Diagram.ext
  funext i
  apply cupSkip_injective p
  rw [cupSkip_removeCup_mate, insertCup_mate_skip]

/-- Inserting the removed cup reconstructs the original diagram exactly. -/
@[simp] theorem insertCup_removeCup (d : Diagram (n + 1)) (p : Fin (2 * n + 1))
    (hp : d.mate (cupLeft p) = cupRight p) : (d.removeCup p hp).insertCup p = d := by
  apply Diagram.ext
  funext i
  rcases cupBoundary_cases p i with rfl | rfl | ⟨j, rfl⟩
  · rw [insertCup_mate_left, hp]
  · rw [insertCup_mate_right, (d.mate_eq_iff _ _).1 hp]
  · rw [insertCup_mate_skip, cupSkip_removeCup_mate]

/-- Cup insertion never identifies two distinct diagrams. -/
theorem insertCup_injective (p : Fin (2 * n + 1)) :
    Function.Injective (fun d : Diagram n => d.insertCup p) := by
  intro d e he
  change d.insertCup p = e.insertCup p at he
  apply Diagram.ext
  funext i
  apply cupSkip_injective p
  rw [← insertCup_mate_skip, he, insertCup_mate_skip]

/-- A specified cup has exactly one contraction to a smaller planar diagram. -/
theorem existsUnique_insertCup (d : Diagram (n + 1)) (p : Fin (2 * n + 1))
    (hp : d.mate (cupLeft p) = cupRight p) :
    ∃! e : Diagram n, e.insertCup p = d := by
  refine ⟨d.removeCup p hp, insertCup_removeCup d p hp, ?_⟩
  intro e he
  apply insertCup_injective p
  exact he.trans (insertCup_removeCup d p hp).symm

end MonoidProduct.Jones.Diagram
