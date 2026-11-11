import MonoidProduct.Tropical.HiddenAtoms.NeighborOr.Recursion
import MonoidProduct.Tropical.HiddenAtoms.InterfaceChecks

set_option linter.style.header false

/-!
# Regression checks for hidden neighbour OR

* `unit_neighborOr`: on ordinary unit atoms the theorem gives the OR of `v` over
  the letters and of `e` over adjacent letters at cost `2 · 10^7 · √n`.
* On the host `[0, 10)` with atoms `[0, 1)`, `[1, 9)`, `[9, 10)`, an edge test
  that fires only into the atom starting at `9`:
  `ex_target_host` — on the whole host the edge `[1, 9) → [9, 10)` counts;
  `ex_target_sub` — on the whole-atom subhost `[0, 9)` it does not, because its
  second atom lies outside (no edge is counted across a subhost end).
* `target_empty`: the empty subhost has the value `false`.
-/

namespace MonoidProduct.HiddenAtoms.NeighborOr.Checks

open MonoidProduct.HiddenAtoms MonoidProduct.HiddenAtoms.InterfaceChecks
open MonoidProduct.Tropical.ExactHistory MonoidProduct.HiddenAtoms.Partition

/-- **Neighbour OR on an ordinary word**, through the unit-atom locator. -/
theorem unit_neighborOr {X S P : Type} [Fintype X] [DecidableEq S] [Inhabited P] {n : ℕ}
    (read : X → Fin n → S) (φ : S → P) (v : ℕ × ℕ × P → Bool)
    (e : ℕ × ℕ × P → ℕ × ℕ × P → Bool) :
    HasProfile read (fun x => target (unitPartition read φ) v e (0, n) x)
      (fun _ => 10 ^ 7 * 2 * Real.sqrt ((n - 0 : ℕ) : ℝ)) := by
  classical
  exact hasProfile_neighborOr unit_hasLocator (by norm_num) v e

/-- No vertex fires. -/
def vNo : ℕ × ℕ × ℕ → Bool := fun _ => false

/-- An edge fires exactly into the atom starting at `9`. -/
def eInto9 : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Bool := fun _ w => decide (w.1 = 9)

lemma ex_subStarts_host : subStarts ex () (0, 10) = {0, 1, 9} := by decide

lemma ex_subStarts_sub : subStarts ex () (0, 9) = {0, 1} := by decide

/-- **On the whole host** the edge `[1, 9) → [9, 10)` is counted. -/
theorem ex_target_host : target ex vNo eInto9 (0, 10) () = true := by
  simp only [target, decide_eq_true_eq]
  refine ⟨1, by rw [ex_subStarts_host]; decide, ?_⟩
  unfold Hit
  decide

/-- **On the subhost `[0, 9)`** the same edge is not counted: its second atom
lies outside the subhost. -/
theorem ex_target_sub : target ex vNo eInto9 (0, 9) () = false := by
  simp only [target, decide_eq_false_iff_not]
  rintro ⟨s, hs, hhit⟩
  rw [ex_subStarts_sub] at hs
  unfold Hit at hhit
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl <;> revert hhit <;> decide

/-- The empty subhost has the value `false`. -/
theorem target_empty {X P : Type} (A : Partition X P) (v : ℕ × ℕ × P → Bool)
    (e : ℕ × ℕ × P → ℕ × ℕ × P → Bool) (a : ℕ) (x : X) : target A v e (a, a) x = false := by
  simp only [target, decide_eq_false_iff_not]
  rintro ⟨s, hs, -⟩
  simp only [subStarts, Finset.mem_filter] at hs
  omega

end MonoidProduct.HiddenAtoms.NeighborOr.Checks
