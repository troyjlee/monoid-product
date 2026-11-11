import MonoidProduct.Tropical.HiddenAtoms.InterfaceChecks
import MonoidProduct.Tropical.HiddenAtoms.Inflation

set_option linter.style.header false

/-!
# Regression checks for mass inflation

On the host `[0, 10)` with atoms `[0, 1)`, `[1, 9)`, `[9, 10)` (a huge middle
atom between two unit atoms):

* `ex_nextB`, `ex_prevB`: neighbour boundaries, staying at the host ends
  beyond them (global padding);
* `ex_inflY`: inflated coordinates at radius `1` are `1, 10, 20, 29`, so the
  inflated masses are `9, 10, 9`: each at least the atom's own mass, and the
  inflated host mass `28` lies between `10` and `3 · 10`;
* `inflY_zero`: at radius `0` inflation changes nothing;
* `ex_stepR_refuses`, `ex_stepL_refuses`: the capped steps at scale `1` refuse
  the huge neighbour (its payload is not returned); `ex_stepR_accepts`,
  `ex_stepL_accepts`: they return the unit neighbours;
* `ex_walkR_stops`: a right walk from `0` stops at the huge atom, after one atom;
* `ex_window_sentinel`: the neighbour left of the first atom is the sentinel;
* `unit_massInflation`: mass inflation applied to ordinary unit atoms, whose
  derived records read `2h + 1` consecutive letters (overlapping supports).
-/

namespace MonoidProduct.HiddenAtoms.InflationChecks

open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory Partition InterfaceChecks

/-- Neighbour boundaries; beyond the host the end is repeated. -/
theorem ex_nextB : ex.nextB () 1 = 9 ∧ ex.nextB () 10 = 10 := by decide

/-- Neighbour boundaries; before the host the end is repeated. -/
theorem ex_prevB : ex.prevB () 9 = 1 ∧ ex.prevB () 0 = 0 := by decide

/-- **Inflated coordinates at radius `1`**: the boundaries `0, 1, 9, 10` go to
`1, 10, 20, 29`. -/
theorem ex_inflY :
    ex.inflY () 1 0 = 1 ∧ ex.inflY () 1 1 = 10 ∧ ex.inflY () 1 9 = 20 ∧
      ex.inflY () 1 10 = 29 := by decide

/-- The inflated masses `9, 10, 9` are the spans of the neighbourhoods. -/
theorem ex_inflMass :
    (ex.nextB ())^[2] 0 - (ex.prevB ())^[1] 0 = 9 ∧
      (ex.nextB ())^[2] 1 - (ex.prevB ())^[1] 1 = 10 ∧
      (ex.nextB ())^[2] 9 - (ex.prevB ())^[1] 9 = 9 := by decide

/-- **Radius zero**: inflation is the identity on coordinates. -/
theorem inflY_zero {X P : Type} (A : Partition X P) (x : X) (b : ℕ) : A.inflY x 0 b = b := by
  simp [inflY]

lemma ex_mass1 : ex.mass () 1 = 8 := by decide

/-- **The huge neighbour is refused** by the capped right step at scale `1`. -/
theorem ex_stepR_refuses : ex.stepR () 1 1 = none := by
  rw [stepR_eq (by decide), ex_mass1]
  norm_num

/-- The unit neighbour is returned by the capped right step at scale `1`. -/
theorem ex_stepR_accepts : ex.stepR () 1 0 = some (0, 1, 0) := by
  rw [stepR_eq (by decide), show ex.mass () 0 = 1 by decide,
    show ex.locate () 0 = (0, 1, 0) by decide]
  norm_num [ex]

/-- **The huge neighbour is refused** by the capped left step at scale `1`. -/
theorem ex_stepL_refuses : ex.stepL () 1 9 = none := by
  rw [stepL_eq (by decide), show ex.prevB () 9 = 1 by decide]
  norm_num [ex]

/-- The unit neighbour is returned by the capped left step at scale `1`. -/
theorem ex_stepL_accepts : ex.stepL () 1 10 = some (9, 10, 9) := by
  rw [stepL_eq (by decide), show ex.prevB () 10 = 9 by decide,
    show ex.locate () 9 = (9, 10, 9) by decide]
  norm_num [ex]

/-- **A walk stops at the huge atom.** -/
theorem ex_walkR_stops : ex.walkR () 1 3 0 = [(0, 1, 0)] := by
  rw [walkR_succ 2 (by decide), show ex.mass () 0 = 1 by decide,
    show ex.locate () 0 = (0, 1, 0) by decide, show ex.nextB () 0 = 1 by decide]
  rw [walkR_succ 1 (by decide), ex_mass1]
  norm_num [ex]

/-- **A sentinel window entry**: at radius `1`, the neighbour left of the first
atom lies beyond the host. -/
theorem ex_window_sentinel : ex.nbrAtom () 1 0 ⟨0, by omega⟩ = none := by decide

/-- **Mass inflation on unit atoms**: derived records of `2h + 1` consecutive
letters, whose supports overlap, have the strong interface on every root fiber,
and the root context costs `4 h · 2 · √n`. -/
theorem unit_massInflation {X S P Q : Type} [Fintype X] [DecidableEq S] [Inhabited P]
    [DecidableEq Q] {n : ℕ} (read : X → Fin n → S) (φ : S → P) (h : ℕ)
    (G : (Fin (2 * h + 1) → Option (ℕ × ℕ × P)) → Q) :
    HasProfile read (fun x => (unitPartition read φ).rootCtx h x)
        (fun _ => 4 * h * 2 * Real.sqrt (((unitPartition read φ).hi -
          (unitPartition read φ).lo : ℕ) : ℝ)) ∧
      ∀ u v (huv : u ≤ v), ((unitPartition read φ).inflate h G u v huv).HasStrongInterface
        (fun z => read z.1) (16 * ((24 * h + 20) * 3)) (1 / 16) := by
  classical
  obtain ⟨h1, -, h3⟩ := massInflation (A := unitPartition read φ) (read := read)
    unit_hasLocator unit_hasScanner (by norm_num) (by norm_num) h G
  exact ⟨h1, h3⟩

end MonoidProduct.HiddenAtoms.InflationChecks
