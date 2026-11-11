import MonoidProduct.Tropical.HiddenAtoms.Neighbors
import MonoidProduct.Tropical.ReciprocalWeightBudget
import MonoidProduct.Tropical.PublicCellSeeds

set_option linter.style.header false

/-!
# Hidden neighbour OR: the recursion data

`hid:neighbor-or` of `square-root-products-and-optimization.tex` on the
hidden-atom interface.  For public Boolean functions `v` of one atom and `e` of
two adjacent atoms (each given by its endpoints and payload), the target is the
OR of `v` over the atoms of a whole-atom subhost `[a, b)` and of `e` over its
adjacent pairs.  No hidden ordinal is an argument of `v` or `e`.

* `State = ℕ × ℕ`: a subhost `[a, b)`; `valid u x`: both ends are boundaries of
  the input `x`; `rank u = b - a`, its mass.
* `target v e u x`: the OR on the subhost.  An edge is counted only when both
  of its atoms lie in the subhost (`Hit`).
* `potential x u = ∑ d^{3/2}` over the atoms of the subhost, and the budget
  `profile B u x = B (10000 √L - Φ/L)` (`ReciprocalWeightBudget.budget`).
* The pivot is a public tick `pivot u r` of the middle quarter
  `[a + ⌊3L/8⌋, a + ⌊3L/8⌋ + ⌊L/4⌋)`.
* `primary u r x`: the atom of the pivot and its two neighbours inside the
  subhost, read across its known endpoints (`none` at a subhost end).
* `tested v e`, `branch v e u`: a true tested value ends the recursion;
  otherwise the pivot atom `[s, t)` is erased and the children are `[a, s)` and
  `[t, b)`.  No edge is inserted across the erasure.
* `sampleTick`, `auxiliary`: one public uniform tick in each nonempty child
  (from a seed giving a uniform cell for every child size), and its located atom.
-/

namespace MonoidProduct.HiddenAtoms.NeighborOr

open Finset MonoidProduct.HiddenAtoms.Partition

variable {X P : Type} (A : Partition X P)

/-- A whole-atom subhost `[a, b)`, recorded by its ends. -/
abbrev State := ℕ × ℕ

/-- The mass of a subhost. -/
def rank (u : State) : ℕ := u.2 - u.1

/-- Both ends of the subhost are boundaries of the input. -/
def valid (u : State) (x : X) : Prop := u.1 ≤ u.2 ∧ u.1 ∈ A.bd x ∧ u.2 ∈ A.bd x

/-- The left ends of the atoms of the subhost. -/
def subStarts (x : X) (u : State) : Finset ℕ :=
  (A.starts x).filter fun s => u.1 ≤ s ∧ s < u.2

/-- The atom starting at `s` has a true vertex value, or a true edge value with
the next atom, which must lie in the subhost too. -/
def Hit (v : ℕ × ℕ × P → Bool) (e : ℕ × ℕ × P → ℕ × ℕ × P → Bool) (u : State) (x : X)
    (s : ℕ) : Prop :=
  v (A.locate x s) = true ∨
    (A.nextB x s < u.2 ∧ e (A.locate x s) (A.locate x (A.nextB x s)) = true)

open Classical in
/-- **The target**: the OR of the vertex values and the edge values of the
subhost. -/
noncomputable def target (v : ℕ × ℕ × P → Bool) (e : ℕ × ℕ × P → ℕ × ℕ × P → Bool)
    (u : State) (x : X) : Bool :=
  decide (∃ s ∈ subStarts A x u, Hit A v e u x s)

/-- The potential `Φ = ∑ d^{3/2}` over the atoms of the subhost. -/
noncomputable def potential (x : X) (u : State) : ℝ :=
  ∑ s ∈ subStarts A x u, (A.mass x s : ℝ) * Real.sqrt (A.mass x s)

/-- The budget `B (10000 √L - Φ/L)` of the subhost at an input. -/
noncomputable def profile (B : ℝ) (u : State) (x : X) : ℝ :=
  Tropical.ReciprocalWeightBudget.budget B (rank u) (potential A x u)

/-! ## Pivots -/

/-- The first tick of the middle quarter. -/
def qStart (u : State) : ℕ := u.1 + 3 * rank u / 8

/-- The number of ticks of the middle quarter. -/
def qLen (u : State) : ℕ := rank u / 4

/-- The pivot tick selected by a public seed. -/
def pivot (u : State) (r : Fin (qLen u)) : ℕ := qStart u + r

/-! ## Primary labels and branching -/

/-- **The primary label**: the atom of the pivot, and its left and right
neighbours inside the subhost, read across its known endpoints. -/
def primary (u : State) (r : Fin (qLen u)) (x : X) :
    (ℕ × ℕ × P) × Option (ℕ × ℕ × P) × Option (ℕ × ℕ × P) :=
  (A.locate x (pivot u r),
    if u.1 < (A.locate x (pivot u r)).1 then
      some (A.locate x ((A.locate x (pivot u r)).1 - 1)) else none,
    if (A.locate x (pivot u r)).2.1 < u.2 then
      some (A.locate x (A.locate x (pivot u r)).2.1) else none)

variable {A} in
/-- The three tested values: the pivot vertex and its two incident edges. -/
def tested (v : ℕ × ℕ × P → Bool) (e : ℕ × ℕ × P → ℕ × ℕ × P → Bool)
    (lab : (ℕ × ℕ × P) × Option (ℕ × ℕ × P) × Option (ℕ × ℕ × P)) : Bool :=
  v lab.1 || (match lab.2.1 with | some l => e l lab.1 | none => false) ||
    (match lab.2.2 with | some w => e lab.1 w | none => false)

variable {A} in
/-- **Branching**: stop on a true tested value, otherwise erase the pivot atom
`[s, t)` and keep the children `[a, s)` and `[t, b)`. -/
def branch (v : ℕ × ℕ × P → Bool) (e : ℕ × ℕ × P → ℕ × ℕ × P → Bool) (u : State)
    (lab : (ℕ × ℕ × P) × Option (ℕ × ℕ × P) × Option (ℕ × ℕ × P)) :
    Option (State × State) :=
  if tested v e lab then none else some ((u.1, lab.1.1), (lab.1.2.1, u.2))

/-! ## Auxiliary samples -/

/-- A public uniform tick of a child of mass `m ≤ N`, from one seed that serves
every child size. -/
def sampleTick {N : ℕ} (r : Tropical.PublicCellSeeds.Seed N) (lo m : ℕ) : ℕ :=
  if h : 0 < m ∧ m ≤ N then lo + (Tropical.PublicCellSeeds.cell r m h.1 h.2 : ℕ) else lo

/-- **The auxiliary label**: the located atoms of one public uniform tick in
each nonempty child of the erasure named by the primary label. -/
def auxiliary (u : State) (r : Fin (qLen u))
    (t : Tropical.PublicCellSeeds.Seed (rank u) × Tropical.PublicCellSeeds.Seed (rank u)) (x : X) :
    Option (ℕ × ℕ × P) × Option (ℕ × ℕ × P) :=
  (if u.1 < (A.locate x (pivot u r)).1 then
      some (A.locate x (sampleTick t.1 u.1 ((A.locate x (pivot u r)).1 - u.1))) else none,
    if (A.locate x (pivot u r)).2.1 < u.2 then
      some (A.locate x (sampleTick t.2 (A.locate x (pivot u r)).2.1
        (u.2 - (A.locate x (pivot u r)).2.1))) else none)

end MonoidProduct.HiddenAtoms.NeighborOr
