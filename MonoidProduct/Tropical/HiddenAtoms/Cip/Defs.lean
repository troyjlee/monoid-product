import MonoidProduct.Tropical.HiddenAtoms.Chan.HiddenMax
import MonoidProduct.Stock.ColoredDefs

set_option linter.style.header false

/-!
# Hidden colored inversion: the objects

`hid:cip` of `square-root-products-and-optimization.tex` on the hidden-atom
interface.  Every atom carries one record `rec (start, stop, payload)` in
`CRecord ℝ`: idle, red `R(α)` or blue `B(β)`.  The order is the atom order; the
mass of an atom is its access cost, not a multiplicity.

* `Inv x p q`: a colored inversion among the atoms of the whole-atom interval
  `[p, q)`, a red atom strictly before a blue atom of larger value; the target
  `cip u x` is its decision on a subhost `u = (a, b)`.
* `Compat x p q`: the atoms of `[p, q)` are compatible, every red value is at least
  every blue value (chronology is ignored).
* `summ x p q`: the extremum summary of `[p, q)`, the pair (maximum of `-α` over the
  red atoms, maximum of `β` over the blue atoms) in `Trop = ℝ ∪ {-∞}`; it is `good`
  exactly when `[p, q)` is compatible.  `single w` is the summary of one atom and
  `comb` combines the summaries of adjacent pieces.
* `rad b x s`: the right end of the maximal compatible interval `[s, e)` of whole
  atoms with `e ≤ b` (the exact compatible-prefix radius of the atom starting at `s`
  in a subhost with right end `b`).
* `bandL a v x`: the left end of the maximal compatible interval `[w, v)` with
  `a ≤ w`.
* `phi x u = ∑ d_s √(rad b x s - s)` over the atoms of `u` (`hid:phi`).
* `classify u x s`: the outcome of the band of the atom starting at `s`: a positive
  terminal certificate (a blue right guard or a red left guard), a compatible whole
  host, or the erasure of the guarded band `[w, v)`.
-/

namespace MonoidProduct.HiddenAtoms.Cip

open Finset MonoidProduct.HiddenAtoms.Partition
open MonoidProduct.HiddenAtoms.NeighborOr (State valid rank subStarts qLen pivot)
open MonoidProduct.ColoredInversion (CRecord)

variable {X P : Type} (A : Partition X P) (rec : ℕ × ℕ × P → CRecord ℝ)

/-! ## Records and summaries -/

/-- The score `-α` of a red record `R(α)`; `-∞` for other records. -/
def negRed : CRecord ℝ → Trop
  | .red a => ((-a : ℝ) : Trop)
  | _ => ⊥

/-- The score `β` of a blue record `B(β)`; `-∞` for other records. -/
def blueVal : CRecord ℝ → Trop
  | .blue b => (b : Trop)
  | _ => ⊥

/-- Whether a record is blue. -/
def isBlue : CRecord ℝ → Bool
  | .blue _ => true
  | _ => false

/-- Whether a record is red. -/
def isRed : CRecord ℝ → Bool
  | .red _ => true
  | _ => false

/-- **The extremum summary** of the whole-atom interval `[p, q)`: the maximum of
`-α` over its red atoms and the maximum of `β` over its blue atoms. -/
noncomputable def summ (x : X) (p q : ℕ) : Trop × Trop :=
  (Chan.maxG A (fun w => negRed (rec w)) (p, q) x, Chan.maxG A (fun w => blueVal (rec w)) (p, q) x)

/-- The summary of one atom. -/
def single (w : ℕ × ℕ × P) : Trop × Trop := (negRed (rec w), blueVal (rec w))

/-- Combining the summaries of two pieces. -/
def comb (σ τ : Trop × Trop) : Trop × Trop := (max σ.1 τ.1, max σ.2 τ.2)

/-- A summary is good when no red value is below a blue value. -/
def Good (σ : Trop × Trop) : Prop :=
  ∀ a b : ℝ, σ.1 = (a : Trop) → σ.2 = (b : Trop) → a + b ≤ 0

/-! ## Compatibility, inversions, the target -/

/-- **Compatibility** of the atoms of `[p, q)`: every red value is at least every
blue value. -/
def Compat (x : X) (p q : ℕ) : Prop :=
  ∀ s ∈ subStarts A x (p, q), ∀ s' ∈ subStarts A x (p, q), ∀ α β : ℝ,
    rec (A.locate x s) = .red α → rec (A.locate x s') = .blue β → β ≤ α

/-- **A colored inversion** among the atoms of `[p, q)`: a red atom strictly before
a blue atom of strictly larger value. -/
def Inv (x : X) (p q : ℕ) : Prop :=
  ∃ s ∈ subStarts A x (p, q), ∃ s' ∈ subStarts A x (p, q), s < s' ∧ ∃ α β : ℝ,
    rec (A.locate x s) = .red α ∧ rec (A.locate x s') = .blue β ∧ α < β

open Classical in
/-- **The target**: colored inversion on the subhost `u = (a, b)`. -/
noncomputable def cip (u : State) (x : X) : Bool := decide (Inv A rec x u.1 u.2)

/-! ## Radii, bands, the potential -/

open Classical in
/-- **The compatible-prefix radius end** of the atom starting at `s` in a subhost
with right end `b`: the largest boundary `e ≤ b` with `[s, e)` compatible. -/
noncomputable def rad (b : ℕ) (x : X) (s : ℕ) : ℕ :=
  ((A.bd x).filter fun e => s < e ∧ e ≤ b ∧ Compat A rec x s e).sup id

open Classical in
/-- **The left end of the compatible band** ending at `v`: the least boundary
`w ≥ a` with `[w, v)` compatible (`v` itself when there is none below `v`). -/
noncomputable def bandL (a v : ℕ) (x : X) : ℕ :=
  (insert v ((A.bd x).filter fun w => a ≤ w ∧ w < v ∧ Compat A rec x w v)).min'
    (insert_nonempty _ _)

/-- **The potential** `Φ = ∑ d √R` over the atoms of the subhost (`hid:phi`). -/
noncomputable def phi (x : X) (u : State) : ℝ :=
  ∑ s ∈ subStarts A x u, (A.mass x s : ℝ) * Real.sqrt ((rad A rec u.2 x s - s : ℕ) : ℝ)

/-! ## The band outcome -/

/-- The outcome of a band: a terminal answer, or the erasure of the band `[w, v)`. -/
inductive Lab where
  | term (b : Bool)
  | erase (w v : ℕ)
  deriving DecidableEq

/-! ## Search results and overshoot charges -/

/-- **The right search result** from the atom starting at `s` with right end `b`:
the radius end `v = rad b x s` and, when `v < b`, the right guard (the atom
starting at `v`). -/
noncomputable def rout (b : ℕ) (x : X) (s : ℕ) : ℕ × Option (ℕ × ℕ × P) :=
  (rad A rec b x s, if rad A rec b x s < b then some (A.locate x (rad A rec b x s)) else none)

/-- **The left search result** for the band ending at `v` with left end `a`: the
band's left end `w = bandL a v x` and, when `a < w`, the left guard (the atom
ending at `w`). -/
noncomputable def lout (a v : ℕ) (x : X) : ℕ × Option (ℕ × ℕ × P) :=
  (bandL A rec a v x,
    if a < bandL A rec a v x then some (A.locate x (bandL A rec a v x - 1)) else none)

/-- **The right overshoot charge**: when `v = rad b x s < b`, the square root of the
mass of the atom containing the tick `min (s + 2 (v - s) - 1) (b - 1)`; the last
failed doubling probe of the right search lies in that atom or in a smaller one. -/
noncomputable def ovR (b : ℕ) (x : X) (s : ℕ) : ℝ :=
  if rad A rec b x s < b then
    Real.sqrt (A.mass x (min (s + 2 * (rad A rec b x s - s) - 1) (b - 1)))
  else 0

/-- **The left overshoot charge**: when `a < w = bandL a v x`, the square root of the
mass of the atom containing the tick `max (v - 2 (v - w)) a`. -/
noncomputable def ovL (a v : ℕ) (x : X) : ℝ :=
  if a < bandL A rec a v x then
    Real.sqrt (A.mass x (max (v - 2 * (v - bandL A rec a v x)) a))
  else 0

/-! ## The band outcome -/

/-- The outcome named by the two search results: a blue right guard or a red left
guard is a positive certificate; a band covering the whole subhost `u` is a
negative one; otherwise the band `[w, v)` is erased. -/
def classifyOf (u : State) (ro lo : ℕ × Option (ℕ × ℕ × P)) : Lab :=
  if (match ro.2 with | some g => isBlue (rec g) | none => false) = true then .term true
  else if (match lo.2 with | some g => isRed (rec g) | none => false) = true then .term true
  else if u.1 = lo.1 ∧ ro.1 = u.2 then .term false
  else .erase lo.1 ro.1

/-- **The band outcome** of the atom starting at `s` in the subhost `u = (a, b)`:
with `v = rad b x s` and `w = bandL a v x`, a blue right guard (the atom starting
at `v`) or a red left guard (the atom ending at `w`) is a positive certificate; a
band covering the whole subhost is a negative one; otherwise the band `[w, v)` is
erased.  It is a function of the two search results. -/
noncomputable def classify (u : State) (x : X) (s : ℕ) : Lab :=
  classifyOf rec u (rout A rec u.2 x s) (lout A rec u.1 (rad A rec u.2 x s) x)

/-- The children named by a band outcome: none for a terminal outcome, the two
whole-atom intervals outside the band otherwise. -/
def branch (u : State) : Lab → Option (State × State)
  | .term _ => none
  | .erase w v => some ((u.1, w), (v, u.2))

/-- The primary outcome at a pivot: the band outcome of the pivot atom. -/
noncomputable def primary (u : State) (r : Fin (qLen u)) (x : X) : Lab :=
  classify A rec u x (A.start x (pivot u r))

end MonoidProduct.HiddenAtoms.Cip
