import MonoidProduct.Dyck.Sharp.Bundles
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fin.Tuple.Basic

set_option linter.style.header false

/-!
# Integer amplitudes for the finite Dyck certificate

A machine reads one sign at a time and remembers the height of a central
walk and a finite control state. Its transition is a linear combination of
continuations at the new height. Two copies reading the same sign compute
the Gram matrix of all continuation vectors.
-/

namespace MonoidProduct.DyckSharp.Certificate

/-- A nonnegative integer weighted walk, with heights in [0,9]. -/
structure Machine (α : Type) where
  /-- Terminal amplitude. -/
  stop : ℤ → α → ℕ
  /-- Read one sign and sum over the next states with multiplicity. -/
  row : ℤ → α → Bool → (α → ℕ) → ℕ
  /-- Every row is additive in its continuation. -/
  add : ∀ z a t x y, row z a t (x + y) = row z a t x + row z a t y
  /-- The initial height must be legal. -/
  outside : ∀ z a t x, ¬ (0 ≤ z ∧ z ≤ 9) → row z a t x = 0

namespace Machine

variable {α : Type} (M : Machine α)

/-- The multiplicity assigned to a word by a weighted walk. -/
def run : (n : ℕ) → ℤ → α → Word n → ℕ
  | 0, z, a, _ => M.stop z a
  | n+1, z, a, x => M.row z a (x 0)
      (fun b => run n (z + parenStep (x 0)) b (Fin.tail x))

/-- Unfolding on a word with specified first letter. -/
theorem run_cons {n : ℕ} (z : ℤ) (a : α) (t : Bool) (x : Word n) :
    M.run (n+1) z a (Fin.cons t x) =
      M.row z a t (fun b => M.run n (z + parenStep t) b x) := by
  simp [run]

/-- Tabulate a height function at the ten legal starting heights. Keeping the
indices canonical lets the kernel share identical subcomputations. -/
def tab (f : ℤ → α → α → ℕ) (z : ℤ) : α → α → ℕ :=
  match z with
  | 0 => f 0
  | 1 => f 1
  | 2 => f 2
  | 3 => f 3
  | 4 => f 4
  | 5 => f 5
  | 6 => f 6
  | 7 => f 7
  | 8 => f 8
  | 9 => f 9
  | _ => fun _ _ => 0

/-- One step of the simultaneous walk for fixed first letter. -/
def pair (p : ℤ → α → α → ℕ) (z : ℤ) (a b : α) (t : Bool) : ℕ :=
  M.row z a t (fun i => M.row z b t (fun j => p (z + parenStep t) i j))

/-- Integer dynamic program for inner products of the walk amplitudes. -/
noncomputable def gram : ℕ → ℤ → α → α → ℕ :=
  Nat.rec (fun z a b => M.stop z a * M.stop z b) fun _ g =>
    tab fun z a b => M.pair g z a b false + M.pair g z a b true

/-- A transition sends the zero continuation to zero. -/
theorem row_zero (z : ℤ) (a : α) (t : Bool) : M.row z a t (fun _ => 0) = 0 := by
  have h := M.add z a t 0 0
  rw [add_zero] at h
  change M.row z a t 0 = 0
  omega

end Machine

/-- Weight of a legal step according to the lower endpoint of its edge. -/
def weight (z : ℤ) (t : Bool) : ℕ :=
  match (if t then z - 1 else z) with
  | 0 | 8 => 8
  | 1 | 7 => 9
  | 2 | 3 | 4 | 5 | 6 => 10
  | _ => 0

/-- A negative walk with one adjacent positive walk. The flag records whether
their differing sign has already occurred. -/
def negRow (z : ℤ) (a t : Bool) (x : Bool → ℕ) : ℕ :=
  if 0 ≤ z ∧ z ≤ 9 then
    weight (if a then z + 1 else z - 1) t * x a +
      if a = false ∧ t = true then weight (z - 1) false * x true else 0
  else 0

/-- The negative amplitude machine. -/
def neg : Machine Bool where
  stop z a := if z = 4 ∧ a = true then 1 else 0
  row := negRow
  add z a t x y := by
    unfold negRow
    simp only [Pi.add_apply]
    split_ifs <;> ring
  outside z a t x h := by simp [negRow, h]

/-- Add one more adjacent walk, now with positive total. -/
def posRow (z : ℤ) (a : Bool × Bool) (t : Bool) (x : Bool × Bool → ℕ) : ℕ :=
  if 0 ≤ z ∧ z ≤ 9 then
    neg.row (if a.1 then z - 1 else z + 1) a.2 t (fun i => x (a.1, i)) +
      if a.1 = false ∧ t = false then
        neg.row (z + 1) a.2 true (fun i => x (true, i))
      else 0
  else 0

/-- The positive amplitude machine. -/
def pos : Machine (Bool × Bool) where
  stop z a := if z = 5 ∧ a.1 = true ∧ a.2 = true then 1 else 0
  row := posRow
  add z a t x y := by
    unfold posRow
    simp only [Pi.add_apply]
    have he (z : ℤ) (s u : Bool) :
        neg.row z a.2 s (fun i => x (u, i) + y (u, i)) =
          neg.row z a.2 s (fun i => x (u, i)) + neg.row z a.2 s (fun i => y (u, i)) :=
      neg.add z a.2 s (fun i => x (u, i)) (fun i => y (u, i))
    simp only [he]
    split_ifs <;> ring
  outside z a t x h := by simp [posRow, h]

end MonoidProduct.DyckSharp.Certificate
