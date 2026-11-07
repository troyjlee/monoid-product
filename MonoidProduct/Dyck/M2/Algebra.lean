import MonoidProduct.Dyck.Monoid.Reduce
import Mathlib.Data.List.OfFn

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# The four-letter code and singleton contexts for `M₂`

The lazy alphabet is `Option Bool`: `none` is identity, `some false` is up,
and `some true` is down. Every element of `DyckNF 2` has a representative
of at most four letters. Nine zero tests in fixed singleton contexts recover
its entire partial action, hence the element itself.
-/

namespace MonoidProduct.M2

abbrev LazyLetter := Option Bool

/-- Interpret the lazy alphabet in the height-two transition monoid. -/
def lazyLetter : LazyLetter → DyckNF 2
  | none => 1
  | some b => dyckLetter 2 b

/-- Ordered evaluation of a lazy word. -/
def lazyProduct (n : ℕ) (x : Fin n → LazyLetter) : DyckNF 2 :=
  orderedProd fun i => lazyLetter (x i)

/-- The lazy zero predicate, equivalent to the span-three predicate. -/
def lazyZero (n : ℕ) (x : Fin n → LazyLetter) : Bool :=
  decide (lazyProduct n x = DyckNF.zero)

/-- Deleting identity letters does not change the product. -/
theorem lazy_eval_erase (xs : List LazyLetter) :
    (xs.map lazyLetter).prod = ((xs.filterMap id).map (dyckLetter 2)).prod := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [lazyLetter, ih]

/-- The paper's representatives, before padding to four slots. -/
def shortCode : DyckNF 2 → List Bool
  | .zero => [false, false, false]
  | .live t =>
    if t.a + t.b = 0 then []
    else if t.a + t.b = 1 then
      if t.e = 1 then [false]
      else if t.e = -1 then [true]
      else if t.a = 0 then [false, true] else [true, false]
    else
      let j := ((t.a : ℤ) + t.e).toNat
      if t.a ≤ j then
        List.replicate t.a true ++ [false, false] ++ List.replicate (2 - j) true
      else
        List.replicate (2 - t.a) false ++ [true, true] ++ List.replicate j false

set_option maxRecDepth 10000 in
/-- Every representative uses at most four nonidentity letters. -/
theorem shortCode_length : ∀ x : DyckNF 2, (shortCode x).length ≤ 4 := by
  decide

/-- Pad the representative on the right with lazy identity letters. -/
def code (x : DyckNF 2) (j : Fin 4) : LazyLetter :=
  (shortCode x)[j.val]?

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
-- Exhaustive kernel reduction checks all fifteen finite normal forms.
/-- Exact evaluation of each of the fifteen four-slot representatives. -/
theorem code_product : ∀ x : DyckNF 2, lazyProduct 4 (code x) = x := by
  decide

/-- A singleton partial map taking height `i` to height `j`. -/
def singleton (i j : Fin 3) : DyckNF 2 :=
  .live ⟨i.val, 2 - i.val, (j.val : ℤ) - i.val,
    by have := i.isLt; omega, by omega, by have := i.isLt; have := j.isLt; omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
-- Exhaustive kernel reduction checks all fifteen finite normal forms.
/-- A nonzero context records exactly one entry of the partial action. -/
theorem singleton_context : ∀ (p : DyckNF 2) (i j : Fin 3),
    singleton 0 i * p * singleton j 0 ≠ DyckNF.zero ↔
      p.toEnd.run (some i) = some j := by
  decide

/-- Nine zero bits record the complete partial map. -/
def zeroProfile (p : DyckNF 2) (ij : Fin 3 × Fin 3) : Bool :=
  decide (singleton 0 ij.1 * p * singleton ij.2 0 = DyckNF.zero)

/-- Singleton contexts distinguish every pair of monoid elements. -/
theorem zeroProfile_injective : Function.Injective zeroProfile := by
  intro p q hpq
  apply DyckNF.toEnd_injective
  apply ThenEnd.ext
  intro s
  cases s with
  | none => simp
  | some i =>
    have hentry (j : Fin 3) : p.toEnd.run (some i) = some j ↔
        q.toEnd.run (some i) = some j := by
      rw [← singleton_context p i j, ← singleton_context q i j]
      have h := congrFun hpq (i, j)
      exact not_congr (by simpa only [zeroProfile, decide_eq_decide] using h)
    cases hp : p.toEnd.run (some i) with
    | none =>
      cases hq : q.toEnd.run (some i) with
      | none => rfl
      | some j => exact False.elim (by simpa [hp] using (hentry j).2 hq)
    | some j => exact (hentry j).1 hp |>.symm

end MonoidProduct.M2
