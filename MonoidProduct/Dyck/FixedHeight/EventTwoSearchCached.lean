import MonoidProduct.Dyck.FixedHeight.EventTwoSearchBlock
import MonoidProduct.Stock.ColoredPrefixGeometry
import MonoidProduct.Stock.ColoredPreparationTools

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Cached physical boundary search

`right = false` finds the first zero prefix; `right = true` finds the last
zero suffix. Only the newly exposed half-block is queried. A cached product
is retained on every branch, including erroneous branches.
-/
namespace MonoidProduct.FixedHeight
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.ColoredInversion

/-- The new half-block exposed in a left-to-right or right-to-left scan. -/
def eventTwoHalf (right : Bool) (a m b : ℕ) : M2.Window :=
  if right then ⟨m,b⟩ else ⟨a,m⟩

/-- Cache update respects the physical order of multiplication in either direction. -/
def eventTwoMerge (right : Bool) (cache half : DyckNF 2) : DyckNF 2 :=
  if right then half * cache else cache * half

/-- Which side of a binary bracket contains the desired boundary. -/
def eventTwoGoLeft (right : Bool) (p : DyckNF 2) : Bool :=
  if right then decide (p ≠ DyckNF.zero) else decide (p = DyckNF.zero)

/-- Concrete finite cached search. The redundant fuel permits structural recursion
without imposing any semantic assumption on errors or cached values. -/
noncomputable def eventTwoCachedCore {n : ℕ} (right : Bool) :
    (fuel depth a b : ℕ) → a < b → b ≤ n → DyckNF 2 →
      Preparation (Fin n) M2.LazyLetter (Fin (n+1))
  | 0, _, a, b, hab, hb, _ => Preparation.pure ⟨if right then a else b, by cases right <;> simp <;> omega⟩
  | fuel+1, depth, a, b, hab, hb, cache =>
    if ht : b ≤ a+1 then Preparation.pure ⟨if right then a else b, by cases right <;> simp <;> omega⟩
    else
      let m := (a+b)/2
      have hm : a < m ∧ m < b := prefix_midpoint_bounds (by omega)
      (eventTwoBlock (eventTwoHalf right a m b)
        (by cases right <;> simp [eventTwoHalf] <;> omega) (depth+2)).bind fun half =>
        let merged := eventTwoMerge right cache half
        if eventTwoGoLeft right merged then
          eventTwoCachedCore right fuel (depth+1) a m hm.1 (hm.2.le.trans hb)
            (if right then merged else cache)
        else
          eventTwoCachedCore right fuel (depth+1) m b hm.2 hb
            (if right then cache else merged)

/-- Cached boundary search with enough fuel for every possible physical branch. -/
noncomputable def eventTwoCached {n : ℕ} (right : Bool) (depth a b : ℕ)
    (hab : a < b) (hb : b ≤ n) (cache : DyckNF 2) :
    Preparation (Fin n) M2.LazyLetter (Fin (n+1)) :=
  eventTwoCachedCore right (b-a) depth a b hab hb cache

end MonoidProduct.FixedHeight
