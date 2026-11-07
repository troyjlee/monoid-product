import MonoidProduct.Dyck.FixedHeight.GeneralEventSearchBlock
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
def generalEventHalf (right : Bool) (a m b : ℕ) : M2.Window :=
  if right then ⟨m,b⟩ else ⟨a,m⟩

/-- Cache update respects the physical order of multiplication in either direction. -/
def generalEventMerge {q : ℕ} (right : Bool) (cache half : DyckNF q) : DyckNF q :=
  if right then half * cache else cache * half

/-- Which side of a binary bracket contains the desired boundary. -/
def generalEventGoLeft {q : ℕ} (right : Bool) (p : DyckNF q) : Bool :=
  if right then decide (p ≠ DyckNF.zero) else decide (p = DyckNF.zero)

/-- Concrete finite cached search. The redundant fuel permits structural recursion
without imposing any semantic assumption on errors or cached values. -/
noncomputable def generalEventCachedCore {q : ℕ} (F : NativeBlockFamily q) {n : ℕ} (right : Bool) :
    (fuel depth a b : ℕ) → a < b → b ≤ n → DyckNF q →
      Preparation (Fin n) M2.LazyLetter (Fin (n+1))
  | 0, _, a, b, hab, hb, _ => Preparation.pure ⟨if right then a else b, by cases right <;> simp <;> omega⟩
  | fuel+1, depth, a, b, hab, hb, cache =>
    if ht : b ≤ a+1 then Preparation.pure ⟨if right then a else b, by cases right <;> simp <;> omega⟩
    else
      let m := (a+b)/2
      have hm : a < m ∧ m < b := prefix_midpoint_bounds (by omega)
      (F.block (generalEventHalf right a m b)
        (by cases right <;> simp [generalEventHalf] <;> omega) (depth+2)).bind fun half =>
        let merged := generalEventMerge right cache half
        if generalEventGoLeft right merged then
          generalEventCachedCore F right fuel (depth+1) a m hm.1 (hm.2.le.trans hb)
            (if right then merged else cache)
        else
          generalEventCachedCore F right fuel (depth+1) m b hm.2 hb
            (if right then cache else merged)

/-- Cached boundary search with enough fuel for every possible physical branch. -/
noncomputable def generalEventCached {q : ℕ} (F : NativeBlockFamily q) {n : ℕ} (right : Bool) (depth a b : ℕ)
    (hab : a < b) (hb : b ≤ n) (cache : DyckNF q) :
    Preparation (Fin n) M2.LazyLetter (Fin (n+1)) :=
  generalEventCachedCore F right (b-a) depth a b hab hb cache

end MonoidProduct.FixedHeight
