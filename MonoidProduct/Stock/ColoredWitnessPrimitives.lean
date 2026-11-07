import MonoidProduct.Stock.ColoredExtrema
import QuantumQueryComplexity.Adaptive

/-!
# Exact indexed-extremum duals for witness transcripts

Retaining the maximum descriptor and its queried record allows additive
adaptive composition. The descriptor is recoverable from the authentic record
and index, so this particular recoding is injective on attained outputs and
costs nothing. No relational witness is inferred from a decision dual.
-/
namespace MonoidProduct.ColoredInversion

open QuantumQueryComplexity
open MonoidProduct.Stock.Optimization

variable {I S A : Type} [Fintype I] [DecidableEq I] [LinearOrder I] [Nonempty I]
  [Fintype S] [DecidableEq S] [Inhabited S] [Fintype A] [LinearOrder A] [Nonempty A]

/-- The indexed maximum descriptor is determined by the authentic extremum record. -/
theorem maximumWithIndex_eq_extremumRecord (value : I → S → A) (x : I → S) :
    maximumWithIndex value x = toLex
      (value (extremumRecord value x).1 (extremumRecord value x).2,
        (extremumRecord value x).1) := by
  have hh : ofLex (maximumWithIndex value x) =
      (value (extremumRecord value x).1 (extremumRecord value x).2,
        (extremumRecord value x).1) := by
    apply Prod.ext
    · exact maximumWithIndex_authentic value x
    · rfl
  exact congrArg toLex hh

/-- Finding the exact extremum and reading its full record costs at most
`50 sqrt(card I)` in the exact dual model. -/
theorem extremumRecord_hasDual (value : I → S → A) :
    HasDual (extremumRecord value) (50 * Real.sqrt (Fintype.card I)) := by
  classical
  have h := (maximumWithIndex_hasDual value).adaptiveCall
    (T := fun o x => x (ofLex o).2)
    (fun o => hasDual_ofCoord (ofLex o).2 id)
  have hc : HasDual (extremumRecord value) (48 * Real.sqrt (Fintype.card I) + 2) :=
    h.ofKer fun x y => by
      constructor
      · intro hh
        exact congrArg (fun z : Lex (A × I) × S => ((ofLex z.1).2, z.2)) hh
      · intro hh
        apply Prod.ext
        · rw [maximumWithIndex_eq_extremumRecord, maximumWithIndex_eq_extremumRecord, hh]
        · exact congrArg (fun z : I × S => z.2) hh
  apply hc.mono
  have hs : 1 ≤ Real.sqrt (Fintype.card I : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  nlinarith

end MonoidProduct.ColoredInversion
