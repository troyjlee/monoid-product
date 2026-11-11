import MonoidProduct.Tropical.LocalQueryCanonical
import QuantumQueryComplexity.Quantum.UniformHasDual

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Bounded-error extraction from the concrete tropical bases

These are operational query bounds in the native full-record oracle model.
They are distinct from the exact two-family factorization statements: the
uniform compiler introduces its universal constant and error `1/3`.
-/

namespace MonoidProduct.Tropical.LocalQuery

open QuantumQueryComplexity

variable {I S X A : Type} [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  [DecidableEq A] [Nonempty A]

/-- Supported clean factors give an operational bounded-error algorithm via
the established cardinality-free extraction, with no alphabet-size term. -/
theorem HasSupportedDual.qQueryOn_upper {read : X → I → S} {f : X → A}
    {support : Set I} {C : ℝ} (h : HasSupportedDual read f support C) (hC : 0 ≤ C) :
    (qQueryOn read f (1 / 3) : ℝ) ≤ uniformExtractionConstant * (1 + C) :=
  qQueryOn_third_le_of_hasDualOn_uniform h.hasDualOn hC

/-- Full canonical width-two products have a bounded-error native query bound
`8192 * (1 + 16√m)` on any finite promise domain and selected original addresses. -/
theorem canonicalWidthTwo_qQueryOn_upper {letter : S → TMat 2}
    (hL : ∀ a, IsUtri (letter a)) {m : ℕ} {e : Fin m → I}
    (he : Function.Injective e) (read : X → I → S) :
    (qQueryOn read (fun x => canonicalWidthTwo letter (fun j => read x (e j)))
      (1 / 3) : ℝ) ≤ uniformExtractionConstant * (1 + 16 * Real.sqrt m) := by
  classical
  exact (supported_canonicalWidthTwo hL he read).qQueryOn_upper (by positivity)

open Classical in
/-- Proper width-three values and canonical one-transition witnesses have a
bounded-error native query bound `8192 * (1 + 32√m)`. No top-entry claim is made. -/
theorem canonicalProperWidthThree_qQueryOn_upper {letter : S → TMat 3}
    (hL : ∀ a, IsUtri (letter a)) {m : ℕ} {e : Fin m → I}
    (he : Function.Injective e) (read : X → I → S) :
    (qQueryOn read (fun x => canonicalProperWidthThree letter (fun j => read x (e j)))
      (1 / 3) : ℝ) ≤ uniformExtractionConstant * (1 + 32 * Real.sqrt m) := by
  classical
  exact (supported_canonicalProperWidthThree hL he read).qQueryOn_upper (by positivity)

end MonoidProduct.Tropical.LocalQuery
