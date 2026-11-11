import MonoidProduct.Tropical.HiddenAtoms.Chan.HiddenMax
import MonoidProduct.Tropical.HiddenAtoms.UnitAtoms

set_option linter.style.header false

/-!
# Regression checks for hidden-atom optimization

* `unit_hiddenMax`: on ordinary unit atoms the hidden maximum is the maximum of
  a score over the letters of a word, at cost `200 (10^7 + 1536) · 2 · √n`.
* `cutChildren_small`: a subhost of mass at most `256` has no cut children (every
  tick is a cut tick), so the recursion stops there.
* `qQueryOn_hiddenMax_le`: the literal native query cap for the hidden maximum.
-/

namespace MonoidProduct.HiddenAtoms.Chan.Checks

open MonoidProduct.HiddenAtoms MonoidProduct.HiddenAtoms.Chan MonoidProduct.HiddenAtoms.NeighborOr
open MonoidProduct.Tropical.ExactHistory

/-- **The maximum of a score over the letters of a word**, through unit atoms. -/
theorem unit_hiddenMax {X S P : Type} [Fintype X] [DecidableEq S] [Inhabited P] {n : ℕ}
    (read : X → Fin n → S) (φ : S → P) (g : ℕ × ℕ × P → Trop) :
    HasProfile read (maxG (unitPartition read φ) g (0, n))
      (fun _ => 200 * (10 ^ 7 * 2 + 2 * (512 + 256) * 2) * Real.sqrt ((n - 0 : ℕ) : ℝ)) := by
  classical
  exact hasProfile_hiddenMax unit_hasLocator (by norm_num) g

/-- A subhost of mass at most `256` has no cut children. -/
theorem cutChildren_small {X P : Type} {A : Partition X P} {u : State} {x : X}
    (hu : valid A u x) (h : rank u ≤ 256) : cutChildren A u x = [] :=
  cutChildren_eq_nil hu h

/-- **A literal native query cap** for the hidden maximum, at error `1/3`. -/
theorem qQueryOn_hiddenMax_le {X P I S : Type} [Fintype X] [DecidableEq P] [Fintype I]
    [DecidableEq I] [Fintype S] [DecidableEq S] {A : Partition X P} {read : X → I → S} {c : ℝ}
    (hloc : A.HasLocator read c) (hc : 0 ≤ c) (g : ℕ × ℕ × P → Trop) :
    (QuantumQueryComplexity.qQueryOn read (maxG A g (A.lo, A.hi)) (1 / 3) : ℝ) ≤
      8192 * (1 + 200 * (10 ^ 7 * c + 2 * (512 + 256) * c) *
        Real.sqrt ((A.hi - A.lo : ℕ) : ℝ)) := by
  classical
  exact QuantumQueryComplexity.qQueryOn_third_le_of_hasDualOn_uniform
    ((hasProfile_hiddenMax hloc hc g).hasDualOn fun _ => le_rfl) (by positivity)

end MonoidProduct.HiddenAtoms.Chan.Checks
