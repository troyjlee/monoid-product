import MonoidProduct.Dyck.M2.ResetFreeProduct
import MonoidProduct.Dyck.M2.ResetTerminalWords

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Total bounded-reset exact product summaries

At each selected reset the two retained-endpoint words cover every active
letter exactly once. Their reset counts add with one pivot. A fixed recursion
budget therefore computes the exact product and count below that budget and
returns overflow on every other input, without a reset-free promise.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity

/-- Overflow, or an exact reset count together with the full normal form. -/
abbrev TerminalSummary := Option (ℕ × DyckNF 2)

/-- Combine exact child summaries and enforce the parent's count cap. -/
def terminalCombine (M : ℕ) : TerminalSummary → TerminalSummary → TerminalSummary
  | some (r, p), some (s, q) => if r + s + 1 < M then some (r + s + 1, p * q) else none
  | _, _ => none

/-- Total capped evaluation, with recursion on a fixed reset budget. -/
def terminalSummary : (M : ℕ) → {n : ℕ} → M2Word n → TerminalSummary
  | 0, _, _ => none
  | M + 1, n, x =>
    match resetWitness (Finset.range n) x with
    | none => some (0, resetFreeProduct x)
    | some p => terminalCombine (M + 1)
        (terminalSummary M (retainedLeftWord x p.1))
        (terminalSummary M (retainedRightWord x p.2.1))

/-- Absence of eligible physical resets means exactly zero reset count. -/
theorem resetCount_eq_zero_of_none {n : ℕ} (x : M2Word n)
    (hn : resetWitness (Finset.range n) x = none) : resetCount x = 0 := by
  have he := (resetWitness_none_iff _ x).1 hn
  unfold resetCount eligibleResetCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact he ⟨i, mem_eligibleResets.mp hi⟩

/-- The capped summary has exact total semantics on all physical words. -/
theorem terminalSummary_eq (M : ℕ) {n : ℕ} (x : M2Word n) :
    terminalSummary M x =
      if resetCount x < M then some (resetCount x, lazyProduct n x) else none := by
  induction M generalizing n with
  | zero => simp [terminalSummary]
  | succ M ih =>
    cases hw : resetWitness (Finset.range n) x with
    | none =>
      have hz := resetCount_eq_zero_of_none x hw
      have hf := resetFreeProduct_correct x ((resetWitness_none_iff _ x).1 hw)
      simp [terminalSummary, hw, hz, hf]
    | some p =>
      have hv := (resetWitness_sound _ x p hw).1
      have hc := resetCount_retained_split x p hv
      have hp := lazyProduct_retained_split x p hv
      simp only [terminalSummary, hw, ih]
      rw [hc, hp]
      split_ifs <;> simp_all [terminalCombine] <;> omega

end MonoidProduct.M2
