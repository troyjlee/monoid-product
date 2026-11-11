import MonoidProduct.Tropical.ParametricShortHost

set_option linter.style.header false

/-! Exact axiom guards and duplicate, rejection, and public-cell regressions. -/
namespace MonoidProduct.DyadicNode.ParametricShortHost
open Tropical.LocalQuery.WidthParametricPayload
variable {S : Type} [Fintype S] [DecidableEq S] {k : ℕ} (H : SmallerOutput S k)
open PaidBlockLocator ParametricPaidHistoryFullBlocks

-- Empty cell enumeration makes no invented record or positive decision.
example {L : ℕ}
    (letter : S → TMat (k + 4)) (τ : ℝ) (q : DyadicNode L) (lo : ℕ)
    (x : Fin (2 ^ L) → S) : history H letter τ q lo 0 x = [] := by simp [history]

example {L : ℕ} (τ : ℝ) : terminalBit H τ ([] : List (Record H L)) = false := by
  simp [terminalBit, flag]

-- One rejected cell cannot terminate positively.
example {L : ℕ} (τ : ℝ) : terminalBit H τ ([none] : List (Record H L)) = false := by
  simp [terminalBit, flag]

-- Repeated records of one genuine-shaped block do not create a self edge.
example {L : ℕ} (τ : ℝ) (d : Boundary L × Boundary L) (z : Output H L)
    (hd : d.1 ≠ d.2) :
    flag H τ [some (d, z), some (d, z)] ↔ ParametricTerminationBlocks.vertex H τ z := by
  have hm (a : Boundary L × Boundary L) (w : Output H L) :
      some (a, w) ∈ [some (d, z), some (d, z)] ↔ a = d ∧ w = z := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self,
      Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro (⟨a, w, hw, hv⟩ | ⟨a, b, w, v, hw, hv, he, _⟩)
    · obtain ⟨rfl, rfl⟩ := (hm a w).mp hw
      exact hv
    · obtain ⟨rfl, rfl⟩ := (hm a w).mp hw
      obtain ⟨rfl, rfl⟩ := (hm b v).mp hv
      exact False.elim (hd he.symm)
  · intro hv
    exact Or.inl ⟨d, z, List.mem_cons_self, hv⟩

-- Enumeration retains every public cell, including repeated block records.
example {L : ℕ}
    (letter : S → TMat (k + 4)) (τ : ℝ) (q : DyadicNode L) (lo m : ℕ)
    (x : Fin (2 ^ L) → S) : (history H letter τ q lo m x).length = m := by
  simp [history]

end MonoidProduct.DyadicNode.ParametricShortHost






/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.atCell_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.atCell_eq

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.supported_atCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.supported_atCell

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.supported_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.supported_history

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.supported_short_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.supported_short_history

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.history_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.history_covers

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.mem_history_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.mem_history_iff

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.descriptor_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.descriptor_adjacent

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.flag_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.flag_correct

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.terminalBit_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.terminalBit_correct

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.supported_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.supported_terminal

