import MonoidProduct.Tropical.PaidShortHost

set_option linter.style.header false

/-! Exact axiom guards and duplicate, rejection, and public-cell regressions. -/
namespace MonoidProduct.DyadicNode.PaidShortHost
open PaidBlockLocator PaidAllDescriptorPayload

-- Empty cell enumeration makes no invented record or positive decision.
example {S : Type} [Fintype S] [DecidableEq S] {L : ℕ}
    (letter : S → TMat 4) (τ : ℝ) (q : DyadicNode L) (lo : ℕ)
    (x : Fin (2 ^ L) → S) : history letter τ q lo 0 x = [] := by simp [history]

example {L : ℕ} (τ : ℝ) : terminalBit τ ([] : List (Record L)) = false := by
  simp [terminalBit, flag]

-- One rejected cell cannot terminate positively.
example {L : ℕ} (τ : ℝ) : terminalBit τ ([none] : List (Record L)) = false := by
  simp [terminalBit, flag]

-- Repeated records of one genuine-shaped block do not create a self edge.
example {L : ℕ} (τ : ℝ) (d : Boundary L × Boundary L) (z : Output L)
    (hd : d.1 ≠ d.2) :
    flag τ [some (d, z), some (d, z)] ↔ PaidTermination.vertex τ z := by
  have hm (a : Boundary L × Boundary L) (w : Output L) :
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
example {S : Type} [Fintype S] [DecidableEq S] {L : ℕ}
    (letter : S → TMat 4) (τ : ℝ) (q : DyadicNode L) (lo m : ℕ)
    (x : Fin (2 ^ L) → S) : (history letter τ q lo m x).length = m := by
  simp [history]

end MonoidProduct.DyadicNode.PaidShortHost

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.RetainedHost.index_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.RetainedHost.index_mem

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.RetainedHost.index_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.RetainedHost.index_lt

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.RetainedHost.contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.RetainedHost.contains

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.RetainedHost.mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.RetainedHost.mass_le

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.RetainedHost.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.RetainedHost.covers

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.atCell_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.atCell_eq

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.supported_atCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.supported_atCell

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.supported_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.supported_history

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.supported_short_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.supported_short_history

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.history_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.history_covers

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.mem_history_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.mem_history_iff

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.descriptor_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.descriptor_adjacent

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.flag_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.flag_correct

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.terminalBit_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.terminalBit_correct

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.supported_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.supported_terminal

