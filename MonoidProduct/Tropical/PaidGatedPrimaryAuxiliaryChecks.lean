import MonoidProduct.Tropical.PaidGatedPrimaryAuxiliary

set_option linter.style.header false

/-! Exact axiom guards and empty-call regressions for combined paid discovery. -/
namespace MonoidProduct.DyadicNode.PaidGatedPrimaryAuxiliaryChecks
open PaidBlockLocator PaidAuxiliaryHistory PaidPrimaryHistory Tropical

-- Both suppressed children return absent labels and execute no query.
example {L N : ℕ} {X : Type} {S : X → DyadicNode L → Prop}
    {h : ∀ x, 0 < hullCount (S x)} (test : DyadicNode L → Bool)
    (q : DyadicNode L) (r : PublicCellSeeds.Seed N) :
    let child : Option (Child S h N) := none
    ((NodeProgram.run test (program child q r)).1,
      (NodeProgram.run test (program child q r)).1) = ((none, none), (none, none)) ∧
      callSupport test (program child q r) ∪ callSupport test (program child q r) = ∅ := by
  simp [program, NodeProgram.run, callSupport]

-- Keeping neighbor answers really refines a descriptor fiber.
example {L : ℕ} (d : Boundary L × Boundary L)
    (a b c : Option (Boundary L) × Option (Boundary L)) (hab : a ≠ b) :
    ((d, a), c) ≠ ((d, b), c) := by
  intro he
  exact hab (congrArg (fun z => z.1.2) he)

-- An absent auxiliary branch contributes exactly zero pointwise and expected charge.
example {L N : ℕ} {X : Type} {S : X → DyadicNode L → Prop}
    {h : ∀ x, 0 < hullCount (S x)} (A : ℝ) (x : X)
    (r : PublicCellSeeds.Seed N) :
    profile (none : Option (Child S h N)) A r x = 0 ∧
      charge (none : Option (Child S h N)) A x = 0 := ⟨rfl, rfl⟩

-- Terminal hosts suppress the actual constructed children, regardless of paid labels.
example {L N lo m : ℕ} {X : Type} {S : X → DyadicNode L → Prop}
    {h : ∀ x, 0 < hullCount (S x)}
    (G : PaidAuxiliaryCalls.RetainedHost S h lo m) (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (c : ℕ) (d : Boundary L × Boundary L) (hm : m ≤ 1) :
    PaidSmallAuxiliary.left G hN i hin c d = none ∧
      PaidSmallAuxiliary.right G hN i hin c d = none := by
  simp [PaidSmallAuxiliary.left, PaidSmallAuxiliary.right,
    PaidSmallAuxiliary.terminal_not_gate hm]

end MonoidProduct.DyadicNode.PaidGatedPrimaryAuxiliaryChecks

/-- info: 'MonoidProduct.DyadicNode.PaidGatedPrimaryAuxiliary.widthFour_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidGatedPrimaryAuxiliary.widthFour_supported

/-- info: 'MonoidProduct.DyadicNode.PaidGatedPrimaryAuxiliary.expected_profile_on_primary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidGatedPrimaryAuxiliary.expected_profile_on_primary
