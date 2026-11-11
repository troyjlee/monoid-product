import MonoidProduct.Tropical.PaidCanonicalContext

set_option linter.style.header false

/-! Exact axiom guards and total-branch regressions for rich right contexts. -/
namespace MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context
open DyadicNode

-- An absent label returns no made-up child or tail transcript.
example {S : Type} [Fintype S] [DecidableEq S] {L : ℕ}
    (letter : S → TMat 4) (τ : ℝ) (x : Fin (2 ^ L) → S) :
    payload letter τ none x = none := rfl

-- Public leaf claims are rejected, not treated as saturated children.
example {S : Type} [Fintype S] [DecidableEq S] {L : ℕ}
    (letter : S → TMat 4) (τ : ℝ) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) (h : u.height = 0) :
    hull letter τ u x = ([], none) := by
  simp [hull, h]

-- Both actual child addresses and their full shorter records survive.
example {S : Type} [Fintype S] [DecidableEq S] {L : ℕ}
    (letter : S → TMat 4) (τ : ℝ) (u : DyadicNode L)
    (h : 0 < u.height) (x : Fin (2 ^ L) → S) :
    (hull letter τ u x).1 =
      [packedTile letter τ (u.left h) x, packedTile letter τ (u.right h) x] := by
  simp [hull, h]

-- The final tail is the original ordered cover, including an empty final tail.
example {S : Type} [Fintype S] [DecidableEq S] {L : ℕ}
    (letter : S → TMat 4) (τ : ℝ) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) :
    (payload letter τ (some u) x).map (fun p => p.1.2.1) =
      some ((orderedCover L u.hi (2 ^ L)).map (fun v => packedTile letter τ v x)) := rfl

end MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.hull_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.hull_matrix

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.payload_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.payload_matrix

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.payload_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.payload_interval

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.payload_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.payload_none_iff

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_hull

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_payload

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_context

