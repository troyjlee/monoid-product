import MonoidProduct.Tropical.DyadicDescent
set_option linter.style.header false

/-!
# Instrumented exact-node programs for hierarchical descent

The syntax below records explicit Boolean node queries. Its interpreter
returns both an output and the ordered list of oracle calls, including repeated
calls. The two hierarchical descents are implemented as eager programs and
proved to have the earlier outputs and geometric schedules. This is exact
oracle semantics, not a quantum implementation or a compiler-runtime bound.
-/

namespace MonoidProduct.DyadicNode

/-- Finite exact-oracle programs whose only observations are Boolean answers
at nodes of the fixed original dyadic tree. -/
inductive NodeProgram (L : ℕ) (A : Type) where
  | pure : A → NodeProgram L A
  | query : DyadicNode L → (Bool → NodeProgram L A) → NodeProgram L A

namespace NodeProgram

variable {L : ℕ} {A : Type}

/-- Interpret explicit oracle calls and retain their exact ordered trace. -/
def run (test : DyadicNode L → Bool) : NodeProgram L A → A × List (DyadicNode L)
  | .pure a => (a, [])
  | .query u next =>
    let result := run test (next (test u))
    (result.1, u :: result.2)

end NodeProgram

variable {L : ℕ}

/-- The left-first descent as an explicit eager exact-node program. Both
children are queried before the true branch is chosen. -/
def descendLeftProgram : ℕ → (u : DyadicNode L) → NodeProgram L (DyadicNode L)
  | 0, u => .pure u
  | d + 1, u =>
    if h : 0 < u.height then
      .query (u.left h) fun bl =>
        .query (u.right h) fun br =>
          if bl then descendLeftProgram d (u.left h)
          else if br then descendLeftProgram d (u.right h)
          else .pure u
    else .pure u

/-- The instrumented left-first program has exactly the earlier output and
ordered eager test trace, with no appeal to an informal implementation. -/
theorem run_descendLeftProgram (test : DyadicNode L → Bool) (d : ℕ) (u : DyadicNode L) :
    NodeProgram.run test (descendLeftProgram d u) =
      (descendLeft test d u, descentTrace test d u) := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih =>
    by_cases hp : 0 < u.height
    · simp only [descendLeftProgram, descendLeft, descentTrace, dite_eq_left hp,
        NodeProgram.run]
      split
      · rw [ih]
        rfl
      · split
        · rw [ih]
          rfl
        · rfl
    · simp [descendLeftProgram, descendLeft, descentTrace, hp, NodeProgram.run]

/-- All instrumented left-descent query calls have the proved geometric
charge, including their actual multiplicities in the interpreted program. -/
theorem descendLeftProgram_sqrt_bound (test : DyadicNode L → Bool)
    (d : ℕ) (u : DyadicNode L) :
    (((NodeProgram.run test (descendLeftProgram d u)).2).map
      (fun v => Real.sqrt ((2 : ℝ) ^ v.height))).sum ≤
        8 * Real.sqrt ((2 : ℝ) ^ u.height) := by
  rw [run_descendLeftProgram]
  exact descentTrace_sqrt_bound test d u

/-- The right-first descent as an explicit eager exact-node program. -/
def descendRightProgram : ℕ → (u : DyadicNode L) → NodeProgram L (DyadicNode L)
  | 0, u => .pure u
  | d + 1, u =>
    if h : 0 < u.height then
      .query (u.right h) fun br =>
        .query (u.left h) fun bl =>
          if br then descendRightProgram d (u.right h)
          else if bl then descendRightProgram d (u.left h)
          else .pure u
    else .pure u

/-- The instrumented right-first program returns the earlier canonical output
and exactly its eager test trace. -/
theorem run_descendRightProgram (test : DyadicNode L → Bool) (d : ℕ) (u : DyadicNode L) :
    NodeProgram.run test (descendRightProgram d u) =
      (descendRight test d u, descentRightTrace test d u) := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih =>
    by_cases hp : 0 < u.height
    · simp only [descendRightProgram, descendRight, descentRightTrace, dite_eq_left hp,
        NodeProgram.run]
      split
      · rw [ih]
        rfl
      · split
        · rw [ih]
          rfl
        · rfl
    · simp [descendRightProgram, descendRight, descentRightTrace, hp, NodeProgram.run]

/-- The exact interpreted right-first query trace satisfies the same geometric
charge as its left-first counterpart. -/
theorem descendRightProgram_sqrt_bound (test : DyadicNode L → Bool)
    (d : ℕ) (u : DyadicNode L) :
    (((NodeProgram.run test (descendRightProgram d u)).2).map
      (fun v => Real.sqrt ((2 : ℝ) ^ v.height))).sum ≤
        8 * Real.sqrt ((2 : ℝ) ^ u.height) := by
  rw [run_descendRightProgram]
  exact descentRightTrace_sqrt_bound test d u

end MonoidProduct.DyadicNode
