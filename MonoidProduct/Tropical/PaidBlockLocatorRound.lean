import MonoidProduct.Tropical.NodeProgramProfilesClipping

set_option linter.style.header false

/-!
# Paid original-tree two-sided boundary discovery

This is one finite locator round, not a scan of an input-dependent hull list.
The only unknown observations are explicit marking queries in two clipped
midpoint programs. The public separator is `c`; since minimal hull midpoints
are integral when leaves are unmarked, the left answer is strictly before
`c+1` and the right answer is at or after `c+1`. Sentinels are returned only
when in the public window and after the corresponding unknown search fails.
The known last hull is retained as the original node, never renumbered.

The round has charge at most `112 sqrt(b-a)` and composed profile at most
`224 C sqrt(b-a)` from node profiles `C sqrt(size)`. This file does not yet
assert inputwise doubling or a complete physical payload locator.
-/

namespace MonoidProduct.DyadicNode.PaidBlockLocator

open MidpointHullSearch WindowHullSearch

variable {L : ℕ}

/-- A discovered original node or one of the two public physical sentinels. -/
inductive Boundary (L : ℕ) where
  | left
  | hull (u : DyadicNode L)
  | right
  deriving DecidableEq

/-- Doubled original coordinate, retaining exact source-node identity. -/
def Boundary.coordinate : Boundary L → ℕ
  | .left => 0
  | .hull u => midpoint2 u
  | .right => 2 * 2 ^ L

/-- Public left-sentinel fallback; it is unavailable unless the window reaches zero. -/
def leftResult (a : ℕ) : Option (DyadicNode L) → Option (Boundary L)
  | some u => some (.hull u)
  | none => if a = 0 then some .left else none

/-- Public right-sentinel fallback; it is unavailable unless the window reaches the root end. -/
def rightResult (L b : ℕ) : Option (DyadicNode L) → Option (Boundary L)
  | some u => some (.hull u)
  | none => if 2 ^ L ≤ b then some .right else none

/-- Two actual capped midpoint programs, clipped before the retained last
hull's start. No family cardinality, hull enumeration, or oracle is captured. -/
def round (L a c b cut : ℕ) : NodeProgram L (Option (Boundary L) × Option (Boundary L)) :=
  NodeProgram.bind (program true L a (min c cut) (4 * (b - a))) fun left =>
    NodeProgram.bind (program false L c (min b cut) (4 * (b - a))) fun right =>
      .pure (leftResult a left, rightResult L b right)

/-- Exact execution exposes both paid searches and retains all repeated calls. -/
theorem run_round (test : DyadicNode L → Bool) (a c b cut : ℕ) :
    NodeProgram.run test (round L a c b cut) =
      ((leftResult a (search true test a (min c cut) (4 * (b - a))),
        rightResult L b (search false test c (min b cut) (4 * (b - a)))),
       trace true test a (min c cut) (4 * (b - a)) ++
        trace false test c (min b cut) (4 * (b - a))) := by
  simp [round, NodeProgram.run_bind, run_program, NodeProgram.run]

/-- Unmarked leaves imply an integral midpoint for every intrinsic hull. -/
theorem minimal_midpoint_even {S : DyadicNode L → Prop}
    (hleaf : ∀ u, u.height = 0 → ¬ S u) {u : DyadicNode L} (hu : Minimal S u) :
    ∃ m : ℕ, midpoint2 u = 2 * m := by
  have hp := minimal_height_pos hleaf hu
  obtain ⟨h, hh⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u.height ≠ 0)
  refine ⟨(2 * u.prefix + 1) * 2 ^ h, ?_⟩
  simp only [midpoint2, lo, hi, hh, pow_succ]
  ring

/-- On actual minimal hulls, the split at `c` implements strict-left and
inclusive-right ownership at integer pivot `c+1`, including midpoint equality. -/
theorem integer_pivot_ownership {S : DyadicNode L → Prop}
    (hleaf : ∀ u, u.height = 0 → ¬ S u) {u : DyadicNode L} (hu : Minimal S u) (c : ℕ) :
    (midpoint2 u ≤ 2 * c ↔ midpoint2 u < 2 * (c + 1)) ∧
    (2 * c < midpoint2 u ↔ 2 * (c + 1) ≤ midpoint2 u) := by
  obtain ⟨m, hm⟩ := minimal_midpoint_even hleaf hu
  omega

/-- The left component is exactly the last eligible unknown original hull.
The retained clipping label must be the actual last intrinsic hull. -/
theorem left_hull_iff {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    (a c b : ℕ) (hac : a ≤ c) (hcb : c ≤ b) (u : DyadicNode L) :
    (NodeProgram.run test (round L a c b q.lo)).1.1 = some (.hull u) ↔
      UnknownExtreme true S a c (4 * (b - a)) q u := by
  rw [run_round]
  change leftResult a _ = _ ↔ _
  rw [← search_clip_eq_some_iff test hexact hmono hleaf hq true a c
    (4 * (b - a)) (by omega) u]
  cases search true test a (min c q.lo) (4 * (b - a)) <;> simp [leftResult]

/-- The right component is exactly the first eligible unknown original hull. -/
theorem right_hull_iff {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    (a c b : ℕ) (hac : a ≤ c) (hcb : c ≤ b) (u : DyadicNode L) :
    (NodeProgram.run test (round L a c b q.lo)).1.2 = some (.hull u) ↔
      UnknownExtreme false S c b (4 * (b - a)) q u := by
  rw [run_round]
  change rightResult L b _ = _ ↔ _
  rw [← search_clip_eq_some_iff test hexact hmono hleaf hq false c b
    (4 * (b - a)) (by omega) u]
  cases search false test c (min b q.lo) (4 * (b - a)) <;> simp [rightResult]

/-- Exact empty-side semantics after excluding only the actual known last hull. -/
theorem clipped_none_iff {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    (last : Bool) (a b R : ℕ) (hw : b - a ≤ R) :
    search last test a (min b q.lo) R = none ↔
      ¬ ∃ u, Eligible S a b R u ∧ u ≠ q := by
  rw [search_eq_none_iff test hexact hmono hleaf last a (min b q.lo) R
    (by have := min_le_left b q.lo; omega)]
  simp only [eligible_clip_iff hq]

/-- Left sentinel success proves absence of every eligible unknown left hull;
the sentinel is not silently inserted while out of range. -/
theorem left_sentinel_iff {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    (a c b : ℕ) (hac : a ≤ c) (hcb : c ≤ b) :
    (NodeProgram.run test (round L a c b q.lo)).1.1 = some .left ↔
      a = 0 ∧ ¬ ∃ u, Eligible S a c (4 * (b - a)) u ∧ u ≠ q := by
  rw [run_round]
  change leftResult a _ = _ ↔ _
  rw [← clipped_none_iff test hexact hmono hleaf hq true a c
    (4 * (b - a)) (by omega)]
  cases search true test a (min c q.lo) (4 * (b - a)) <;> simp [leftResult]

/-- Right sentinel success proves absence of every eligible unknown right
hull, and explicitly requires the original root endpoint to be in range. -/
theorem right_sentinel_iff {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    (a c b : ℕ) (hac : a ≤ c) (hcb : c ≤ b) :
    (NodeProgram.run test (round L a c b q.lo)).1.2 = some .right ↔
      2 ^ L ≤ b ∧ ¬ ∃ u, Eligible S c b (4 * (b - a)) u ∧ u ≠ q := by
  rw [run_round]
  change rightResult L b _ = _ ↔ _
  rw [← clipped_none_iff test hexact hmono hleaf hq false c b
    (4 * (b - a)) (by omega)]
  cases search false test c (min b q.lo) (4 * (b - a)) <;> simp [rightResult]

/-- The two real search traces have total geometric charge at most
`112 sqrt(b-a)`, retaining every repeated oracle call and the original cap. -/
theorem round_sqrt_bound (test : DyadicNode L → Bool) (a c b cut : ℕ)
    (hac : a ≤ c) (hcb : c ≤ b) :
    (((NodeProgram.run test (round L a c b cut)).2).map
      (fun u => Real.sqrt (u.positions.card : ℝ))).sum ≤
        112 * Real.sqrt ((b - a : ℕ) : ℝ) := by
  rw [run_round]
  simp only [List.map_append, List.sum_append]
  have hl := trace_sqrt_length_bound true test a (min c cut) (4 * (b - a))
  have hr := trace_sqrt_length_bound false test c (min b cut) (4 * (b - a))
  have hsl := Real.sqrt_le_sqrt (Nat.cast_le.mpr
    (show min c cut - a ≤ b - a by have := min_le_left c cut; omega) :
      ((min c cut - a : ℕ) : ℝ) ≤ (b - a : ℕ))
  have hsr := Real.sqrt_le_sqrt (Nat.cast_le.mpr
    (show min b cut - c ≤ b - a by have := min_le_left b cut; omega) :
      ((min b cut - c : ℕ) : ℝ) ≤ (b - a : ℕ))
  have hs : Real.sqrt ((4 * (b - a) : ℕ) : ℝ) = 2 * Real.sqrt ((b - a : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ (4 : ℕ))]
    norm_num only [Nat.cast_ofNat]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hs] at hl hr
  linarith

open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory

/-- Actual exact-history composition on the unchanged physical read map:
node profiles `C sqrt(size)` give the two-boundary output profile
`224 C sqrt(b-a)`. Local factors remain explicit, and no support claim or
unpaid discovery of the retained right-context label is implicit. -/
theorem round_profile {I σ X : Type} [Fintype I] [DecidableEq σ]
    [Fintype X] {read : X → I → σ}
    (test : X → DyadicNode L → Bool) (a c b cut : ℕ)
    (hac : a ≤ c) (hcb : c ≤ b) (C : ℝ) (hC : 0 ≤ C)
    (hnode : NodeProgram.LocalProfiles read (round L a c b cut) test
      (fun u _ => C * Real.sqrt (u.positions.card : ℝ))) :
    HasProfile read (fun x => (NodeProgram.run (test x) (round L a c b cut)).1)
      (fun _ => 224 * C * Real.sqrt ((b - a : ℕ) : ℝ)) := by
  classical
  have h := NodeProgram.profile_run_bound (round L a c b cut) test
    (fun u _ => C * Real.sqrt (u.positions.card : ℝ)) hnode
    (fun _ => C * (112 * Real.sqrt ((b - a : ℕ) : ℝ))) (fun x => by
      rw [List.sum_map_mul_left]
      exact mul_le_mul_of_nonneg_left (round_sqrt_bound (test x) a c b cut hac hcb) hC)
  exact h.mono fun _ => le_of_eq (by ring)

end MonoidProduct.DyadicNode.PaidBlockLocator
