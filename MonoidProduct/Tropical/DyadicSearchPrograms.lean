import MonoidProduct.Tropical.DyadicDescentPrograms
import MonoidProduct.Tropical.DyadicScans
import MonoidProduct.Tropical.DyadicWindowSearchCover
set_option linter.style.header false

/-!
# Instrumented exact-oracle cut searches

Every observation in these finite programs is an explicit query in the
original dyadic tree. Their interpreted outputs and ordered call lists agree
with the previously proved searches and geometric schedules. They supply
exact oracle semantics; the Boolean saturation factors remain separate.
-/

namespace MonoidProduct.DyadicNode

namespace NodeProgram

variable {L : ℕ} {A B : Type}

/-- Sequence finite exact-oracle programs, retaining every call. -/
def bind (program : NodeProgram L A) (next : A → NodeProgram L B) : NodeProgram L B :=
  match program with
  | .pure a => next a
  | .query u branch => .query u fun b => bind (branch b) next

/-- Program sequencing concatenates the two interpreted call lists exactly. -/
theorem run_bind (test : DyadicNode L → Bool) (program : NodeProgram L A)
    (next : A → NodeProgram L B) :
    run test (bind program next) =
      let first := run test program
      let second := run test (next first.1)
      (second.1, first.2 ++ second.2) := by
  induction program with
  | pure a => rfl
  | query u branch ih =>
    simp only [bind, run, ih, List.cons_append]

end NodeProgram

variable {L : ℕ}

/-- Explicit eager child queries followed by the minimality decision. -/
def childrenProgram (u : DyadicNode L) : NodeProgram L (Option (DyadicNode L)) :=
  if h : 0 < u.height then
    .query (u.left h) fun bl =>
      .query (u.right h) fun br => .pure (if !bl && !br then some u else none)
  else .pure none

/-- Child-test output and exact two-query schedule agree with their specifications. -/
theorem run_childrenProgram (test : DyadicNode L → Bool) (u : DyadicNode L) :
    NodeProgram.run test (childrenProgram u) =
      ((if childrenUnmarked test u then some u else none), childTestTrace u) := by
  by_cases hp : 0 < u.height <;>
    simp [childrenProgram, NodeProgram.run, childrenUnmarked, childTestTrace, hp]

/-- First-true search followed immediately by the eager two-child decision.
The first-true search is executed once, rather than recomputed to obtain its trace. -/
def crossingProgramOn : List (DyadicNode L) → NodeProgram L (Option (DyadicNode L))
  | [] => .pure none
  | u :: us => .query u fun answer =>
      if answer then childrenProgram u else crossingProgramOn us

/-- Output and complete ordered trace of the instrumented cut-search loop. -/
theorem run_crossingProgramOn (test : DyadicNode L → Bool) (xs : List (DyadicNode L)) :
    NodeProgram.run test (crossingProgramOn xs) =
      ((match xs.find? test with
        | none => none
        | some u => if childrenUnmarked test u then some u else none),
       firstTestTrace test xs ++ (match xs.find? test with
        | none => []
        | some u => childTestTrace u)) := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    cases ht : test u <;>
      simp [crossingProgramOn, NodeProgram.run, ht, List.find?, firstTestTrace,
        run_childrenProgram, ih]

/-- The public crossing list feeds the explicit exact-node program. -/
def crossingProgram (L c R : ℕ) : NodeProgram L (Option (DyadicNode L)) :=
  crossingProgramOn (crossingNodes L c R)

/-- Both the output and full interpreted trace of the canonical cut program
are the previously verified search and multiplicity-aware schedule. -/
theorem run_crossingProgram (test : DyadicNode L → Bool) (c R : ℕ) :
    NodeProgram.run test (crossingProgram L c R) =
      (scanCrossing test c R, crossingTestTrace test c R) :=
  run_crossingProgramOn test _

/-- The actual interpreted exact-node cut program has square-root test-size
charge at most `10√R`. This is not a quantum implementation of its oracle. -/
theorem crossingProgram_sqrt_bound (test : DyadicNode L → Bool) (c R : ℕ) :
    (((NodeProgram.run test (crossingProgram L c R)).2).map
      (fun u => Real.sqrt ((2 : ℝ) ^ u.height))).sum ≤ 10 * Real.sqrt R := by
  rw [run_crossingProgram]
  exact crossingTestTrace_sqrt_bound test c R


namespace WindowHullSearch

/-- Query every candidate once, then select the least-key true candidate.
Only Boolean oracle answers, not an externally captured test function, enter
the control flow of this explicit program. -/
def selectMinProgram (key : DyadicNode L → ℕ) :
    List (DyadicNode L) → NodeProgram L (Option (DyadicNode L))
  | [] => .pure none
  | u :: us => .query u fun answer =>
      NodeProgram.bind (selectMinProgram key us) fun best =>
        .pure (if answer then match best with
          | none => some u
          | some v => if key u ≤ key v then some u else some v
          else best)

/-- The interpreted selector returns the exact finite minimum and queries
precisely its supplied candidate list, once each and in order. -/
theorem run_selectMinProgram (test : DyadicNode L → Bool) (key : DyadicNode L → ℕ)
    (xs : List (DyadicNode L)) :
    NodeProgram.run test (selectMinProgram key xs) = (selectMin test key xs, xs) := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    simp only [selectMinProgram, NodeProgram.run, NodeProgram.run_bind, ih]
    cases ht : test u <;> cases hs : selectMin test key us <;>
      simp [selectMin, ht, hs]

/-- Canonical first-hull search as a finite exact-oracle program: public
cover computation, one test per tile, then eager left-preferred descent. -/
def firstCoverProgram (L a b : ℕ) : NodeProgram L (Option (DyadicNode L)) :=
  NodeProgram.bind (selectMinProgram lo (publicCover L a b)) fun found =>
    match found with
    | none => .pure none
    | some u => NodeProgram.bind (descendLeftProgram u.height u) fun v => .pure (some v)

/-- The explicit first-hull program has the proved canonical output and
exactly the stated cover-plus-descent call list. -/
theorem run_firstCoverProgram (test : DyadicNode L → Bool) (a b : ℕ) :
    NodeProgram.run test (firstCoverProgram L a b) =
      (firstViaCover test a b, firstCoverTrace test a b) := by
  simp only [firstCoverProgram, NodeProgram.run_bind, run_selectMinProgram]
  cases hs : selectMin test lo (publicCover L a b) with
  | none => simp [firstViaCover, firstCoverTrace, firstCover, hs, NodeProgram.run]
  | some u => simp [firstViaCover, firstCoverTrace, firstCover, hs, NodeProgram.run,
      NodeProgram.run_bind, run_descendLeftProgram]

/-- The interpreted first-hull search charges all exact-node calls with
multiplicity and has geometric charge at most `16√|W|`. -/
theorem firstCoverProgram_sqrt_bound (test : DyadicNode L → Bool) (a b : ℕ) :
    (((NodeProgram.run test (firstCoverProgram L a b)).2).map
      (fun u => Real.sqrt (u.positions.card : ℝ))).sum ≤
        16 * Real.sqrt ((window L a b).card : ℝ) := by
  rw [run_firstCoverProgram]
  exact firstCoverTrace_sqrt_bound test a b

/-- Symmetric last-hull cover-and-descent program, using exact node queries. -/
def lastCoverProgram (L a b : ℕ) : NodeProgram L (Option (DyadicNode L)) :=
  NodeProgram.bind (selectMinProgram (fun u => 2 ^ L - u.hi) (publicCover L a b)) fun found =>
    match found with
    | none => .pure none
    | some u => NodeProgram.bind (descendRightProgram u.height u) fun v => .pure (some v)

/-- The last-hull program agrees in both output and complete ordered calls
with the canonical rightmost search and its geometric trace. -/
theorem run_lastCoverProgram (test : DyadicNode L → Bool) (a b : ℕ) :
    NodeProgram.run test (lastCoverProgram L a b) =
      (lastViaCover test a b, lastCoverTrace test a b) := by
  simp only [lastCoverProgram, NodeProgram.run_bind, run_selectMinProgram]
  cases hs : selectMin test (fun u => 2 ^ L - u.hi) (publicCover L a b) with
  | none => simp [lastViaCover, lastCoverTrace, lastCover, hs, NodeProgram.run]
  | some u => simp [lastViaCover, lastCoverTrace, lastCover, hs, NodeProgram.run,
      NodeProgram.run_bind, run_descendRightProgram]

/-- The interpreted last-hull search has the same `16√|W|` exact-node
geometric charge, with no hidden duplication removed from its call list. -/
theorem lastCoverProgram_sqrt_bound (test : DyadicNode L → Bool) (a b : ℕ) :
    (((NodeProgram.run test (lastCoverProgram L a b)).2).map
      (fun u => Real.sqrt (u.positions.card : ℝ))).sum ≤
        16 * Real.sqrt ((window L a b).card : ℝ) := by
  rw [run_lastCoverProgram]
  exact lastCoverTrace_sqrt_bound test a b

end WindowHullSearch

end MonoidProduct.DyadicNode
