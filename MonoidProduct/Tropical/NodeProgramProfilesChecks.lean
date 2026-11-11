import MonoidProduct.Tropical.NodeProgramProfilesBounds
import MonoidProduct.Tropical.NodeProgramProfilesMidpoint

set_option linter.style.header false

/-! Constructive regression checks for the explicit-program transcript bridge. -/

namespace MonoidProduct.DyadicNode.NodeProgram.Checks

open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory
open scoped BigOperators

/-- A direct physical read has explicit scalar factors, supported only at `q`. -/
private def queryDual {I S X : Type} [Fintype I] [DecidableEq I]
    [DecidableEq S] [Fintype X] (read : X → I → S) (q : I) :
    DualPairOn read Unit (fun x => read x q) where
  u _ i _ := if i = q then 1 else 0
  v _ i _ := if i = q then 1 else 0
  constraint x y := by
    rw [Finset.sum_eq_single q]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hq
      exact False.elim (hq (Finset.mem_univ q))

private theorem queryProfile {I S X : Type} [Fintype I]
    [DecidableEq S] [Fintype X]
    (read : X → I → S) (q : I) :
    HasProfile read (fun x => read x q) (fun _ => 1) := by
  classical
  refine ⟨Unit, inferInstance, queryDual read q, ?_, ?_⟩ <;>
    intro x <;> simp [queryDual, mul_ite]

private abbrev Bits := Fin 2 → Bool

private def leftNode : DyadicNode 1 := ⟨0, 0, by decide, by decide⟩
private def rightNode : DyadicNode 1 := ⟨0, 1, by decide, by decide⟩
private def address (u : DyadicNode 1) : Fin 2 := ⟨u.prefix % 2, Nat.mod_lt _ (by decide)⟩
private def oracle (x : Bits) (u : DyadicNode 1) : Bool := x (address u)

private def branch : NodeProgram 1 Bool :=
  .query leftNode fun b => if b then .query rightNode fun z => .pure z else .pure false

/-- The second bit is charged only when its query is actually reached. This
profile is deliberately invalid for the second-bit predicate globally. -/
private def conditionalCost (u : DyadicNode 1) (x : Bits) : ℝ :=
  if u.prefix = 1 then (if x 0 then 1 else 0) else 1

private theorem branch_local : LocalProfiles (id : Bits → Fin 2 → Bool)
    branch oracle conditionalCost := by
  intro j t u hselected
  have hc (z : HistoryFiber branch oracle j t) : conditionalCost u z.val = 1 := by
    have hu := hselected z
    have hj : j.val = 0 ∨ j.val = 1 := by
      have hj := j.isLt
      norm_num [branch, horizon] at hj
      omega
    rcases hj with hj | hj
    · simp only [hj, state, branch, nextNode, Option.some.injEq] at hu
      rw [← hu]
      norm_num [conditionalCost, leftNode]
    · change nextNode (state (oracle z.val) branch j.val) = some u at hu
      simp only [hj] at hu
      cases hb : z.val 0 with
      | false =>
        simp [state, step, branch, oracle, address, leftNode, hb, nextNode] at hu
      | true =>
        have hh : rightNode = u := by
          simpa [state, step, branch, oracle, address, leftNode, hb, nextNode] using hu
        rw [← hh]
        simp [conditionalCost, rightNode, hb]
  have hq := queryProfile
    (fiberRead (id : Bits → Fin 2 → Bool) (preTrans (answer branch oracle) none j.val) t)
    (address u)
  exact hq.mono fun z => (hc z).symm.le

/-- A genuinely adaptive program gets profile 2 or 4 from explicit physical
one-query factors that are valid only on its reaching history fibers. -/
example : HasProfile (id : Bits → Fin 2 → Bool) (fun x => x 0 && x 1)
    (fun x => 2 * (1 + if x 0 then 1 else 0)) := by
  have h := profile_run_of_local branch oracle conditionalCost branch_local
  have hr := h.ofKer (g := fun x : Bits => x 0 && x 1) (fun x y => by
    cases hx : x 0 <;> cases hy : y 0 <;>
      simp [branch, run, oracle, address, leftNode, rightNode, hx, hy])
  exact hr.mono fun x => by
    cases hx : x 0 <;>
      simp [branch, run, oracle, address, leftNode, rightNode, conditionalCost, hx]

/-- The padded second answer is absent on the halted branch. -/
example (x : Bits) (hx : x 0 = false) :
    answer branch oracle ⟨1, by decide⟩ x = none := by
  simp [answer, branch, state, step, reply, oracle, address, leftNode, hx]

/-- On the live branch the second answer is the second physical bit. -/
example (x : Bits) (hx : x 0 = true) :
    answer branch oracle ⟨1, by decide⟩ x = some (x 1) := by
  simp [answer, branch, state, step, reply, oracle, address, leftNode, rightNode, hx]

private def repeatQuery : NodeProgram 1 Bool :=
  .query leftNode fun _ => .query leftNode fun b => .pure b

/-- Repeated calls are retained with multiplicity, even when the exact
second answer is redundant. This trace has two charges and one final mask. -/
example : HasProfile (id : Bits → Fin 2 → Bool) (fun x => x 0) (fun _ => 4) := by
  have h := profile_run_of_node repeatQuery oracle (fun _ _ => 1)
    (fun u => queryProfile id (address u))
  have hr := h.ofKer (g := fun x : Bits => x 0) (fun x y => by
    simp [repeatQuery, run, oracle, address, leftNode])
  exact hr.mono fun x => by norm_num [repeatQuery, run]

/-- A zero-query program has a zero-dimensional transcript and zero cost,
even when its output type is infinite. -/
example : HasProfile (id : Bits → Fin 2 → Bool) (fun _ => (7 : ℕ)) (fun _ => 0) := by
  have h := profile_run_of_node (.pure 7 : NodeProgram 1 ℕ) oracle (fun _ _ => 1)
    (fun u => queryProfile id (address u))
  simpa [run] using h

/-- A genuine descent is instantiated with concrete physical one-query
factors, not an assumed whole-descent solution. -/
example (d : ℕ) (u : DyadicNode 1) :
    HasProfile (id : Bits → Fin 2 → Bool) (fun x => descendLeft (oracle x) d u)
      (fun _ => 16 * Real.sqrt ((2 : ℝ) ^ u.height)) := by
  have hn (v : DyadicNode 1) : HasProfile (id : Bits → Fin 2 → Bool)
      (fun x => oracle x v) (fun _ => Real.sqrt ((2 : ℝ) ^ v.height)) := by
    apply (queryProfile id (address v)).mono
    intro x
    have hp : (1 : ℝ) ≤ (2 : ℝ) ^ v.height := one_le_pow₀ (by norm_num)
    simpa using Real.sqrt_le_sqrt hp
  have h := descendLeftProgram_profile oracle d u 1 (by norm_num)
    (localProfiles_of_node (descendLeftProgram d u) oracle
      (fun v _ => 1 * Real.sqrt ((2 : ℝ) ^ v.height)) (fun v => by simpa using hn v))
  simpa using h

private def seeded (r : Bool) : NodeProgram 1 Bool :=
  if r then repeatQuery else .query leftNode fun b => .pure b

/-- Nonuniform public seeds with different horizons pay the expected trace
length, not the longest branch: two calls with probability 1/4 and one call
with probability 3/4 give final profile 5/2. -/
example : HasProfile (id : Bits → Fin 2 → Bool) (fun x => x 0) (fun _ => 5 / 2) := by
  have h := profile_publicSeed_run seeded (fun _ => oracle) (fun _ _ _ => 1)
    (fun r => if r then (1 / 4 : ℝ) else 3 / 4)
    (by intro r; cases r <;> norm_num) (by norm_num)
    (fun x : Bits => x 0) (fun _ b => b)
    (fun r => localProfiles_of_node (seeded r) oracle (fun _ _ => 1)
      (fun u => queryProfile id (address u)))
    (by intro r x; cases r <;> simp [seeded, repeatQuery, run, oracle, address, leftNode])
  exact h.mono fun x => by norm_num [seeded, repeatQuery, run]

end MonoidProduct.DyadicNode.NodeProgram.Checks

#print axioms MonoidProduct.DyadicNode.NodeProgram.state_eq_of_preTrans_eq
#print axioms MonoidProduct.DyadicNode.NodeProgram.state_of_horizon_le
#print axioms MonoidProduct.DyadicNode.NodeProgram.output_eq_of_answer_eq
#print axioms MonoidProduct.DyadicNode.NodeProgram.sum_stageCost
#print axioms MonoidProduct.DyadicNode.NodeProgram.profile_answer_on_history
#print axioms MonoidProduct.DyadicNode.NodeProgram.profile_transcript_of_local
#print axioms MonoidProduct.DyadicNode.NodeProgram.profile_run_of_local
#print axioms MonoidProduct.DyadicNode.NodeProgram.profile_run_of_node
#print axioms MonoidProduct.DyadicNode.NodeProgram.profile_publicSeed_run
#print axioms MonoidProduct.DyadicNode.crossingProgram_profile
#print axioms MonoidProduct.DyadicNode.descendLeftProgram_profile
#print axioms MonoidProduct.DyadicNode.descendRightProgram_profile
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.firstCoverProgram_profile
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.lastCoverProgram_profile

#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.program_four_width_profile
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.saturation_program_four_width_profile
