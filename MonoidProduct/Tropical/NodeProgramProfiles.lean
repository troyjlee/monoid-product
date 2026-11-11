import MonoidProduct.Tropical.DyadicSearchPrograms
import MonoidProduct.Tropical.ExactHistoryRandom

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Exact-history profiles for explicit dyadic-node programs

A finite `NodeProgram` supplies its own horizon, padded Boolean-answer
transcript and remaining program state. Equal preceding histories select the
same remaining program, hence the same next node. Local factors are needed
only on the inputs reaching that history, on the unchanged physical read map.
The retained transcript costs the pointwise sum of the profiles along the
actual `NodeProgram.run` trace. Only the final output projection costs two.

This is the program-level bridge to `constant.tex`, `lem:transcript`; concrete
node-predicate factors remain explicit hypotheses, not a whole-program bound.
These composition results track load and the fixed read map; they do not
assert support containment for the final vector families.
-/

namespace MonoidProduct.DyadicNode.NodeProgram

open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory
open scoped BigOperators

variable {L : ℕ} {A X : Type}

/-- A finite public bound on the number of calls, including every branch. -/
def horizon : NodeProgram L A → ℕ
  | .pure _ => 0
  | .query _ next => max (horizon (next false)) (horizon (next true)) + 1

/-- Execute one explicit query, or remain in the halted state. -/
def step (test : DyadicNode L → Bool) : NodeProgram L A → NodeProgram L A
  | .pure a => .pure a
  | .query u next => next (test u)

/-- Remaining program after `j` calls; halted executions stay halted. -/
def state (test : DyadicNode L → Bool) (program : NodeProgram L A) : ℕ → NodeProgram L A
  | 0 => program
  | j + 1 => step test (state test program j)

/-- A genuine call records its Boolean answer; a halted stage records `none`. -/
def reply (test : DyadicNode L → Bool) : NodeProgram L A → Option Bool
  | .pure _ => none
  | .query u _ => some (test u)

/-- The next physical-tree node, absent precisely at halted stages. -/
def nextNode : NodeProgram L A → Option (DyadicNode L)
  | .pure _ => none
  | .query u _ => some u

/-- The program's finite padded transcript, with `none` after halting. -/
def answer (program : NodeProgram L A) (test : X → DyadicNode L → Bool)
    (j : Fin program.horizon) (x : X) : Option Bool :=
  reply (test x) (state (test x) program j.val)

/-- Charge the selected node at a genuine call, and charge zero after halting. -/
def charge (cost : DyadicNode L → ℝ) : NodeProgram L A → ℝ
  | .pure _ => 0
  | .query u _ => cost u

/-- The selected stage profile can depend on the input and node. -/
def stageCost (program : NodeProgram L A) (test : X → DyadicNode L → Bool)
    (cost : DyadicNode L → X → ℝ) (j : Fin program.horizon) (x : X) : ℝ :=
  charge (fun u => cost u x) (state (test x) program j.val)

@[simp] theorem state_pure (test : DyadicNode L → Bool) (a : A) (j : ℕ) :
    state test (.pure a) j = .pure a := by
  induction j with
  | zero => rfl
  | succ j ih => simp [state, ih, step]

/-- Shifting the execution clock executes its first transition once. -/
theorem state_succ (test : DyadicNode L → Bool) (program : NodeProgram L A) (j : ℕ) :
    state test program (j + 1) = state test (step test program) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change step test (state test program (j + 1)) =
      step test (state test (step test program) j)
    rw [ih]

@[simp] theorem state_query_succ (test : DyadicNode L → Bool)
    (u : DyadicNode L) (next : Bool → NodeProgram L A) (j : ℕ) :
    state test (.query u next) (j + 1) = state test (next (test u)) j :=
  state_succ test (.query u next) j

/-- A selected continuation has strictly smaller public horizon. -/
theorem horizon_next_lt (u : DyadicNode L) (next : Bool → NodeProgram L A) (b : Bool) :
    horizon (next b) < horizon (.query u next) := by
  cases b <;> simp only [horizon] <;> omega

/-- After the public horizon the remaining state is exactly the returned value. -/
theorem state_of_horizon_le (test : DyadicNode L → Bool) (program : NodeProgram L A)
    (j : ℕ) (hj : program.horizon ≤ j) :
    state test program j = .pure (run test program).1 := by
  induction program generalizing j with
  | pure a => simp [state_pure, run]
  | query u next ih =>
    cases j with
    | zero => simp [horizon] at hj
    | succ j =>
      rw [state_query_succ]
      exact ih (test u) j (by have := horizon_next_lt u next (test u); omega)

/-- Equal replies from the same state select the same continuation. -/
theorem step_eq_of_reply_eq (p : NodeProgram L A) (f g : DyadicNode L → Bool)
    (h : reply f p = reply g p) : step f p = step g p := by
  cases p with
  | pure a => rfl
  | query u next =>
    change some (f u) = some (g u) at h
    simp only [step, Option.some.inj h]

/-- The preceding exact history determines the entire remaining program,
not just its next query. This includes adaptivity and halted states. -/
theorem state_eq_of_preTrans_eq [Fintype X] [DecidableEq X] (program : NodeProgram L A)
    (test : X → DyadicNode L → Bool) {j : ℕ} (hj : j ≤ program.horizon)
    (x y : X)
    (h : preTrans (answer program test) none j x =
      preTrans (answer program test) none j y) :
    state (test x) program j = state (test y) program j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < program.horizon := by omega
    obtain ⟨hpre, hlast⟩ := (preTrans_succ_iff (answer program test) none hj' x y).mpr h
    have hs := ih (by omega) hpre
    simp only [state, hs]
    apply step_eq_of_reply_eq
    simpa only [answer, hs] using hlast

/-- The finite answer transcript determines the returned output. -/
theorem output_eq_of_answer_eq [Fintype X] [DecidableEq X] (program : NodeProgram L A)
    (test : X → DyadicNode L → Bool) (x y : X)
    (h : (fun j => answer program test j x) = (fun j => answer program test j y)) :
    (run (test x) program).1 = (run (test y) program).1 := by
  have hs := state_eq_of_preTrans_eq program test (le_refl program.horizon) x y (by
    funext i
    simpa only [preTrans, i.isLt, ite_true] using congrFun h i)
  rw [state_of_horizon_le _ _ _ le_rfl, state_of_horizon_le _ _ _ le_rfl] at hs
  exact NodeProgram.pure.inj hs

/-- A padded sum of stage charges is exactly the multiplicity-aware cost of
all calls in the interpreted trace, with no absent branch charged. -/
theorem sum_charge_state (program : NodeProgram L A) (test : DyadicNode L → Bool)
    (cost : DyadicNode L → ℝ) (m : ℕ) (hm : program.horizon ≤ m) :
    (∑ j ∈ Finset.range m, charge cost (state test program j)) =
      ((run test program).2.map cost).sum := by
  induction program generalizing m with
  | pure a => simp [state_pure, charge, run]
  | query u next ih =>
    cases m with
    | zero => simp [horizon] at hm
    | succ m =>
      rw [Finset.sum_range_succ']
      simp only [state_query_succ]
      rw [ih (test u) m (by have := horizon_next_lt u next (test u); omega)]
      simp [state, charge, run, add_comm]

/-- The finite transcript's exact stage-profile sum is the actual run trace sum. -/
theorem sum_stageCost (program : NodeProgram L A) (test : X → DyadicNode L → Bool)
    (cost : DyadicNode L → X → ℝ) (x : X) :
    (∑ j, stageCost program test cost j x) =
      ((run (test x) program).2.map (fun u => cost u x)).sum := by
  exact (Fin.sum_univ_eq_sum_range
    (fun j => charge (fun u => cost u x) (state (test x) program j)) program.horizon).trans
      (sum_charge_state program (test x) (fun u => cost u x) program.horizon le_rfl)

section Profiles

variable {I S : Type} [Fintype I] [DecidableEq I] [DecidableEq S]
  [Fintype X] [DecidableEq X] [DecidableEq A]

/-- The exact promise of inputs reaching a given preceding padded history. -/
abbrev HistoryFiber (program : NodeProgram L A) (test : X → DyadicNode L → Bool)
    (j : Fin program.horizon) (t : Fin program.horizon → Option Bool) :=
  Fiber (preTrans (answer program test) none j.val) t

/-- Only node-predicate factors on reaching histories are required. Every
factor queries the original physical positions through `fiberRead read`.
There is no assumed factor for the entire program or its output. -/
def LocalProfiles (read : X → I → S) (program : NodeProgram L A)
    (test : X → DyadicNode L → Bool) (cost : DyadicNode L → X → ℝ) : Prop :=
  ∀ (j : Fin program.horizon) (t : Fin program.horizon → Option Bool) (u : DyadicNode L),
    (∀ z : HistoryFiber program test j t,
      nextNode (state (test z.val) program j.val) = some u) →
    HasProfile (fiberRead read (preTrans (answer program test) none j.val) t)
      (fun z => test z.val u) (fun z => cost u z.val)

/-- Unconditional node factors may be restricted to every reaching history;
this sufficient hypothesis does not change the underlying read map. -/
theorem localProfiles_of_node {read : X → I → S} (program : NodeProgram L A)
    (test : X → DyadicNode L → Bool) (cost : DyadicNode L → X → ℝ)
    (hnode : ∀ u, HasProfile read (fun x => test x u) (cost u)) :
    LocalProfiles read program test cost := by
  intro j t u _
  exact (hnode u).comap Subtype.val

/-- On each preceding-history fiber the next answer has exactly the selected
node profile. Halted and impossible histories use constant zero factors. -/
theorem profile_answer_on_history {read : X → I → S} (program : NodeProgram L A)
    (test : X → DyadicNode L → Bool) (cost : DyadicNode L → X → ℝ)
    (hlocal : LocalProfiles read program test cost)
    (j : Fin program.horizon) (t : Fin program.horizon → Option Bool) :
    HasProfile (fiberRead read (preTrans (answer program test) none j.val) t)
      (fun z => answer program test j z.val) (fun z => stageCost program test cost j z.val) := by
  classical
  by_cases he : Nonempty (HistoryFiber program test j t)
  · obtain ⟨x⟩ := he
    have hs (z : HistoryFiber program test j t) :
        state (test z.val) program j.val = state (test x.val) program j.val :=
      state_eq_of_preTrans_eq program test j.isLt.le z.val x.val
        (z.property.trans x.property.symm)
    cases hx : state (test x.val) program j.val with
    | pure a =>
      have hc := HasProfile.const
        (fiberRead read (preTrans (answer program test) none j.val) t)
        (fun z => answer program test j z.val) (fun z w => by
          simp only [answer, hs, hx, reply])
      exact hc.mono fun z => by simp only [stageCost, hs, hx, charge, le_refl]
    | query u next =>
      have hq := hlocal j t u (fun z => by simp only [hs, hx, nextNode])
      have hr := hq.ofKer (g := fun z => answer program test j z.val) (fun z w => by
        simp only [answer, hs, hx, reply, Option.some.injEq])
      exact hr.mono fun z => by simp only [stageCost, hs, hx, charge, le_refl]
  · have hc := HasProfile.const
      (fiberRead read (preTrans (answer program test) none j.val) t)
      (fun z => answer program test j z.val) (fun z _ => False.elim (he ⟨z⟩))
    exact hc.mono fun z => False.elim (he ⟨z⟩)

/-- Retain the actual finite program transcript. Its profile is exactly the
sum of selected node profiles along `run`, including repeated calls. -/
theorem profile_transcript_of_local {read : X → I → S} (program : NodeProgram L A)
    (test : X → DyadicNode L → Bool) (cost : DyadicNode L → X → ℝ)
    (hlocal : LocalProfiles read program test cost) :
    HasProfile read (fun x j => answer program test j x)
      (fun x => ((run (test x) program).2.map (fun u => cost u x)).sum) := by
  have h := profile_transcript (answer program test) none (stageCost program test cost)
    (profile_answer_on_history program test cost hlocal)
  exact h.mono fun x => (sum_stageCost program test cost x).le

/-- The full explicit program has twice its actual trace profile. All history
is retained until this single final output mask, independently of depth. -/
theorem profile_run_of_local {read : X → I → S} (program : NodeProgram L A)
    (test : X → DyadicNode L → Bool) (cost : DyadicNode L → X → ℝ)
    (hlocal : LocalProfiles read program test cost) :
    HasProfile read (fun x => (run (test x) program).1)
      (fun x => 2 * ((run (test x) program).2.map (fun u => cost u x)).sum) :=
  (profile_transcript_of_local program test cost hlocal).output _
    (output_eq_of_answer_eq program test)

/-- A convenient corollary from explicit individual node-predicate profiles;
the bound is still the input's selected trace, not a worst-case tree sum. -/
theorem profile_run_of_node {read : X → I → S} (program : NodeProgram L A)
    (test : X → DyadicNode L → Bool) (cost : DyadicNode L → X → ℝ)
    (hnode : ∀ u, HasProfile read (fun x => test x u) (cost u)) :
    HasProfile read (fun x => (run (test x) program).1)
      (fun x => 2 * ((run (test x) program).2.map (fun u => cost u x)).sum) :=
  profile_run_of_local program test cost (localProfiles_of_node program test cost hnode)

/-- Any pointwise envelope of the selected trace gives a final-output profile,
with one factor two and no per-stage amplification. -/
theorem profile_run_bound {read : X → I → S} (program : NodeProgram L A)
    (test : X → DyadicNode L → Bool) (cost : DyadicNode L → X → ℝ)
    (hlocal : LocalProfiles read program test cost) (T : X → ℝ)
    (hbudget : ∀ x, ((run (test x) program).2.map (fun u => cost u x)).sum ≤ T x) :
    HasProfile read (fun x => (run (test x) program).1) (fun x => 2 * T x) :=
  (profile_run_of_local program test cost hlocal).mono fun x =>
    mul_le_mul_of_nonneg_left (hbudget x) (by norm_num)

/-- Public random seeds average actual run traces. Programs may have different
finite horizons; every seed must return the same exact output. No worst-case
over seeds or additional masking factor is introduced. -/
theorem profile_publicSeed_run {R O : Type} [Fintype R] [DecidableEq O]
    {read : X → I → S} (program : R → NodeProgram L A)
    (test : R → X → DyadicNode L → Bool) (cost : R → DyadicNode L → X → ℝ)
    (p : R → ℝ) (hp : ∀ r, 0 ≤ p r) (hprob : ∑ r, p r = 1)
    (g : X → O) (decode : R → A → O)
    (hlocal : ∀ r, LocalProfiles read (program r) (test r) (cost r))
    (hexact : ∀ r x, decode r (run (test r x) (program r)).1 = g x) :
    HasProfile read g (fun x => 2 * ∑ r, p r *
      ((run (test r x) (program r)).2.map (fun u => cost r u x)).sum) := by
  have hseed (r : R) : HasProfile read g (fun x => 2 *
      ((run (test r x) (program r)).2.map (fun u => cost r u x)).sum) := by
    apply (profile_transcript_of_local (program r) (test r) (cost r) (hlocal r)).output g
    intro x y hxy
    rw [← hexact r x, ← hexact r y, output_eq_of_answer_eq (program r) (test r) x y hxy]
  apply (HasProfile.average p hp hprob _ hseed).mono
  intro x
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ => le_of_eq (by ring)

end Profiles

end MonoidProduct.DyadicNode.NodeProgram
