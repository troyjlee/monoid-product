import MonoidProduct.Tropical.NodeProgramProfiles
import MonoidProduct.Tropical.ExactHistorySupport
import MonoidProduct.Tropical.LocalQueryBase

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Original-coordinate supported clean factors for finite adaptive node programs. -/
namespace MonoidProduct.DyadicNode.NodeProgram
open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory
open scoped BigOperators
variable {L : ℕ} {A X I S : Type} [Fintype I] [DecidableEq I] [DecidableEq S]
  [Fintype X] [DecidableEq X] [DecidableEq A]

/-- Physical support of the next query; halted calls have empty support. -/
def nodeSupport (support : DyadicNode L → Set I) : NodeProgram L A → Set I
  | .pure _ => ∅
  | .query u _ => support u

/-- Original addresses selected by a genuine stage on the given input. -/
def stageSupport (program : NodeProgram L A) (test : X → DyadicNode L → Bool)
    (support : DyadicNode L → X → Set I) (j : Fin program.horizon) (x : X) : Set I :=
  nodeSupport (fun u => support u x) (state (test x) program j.val)

/-- Only node-predicate factors on reaching histories are required. Every
factor queries the original physical positions through `fiberRead read`.
There is no assumed factor for the entire program or its output. -/
def LocalSupportedProfiles (read : X → I → S) (program : NodeProgram L A)
    (test : X → DyadicNode L → Bool) (cost : DyadicNode L → X → ℝ)
    (support : DyadicNode L → X → Set I) : Prop :=
  ∀ (j : Fin program.horizon) (t : Fin program.horizon → Option Bool) (u : DyadicNode L),
    (∀ z : HistoryFiber program test j t,
      nextNode (state (test z.val) program j.val) = some u) →
    HasSupportedProfile (fiberRead read (preTrans (answer program test) none j.val) t)
      (fun z => test z.val u) (fun z => support u z.val) (fun z => cost u z.val)

/-- Unconditional node factors may be restricted to every reaching history;
this sufficient hypothesis does not change the underlying read map. -/
theorem localSupportedProfiles_of_node {read : X → I → S} (program : NodeProgram L A)
    (test : X → DyadicNode L → Bool) (cost : DyadicNode L → X → ℝ)
    (support : DyadicNode L → X → Set I)
    (hnode : ∀ u, HasSupportedProfile read (fun x => test x u) (support u) (cost u)) :
    LocalSupportedProfiles read program test cost support := by
  intro j t u _
  exact (hnode u).comap Subtype.val

/-- On each preceding-history fiber the next answer has exactly the selected
node profile. Halted and impossible histories use constant zero factors. -/
theorem supported_answer_on_history {read : X → I → S} (program : NodeProgram L A)
    (test : X → DyadicNode L → Bool) (cost : DyadicNode L → X → ℝ)
    (support : DyadicNode L → X → Set I)
    (hlocal : LocalSupportedProfiles read program test cost support)
    (j : Fin program.horizon) (t : Fin program.horizon → Option Bool) :
    HasSupportedProfile (fiberRead read (preTrans (answer program test) none j.val) t)
      (fun z => answer program test j z.val) (fun z => stageSupport program test support j z.val)
      (fun z => stageCost program test cost j z.val) := by
  classical
  by_cases he : Nonempty (HistoryFiber program test j t)
  · obtain ⟨x⟩ := he
    have hs (z : HistoryFiber program test j t) :
        state (test z.val) program j.val = state (test x.val) program j.val :=
      state_eq_of_preTrans_eq program test j.isLt.le z.val x.val
        (z.property.trans x.property.symm)
    cases hx : state (test x.val) program j.val with
    | pure a =>
      have hc := HasSupportedProfile.const
        (fiberRead read (preTrans (answer program test) none j.val) t)
        (fun z => answer program test j z.val) (fun z w => by
          simp only [answer, hs, hx, reply]) (fun z => stageSupport program test support j z.val)
      exact hc.mono (fun z => by simp only [stageCost, hs, hx, charge, le_refl])
        (fun _ => Set.Subset.refl _)
    | query u next =>
      have hq := hlocal j t u (fun z => by simp only [hs, hx, nextNode])
      have hr := hq.ofKer (g := fun z => answer program test j z.val) (fun z w => by
        simp only [answer, hs, hx, reply, Option.some.injEq])
      exact hr.mono (fun z => by simp only [stageCost, hs, hx, charge, le_refl])
        (fun z => by simp only [stageSupport, hs, hx, nodeSupport]; exact Set.Subset.refl _)
  · have hc := HasSupportedProfile.const
      (fiberRead read (preTrans (answer program test) none j.val) t)
      (fun z => answer program test j z.val) (fun z _ => False.elim (he ⟨z⟩))
      (fun z => stageSupport program test support j z.val)
    exact hc.mono (fun z => False.elim (he ⟨z⟩)) (fun _ => Set.Subset.refl _)

/-- Retain the actual finite program transcript. Its profile is exactly the
sum of selected node profiles along `run`, including repeated calls. -/
theorem supported_transcript_of_local {read : X → I → S} (program : NodeProgram L A)
    (test : X → DyadicNode L → Bool) (cost : DyadicNode L → X → ℝ)
    (support : DyadicNode L → X → Set I)
    (hlocal : LocalSupportedProfiles read program test cost support) :
    HasSupportedProfile read (fun x j => answer program test j x)
      (fun x => ⋃ j, stageSupport program test support j x)
      (fun x => ((run (test x) program).2.map (fun u => cost u x)).sum) := by
  have h := supported_transcript (answer program test) none (stageCost program test cost)
    (stageSupport program test support)
    (supported_answer_on_history program test cost support hlocal)
  exact h.mono (fun x => (sum_stageCost program test cost x).le) (fun _ => Set.Subset.refl _)

/-- The full explicit program has twice its actual trace profile. All history
is retained until this single final output mask, independently of depth. -/
theorem supported_run_of_local {read : X → I → S} (program : NodeProgram L A)
    (test : X → DyadicNode L → Bool) (cost : DyadicNode L → X → ℝ)
    (support : DyadicNode L → X → Set I)
    (hlocal : LocalSupportedProfiles read program test cost support) :
    HasSupportedProfile read (fun x => (run (test x) program).1)
      (fun x => ⋃ j, stageSupport program test support j x)
      (fun x => 2 * ((run (test x) program).2.map (fun u => cost u x)).sum) :=
  (supported_transcript_of_local program test cost support hlocal).output _
    (output_eq_of_answer_eq program test)

/-- A convenient corollary from explicit individual node-predicate profiles;
the bound is still the input's selected trace, not a worst-case tree sum. -/
theorem supported_run_of_node {read : X → I → S} (program : NodeProgram L A)
    (test : X → DyadicNode L → Bool) (cost : DyadicNode L → X → ℝ)
    (support : DyadicNode L → X → Set I)
    (hnode : ∀ u, HasSupportedProfile read (fun x => test x u) (support u) (cost u)) :
    HasSupportedProfile read (fun x => (run (test x) program).1)
      (fun x => ⋃ j, stageSupport program test support j x)
      (fun x => 2 * ((run (test x) program).2.map (fun u => cost u x)).sum) :=
  supported_run_of_local program test cost support
    (localSupportedProfiles_of_node program test cost support hnode)

/-- Any pointwise envelope of the selected trace gives a final-output profile,
with one factor two and no per-stage amplification. -/
theorem supported_run_bound {read : X → I → S} (program : NodeProgram L A)
    (test : X → DyadicNode L → Bool) (cost : DyadicNode L → X → ℝ)
    (support : DyadicNode L → X → Set I)
    (hlocal : LocalSupportedProfiles read program test cost support) (T : X → ℝ)
    (hbudget : ∀ x, ((run (test x) program).2.map (fun u => cost u x)).sum ≤ T x) :
    HasSupportedProfile read (fun x => (run (test x) program).1)
      (fun x => ⋃ j, stageSupport program test support j x) (fun x => 2 * T x) :=
  (supported_run_of_local program test cost support hlocal).mono (fun x =>
    mul_le_mul_of_nonneg_left (hbudget x) (by norm_num)) (fun _ => Set.Subset.refl _)

/-- Support of an executed state is contained in the union of supports along
its actual run trace, regardless of the padding horizon. -/
theorem nodeSupport_state_subset (program : NodeProgram L A)
    (test : DyadicNode L → Bool) (support : DyadicNode L → Set I) (j : ℕ) :
    nodeSupport support (state test program j) ⊆
      {i | ∃ u ∈ (run test program).2, i ∈ support u} := by
  induction program generalizing j with
  | pure a => simp [state_pure, nodeSupport]
  | query u next ih =>
    cases j with
    | zero =>
      intro i hi
      exact ⟨u, by simp [run], hi⟩
    | succ j =>
      rw [state_query_succ]
      intro i hi
      obtain ⟨v, hv, hi⟩ := ih (test u) j hi
      exact ⟨v, by simp [run, hv], hi⟩

/-- Final supported factors live only on the nodes in the actual selected
trace, with one final factor two in the exact trace load. -/
theorem supported_run_trace {read : X → I → S} (program : NodeProgram L A)
    (test : X → DyadicNode L → Bool) (cost : DyadicNode L → X → ℝ)
    (support : DyadicNode L → X → Set I)
    (hlocal : LocalSupportedProfiles read program test cost support) :
    HasSupportedProfile read (fun x => (run (test x) program).1)
      (fun x => {i | ∃ u ∈ (run (test x) program).2, i ∈ support u x})
      (fun x => 2 * ((run (test x) program).2.map (fun u => cost u x)).sum) := by
  apply (supported_run_of_local program test cost support hlocal).mono (fun _ => le_rfl)
  intro x i hi
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hi
  exact nodeSupport_state_subset program (test x) (fun u => support u x) j.val hj

end MonoidProduct.DyadicNode.NodeProgram

namespace MonoidProduct.Tropical.LocalQuery
open QuantumQueryComplexity ExactHistory
variable {I S X A : Type} [Fintype I] [DecidableEq I] [DecidableEq S]
  [Fintype X] [DecidableEq X] [DecidableEq A]
/-- Concrete supported local duals retain support when viewed as profiles. -/
theorem HasSupportedDual.supportedProfile {read : X → I → S} {f : X → A}
    {s : Set I} {C : ℝ} (h : HasSupportedDual read f s C) :
    HasSupportedProfile read f (fun _ => s) (fun _ => C) := h
end MonoidProduct.Tropical.LocalQuery
