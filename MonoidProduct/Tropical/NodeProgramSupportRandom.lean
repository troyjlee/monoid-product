import MonoidProduct.Tropical.NodeProgramSupport
import MonoidProduct.Tropical.ExactHistorySupportRandom

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Supported randomized original-node programs. Each public seed may have a
different finite program horizon. Only actual selected traces carry physical
support, and there is a single final output mask after exact history retention. -/

namespace MonoidProduct.DyadicNode.NodeProgram

open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory
open scoped BigOperators

variable {L : ℕ} {I S X A O R : Type} [Fintype I] [DecidableEq I]
  [DecidableEq S] [Fintype X] [DecidableEq X] [DecidableEq A]
  [DecidableEq O] [Fintype R]

/-- Actual expected trace costs and nonzero-seed selected trace supports for
finite public randomization of exact node programs. Common physical reads and
history-local node factors remain explicit; no whole-program factor is assumed. -/
theorem supported_publicSeed_run {read : X → I → S}
    (program : R → NodeProgram L A) (test : R → X → DyadicNode L → Bool)
    (cost : R → DyadicNode L → X → ℝ) (support : R → DyadicNode L → X → Set I)
    (p : R → ℝ) (g : X → O) (T : X → ℝ)
    (hp : ∀ r, 0 ≤ p r) (hprob : ∑ r, p r = 1)
    (hlocal : ∀ r, LocalSupportedProfiles read (program r) (test r) (cost r) (support r))
    (hdet : ∀ r x y, (run (test r x) (program r)).1 =
      (run (test r y) (program r)).1 → g x = g y)
    (hbudget : ∀ x, ∑ r, p r *
      (((run (test r x) (program r)).2).map (fun u => cost r u x)).sum ≤ T x) :
    HasSupportedProfile read g
      (activeSeedSupport p (fun r x =>
        {i | ∃ u ∈ (run (test r x) (program r)).2, i ∈ support r u x}))
      (fun x => 2 * T x) := by
  have hseed (r : R) : HasSupportedProfile read g
      (fun x => {i | ∃ u ∈ (run (test r x) (program r)).2, i ∈ support r u x})
      (fun x => 2 * (((run (test r x) (program r)).2).map
        (fun u => cost r u x)).sum) := by
    have h := (supported_transcript_of_local (program r) (test r)
      (cost r) (support r) (hlocal r)).output g
      (fun x y hxy => hdet r x y (output_eq_of_answer_eq (program r) (test r) x y hxy))
    apply h.mono (fun _ => le_rfl)
    intro x i hi
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hi
    exact nodeSupport_state_subset (program r) (test r x) (fun u => support r u x) j.val hj
  apply (HasSupportedProfile.average p hp hprob _ _ hseed).mono
  · intro x
    calc
      _ = 2 * ∑ r, p r *
          (((run (test r x) (program r)).2).map (fun u => cost r u x)).sum := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
      _ ≤ 2 * T x := mul_le_mul_of_nonneg_left (hbudget x) (by norm_num)
  · exact fun _ => Set.Subset.refl _

end MonoidProduct.DyadicNode.NodeProgram
