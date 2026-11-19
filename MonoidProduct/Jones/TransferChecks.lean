/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.RankTransfer
import MonoidProduct.Jones.BoundedCountChecks

/-!
# Regression checks for the transfer

* The contextual identity needs a partial constant: for the identity map of a two-element state set
  no single value `q` makes `[(u p w)(s) ∈ T] = [u(s) ∈ dom p] ∧ [w(q) ∈ T]` hold
  (`identity_not_partialConstant`).
* Child event counts on the word `a b a` of `ZMod 2 × ZMod 2`, whose minimal zero intervals
  `[0, 2)` and `[1, 3)` overlap: two events, the pivot `[0, 2)` has rank `1`, and its suffix child
  `[2, 3)` has no event, although `m - j = 1` (`overlap_right_child`): the overlapping event
  disappears instead of producing a new one.
* The potential: `K(2) = A + B (H(1)/2 + H(2)/3)` (`potential_two`).
* The hypotheses are satisfiable: on the trivial monoid with the quotient `ψ = 1`, which has no
  events, a constant preparation returning the complete product is a `TransferSampler`
  (`trivialSampler`), and `jt:transfer` applies to it (`trivial_transfer`).
-/

namespace MonoidProduct.Jones.TransferChecks

open Transfer QuotientSearch BoundedCountChecks QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped MonoidProduct.Jones.SamplerPurification

/-- Without the partial-constant hypothesis the contextual identity fails for every value. -/
theorem identity_not_partialConstant :
    ∀ q : Fin 2, ∃ s : Fin 2, inCtx ((1 : PT (Fin 2)) * 1 * 1) s {s} ≠
      (inCtx 1 s (ctxDom (1 : PT (Fin 2))) && inCtx 1 q {s}) := by
  decide

theorem overlap_eventCount : eventCount overlapLetter overlapWord = 2 := by
  unfold eventCount
  rw [overlap_minimalSet]
  rfl

theorem overlap_eventRank : eventRank overlapLetter overlapWord 0 = 1 := by
  unfold eventRank
  rw [overlap_minimalSet]
  rfl

/-- The suffix child `[2, 3)` of the pivot `[0, 2)` has no event. -/
theorem overlap_right_child :
    eventCount overlapLetter (fun t => overlapWord (winEmb 2 1 (by norm_num) t)) = 0 := by
  unfold eventCount
  rw [Finset.card_eq_zero]
  ext e
  rw [mem_minimalSet, QuotientSearch.minimal_iff]
  revert e
  decide

theorem potential_two (A B : ℝ) (H : ℕ → ℝ) :
    potential A B H 2 = A + B * (H 1 / 2 + H 2 / 3) := by
  simp only [potential, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- The trivial quotient of the trivial monoid. -/
abbrev trivialψ : Unit →* ZMod 2 := 1

/-- The trivial monoid has no events for the trivial quotient. -/
theorem trivial_eventCount {N : ℕ} (x : Fin N → Unit) :
    eventCount (trivialψ ∘ fun _ : Unit => (1 : Unit)) x = 0 := by
  unfold eventCount
  rw [Finset.card_eq_zero]
  refine Finset.eq_empty_of_forall_notMem fun e he => ?_
  obtain ⟨-, hm⟩ := mem_minimalSet.mp he
  have hz := hm.zero
  rw [← map_winProd] at hz
  simp at hz

/-- The constant preparation returning the complete product. -/
noncomputable def trivialPrep (N : ℕ) : TransferPrep (fun _ : Unit => (1 : Unit)) trivialψ N where
  O := Unit
  P := Preparation.pure ()
  valid _ _ := true
  kind _ := .terminal 1
  vload _ _ := 0
  validDual _ := BoolDual.const fun _ _ => rfl
  validDual_load _ _ := by simp
  sound _ _ _ := rfl

/-- **A transfer sampler**: the hypotheses of `jt:transfer` are satisfiable. -/
noncomputable def trivialSampler : TransferSampler (fun _ : Unit => (1 : Unit)) trivialψ where
  C := 0
  p₀ := 1
  g₀ := 1
  ε := 1 / 4
  m₁ := 1
  h := 0
  H := 0
  prep N _ := trivialPrep N
  C_nonneg := le_rfl
  p₀_pos := one_pos
  g₀_pos := one_pos
  ε_pos := by norm_num
  h_le _ := le_rfl
  H_antitone := antitone_const
  H_summable := by simp
  load N _ x := by
    simp [rawCharge, trivialPrep, Preparation.pure]
  valid_mass N _ x := by
    change (1 : ℝ) ≤
      eventMass (Preparation.pure () : Preparation (Fin N) Unit Unit) (fun _ _ => true) x
    simp [eventMass, Preparation.pure_prob]
  central_mass N _ x h := absurd h (by rw [trivial_eventCount]; omega)
  pivot_mass N _ x h := absurd h (by rw [trivial_eventCount]; omega)

/-- `jt:transfer` applies to the trivial sampler. -/
theorem trivial_transfer : ∃ A : ℝ, 0 ≤ A ∧ ∀ (N : ℕ) (s : Fin 2) (T : Finset (Fin 2)),
    HasDual (ctxPred (fun _ : Unit => (1 : Unit)) (1 : Unit →* PT (Fin 2)) s T (n := N))
      (A * Real.sqrt N) :=
  transfer_hasDual trivialSampler 1 fun g hg => absurd hg (by simp)

end MonoidProduct.Jones.TransferChecks
