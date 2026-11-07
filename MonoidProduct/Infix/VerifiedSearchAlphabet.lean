import MonoidProduct.Infix.VerifiedSearch
import QuantumQueryComplexity.Quantum.AlphabetSimulation

/-!
# Physical-alphabet simulation of verified search

The existing two-query alphabet simulator preserves the complete outcome law of
each trial. Consequently its use throughout a stopped search multiplies both
the deterministic cap and the stopped expected charge by exactly two.
-/
set_option synthInstance.maxSize 100000
namespace MonoidProduct.Infix.VerifiedSearch
open QuantumQueryComplexity

variable {ι σ τ O : Type} [Fintype ι] [DecidableEq ι]
  [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  [Fintype O] [DecidableEq O]

/-- Run an optional-output trial through a physical alphabet map, at two
physical queries per simulated query. -/
noncomputable def physicalTrial (lift : σ → τ) (T : OTrial ι τ O) : OTrial ι σ O where
  W := Option τ × T.W
  alg := ((mapAlphabet lift (QRoutine.mk T.q T.alg.step T.alg.step_unitary)).toAlg
    (embedAnswer (σ := σ) T.alg.init) (isQState_embedAnswer T.alg.init_isQState)
    (fun p => T.alg.readout (basisEquiv p).1))
  q := 2 * T.q

/-- The physical simulation preserves every outcome probability exactly. -/
theorem physicalTrial_pr (lift : σ → τ) (T : OTrial ι τ O) (a : ι → σ) (o : Option O) :
    (physicalTrial lift T).pr a o = T.pr (fun i => lift (a i)) o := by
  change ((mapAlphabet lift (QRoutine.mk T.q T.alg.step T.alg.step_unitary)).toAlg
    (embedAnswer (σ := σ) T.alg.init) (isQState_embedAnswer T.alg.init_isQState)
    (fun p => T.alg.readout (basisEquiv p).1)).prob a (2 * T.q) o = _
  rw [QAlg.prob, QRoutine.toAlg_state, mapAlphabet_runUpto]
  change qProb (fun p => T.alg.readout (basisEquiv p).1) (embedAnswer _) o = _
  rw [qProb_embedAnswer, ← state_eq_runUpto2 T.alg T.q]
  rfl

/-- Physical simulation doubles the compiled first-success cap exactly. -/
theorem physicalTrials_cap (lift : σ → τ) (ts : List (OTrial ι τ O)) :
    (OTrial.firstOf (ts.map (physicalTrial lift))).q = 2 * (OTrial.firstOf ts).q := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change 2 * t.q + (OTrial.firstOf (ts.map (physicalTrial lift))).q =
      2 * (t.q + (OTrial.firstOf ts).q)
    rw [ih]
    omega

/-- Physical simulation preserves the full first-success output law exactly. -/
theorem physicalTrials_pr (lift : σ → τ) (ts : List (OTrial ι τ O))
    (a : ι → σ) (o : Option O) :
    (OTrial.firstOf (ts.map (physicalTrial lift))).pr a o =
      (OTrial.firstOf ts).pr (fun i => lift (a i)) o := by
  induction ts with
  | nil => cases o <;> simp [OTrial.firstOf, OTrial.pr_never_none, OTrial.pr_never_some]
  | cons t ts ih =>
    cases o with
    | none =>
      simp only [List.map_cons, OTrial.firstOf, OTrial.pr_orElse_none, physicalTrial_pr, ih]
    | some o =>
      simp only [List.map_cons, OTrial.firstOf, OTrial.pr_orElse_some, physicalTrial_pr, ih]

/-- Physical simulation doubles the stopped expected charge exactly, so the
input-dependent root estimate is retained rather than replaced by the cap. -/
theorem physicalTrials_stoppedCost (lift : σ → τ) (ts : List (OTrial ι τ O))
    (a : ι → σ) :
    stoppedCost a (ts.map (physicalTrial lift)) =
      2 * stoppedCost (fun i => lift (a i)) ts := by
  induction ts with
  | nil => simp [stoppedCost]
  | cons t ts ih =>
    simp only [List.map_cons, stoppedCost, physicalTrial_pr, ih]
    change ((2 * t.q : ℕ) : ℝ) + t.pr (fun i => lift (a i)) none *
      (2 * stoppedCost (fun i => lift (a i)) ts) = _
    push_cast
    ring

/-- Verified search on a predicate of a physical alphabet symbol. -/
noncomputable def physicalSearch {n : ℕ} (hn : 0 < n) (p : σ → Bool) :
    OTrial (Fin n) σ (Fin n) :=
  OTrial.firstOf ((stages hn 0 (cutoff n)).map (physicalTrial p))

/-- The physically simulated search has deterministic cap at most `4096√n`. -/
theorem physicalSearch_cap {n : ℕ} (hn : 0 < n) (p : σ → Bool) :
    ((physicalSearch hn p).q : ℝ) ≤ 4096 * Real.sqrt (n : ℝ) := by
  unfold physicalSearch
  rw [physicalTrials_cap]
  push_cast
  have h := search_cutoff_cap hn
  change ((OTrial.firstOf (stages hn 0 (cutoff n))).q : ℝ) ≤ _ at h
  linarith

/-- Physical-symbol verified search retains the expected root profile with
coefficient `4096`; the count is the number of true predicate positions. -/
theorem physicalSearch_expected {n : ℕ} (hn : 0 < n) (p : σ → Bool) (x : Fin n → σ) :
    stoppedCost x ((stages hn 0 (cutoff n)).map (physicalTrial p)) ≤
      4096 * Real.sqrt ((n : ℝ) / ((markedCount (fun i => p (x i)) : ℝ) + 1)) := by
  rw [physicalTrials_stoppedCost]
  have h := search_cutoff_expected hn (fun i => p (x i))
  linarith

end MonoidProduct.Infix.VerifiedSearch
