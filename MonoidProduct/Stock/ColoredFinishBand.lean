import MonoidProduct.Stock.ColoredPrimaryDefs
import MonoidProduct.Stock.ColoredPartialSummary
import MonoidProduct.Stock.ColoredPreparationTools
import QuantumQueryComplexity.Quantum.ReadAll

/-!
# Physical guard reads and final primary-label classification

A proposed interval is summarized once, and its at most two neighboring records
are queried exactly. Only physically checked chronological red-blue pairs are
returned as witnesses. All other proper intervals are proposed as erasures;
the exact validity predicate, not this bounded-error preparation, certifies them.
-/
namespace MonoidProduct.ColoredInversion

open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

private theorem relabel_pointmass {I S O R : Type}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Preparation I S O) (f : O → R) (x : I → S) (a : O) (r : R)
    (h : ∀ o, P.prob x o = if a = o then 1 else 0) :
    (P.relabel f).prob x r = if f a = r then 1 else 0 := by
  rw [relabel_prob]
  simp_rw [h]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [Ne.symm hba]
  · simp

private theorem bind_pointmass {I S O R : Type}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Preparation I S O) (Q : O → Preparation I S R) (x : I → S) (a : O) (r : R)
    (h : ∀ o, P.prob x o = if a = o then 1 else 0) :
    (P.bind Q).prob x r = (Q a).prob x r := by
  rw [bind_prob]
  simp_rw [h]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [Ne.symm hba]
  · simp

variable {n : ℕ} {V : Type} [Fintype V] [LinearOrder V]

/-- One exact full-record query at a known physical coordinate. -/
noncomputable def readRecord (i : Fin n) : Preparation (Fin n) (CRecord V) (CRecord V) :=
  (Preparation.ofQAlg (readAllAlg (ι := Fin 1) (σ := CRecord V)
    (fun r => (r 0).getD .idle)) 1).pullback (fun _ => i)

/-- The exact physical query has a point-mass output law. -/
theorem readRecord_prob (i : Fin n) (x : CWord n V) (a : CRecord V) :
    (readRecord i).prob x a = if x i = a then 1 else 0 := by
  have hcorrect : (readRecord i).prob x (x i) = 1 := by
    rw [readRecord, pullback_prob, ofQAlg_prob]
    have h := readAllAlg_prob (ι := Fin 1) (σ := CRecord V)
      (fun r => (r 0).getD .idle) (fun _ => x i)
    simpa only [Fintype.card_fin, Option.getD_some, Function.comp_def] using h
  by_cases ha : x i = a
  · rw [if_pos ha, ← ha]; exact hcorrect
  · rw [if_neg ha]
    have hs := Finset.sum_erase_add (s := Finset.univ)
      (f := fun b => (readRecord i).prob x b) (Finset.mem_univ (x i))
    rw [hcorrect, (readRecord i).sum_prob x] at hs
    have hle := Finset.single_le_sum
      (fun b (_ : b ∈ Finset.univ.erase (x i)) => (readRecord i).prob_nonneg x b)
      (show a ∈ Finset.univ.erase (x i) by simp [Ne.symm ha])
    have hn := (readRecord i).prob_nonneg x a
    linarith

/-- A physical record read costs exactly one query. -/
theorem readRecord_cost (i : Fin n) (x : CWord n V) : (readRecord i).cost x = 1 := by
  simp [readRecord, Preparation.pullback, Preparation.ofQAlg]

/-- The optional left neighboring coordinate of a half-open interval. -/
def leftGuardIndex (l : Fin (n + 1)) : Option (Fin n) :=
  if hl : 0 < l.val then some ⟨l.val - 1, by have := l.isLt; omega⟩ else none

/-- The optional right neighboring coordinate of a half-open interval. -/
def rightGuardIndex (r : Fin (n + 1)) : Option (Fin n) :=
  if hr : r.val < n then some ⟨r.val, hr⟩ else none

/-- Authentic optional coordinate and record, including absence at physical endpoints. -/
def guardObservation (x : CWord n V) (i : Option (Fin n)) : Option (Fin n × CRecord V) :=
  i.map fun j => (j, x j)

/-- Query a present guard and return its physical coordinate; absent guards cost nothing. -/
noncomputable def readGuard (i : Option (Fin n)) :
    Preparation (Fin n) (CRecord V) (Option (Fin n × CRecord V)) :=
  match i with
  | none => Preparation.pure none
  | some j => (readRecord j).relabel fun a => some (j, a)

/-- Optional guard queries are exact, including the absent-guard sentinel. -/
theorem readGuard_prob (i : Option (Fin n)) (x : CWord n V)
    (o : Option (Fin n × CRecord V)) :
    (readGuard i).prob x o = if guardObservation x i = o then 1 else 0 := by
  classical
  cases i with
  | none => exact pure_prob none o x
  | some j =>
      exact relabel_pointmass (readRecord j) (fun a => some (j, a)) x (x j) o
        (readRecord_prob j x)

/-- At most one physical query is needed for one optional guard. -/
theorem readGuard_cost (i : Option (Fin n)) (x : CWord n V) : (readGuard i).cost x ≤ 1 := by
  cases i with
  | none => change (0 : ℝ) ≤ 1; norm_num
  | some j => exact (readRecord_cost j x).le

/-- Both authentic neighboring records in left-to-right order. -/
def bandObservations (x : CWord n V) (l r : Fin (n + 1)) :=
  (guardObservation x (leftGuardIndex l), guardObservation x (rightGuardIndex r))

/-- Read the two guards exactly in independent retained workspaces. -/
noncomputable def readBandGuards (l r : Fin (n + 1)) :
    Preparation (Fin n) (CRecord V)
      (Option (Fin n × CRecord V) × Option (Fin n × CRecord V)) :=
  (readGuard (leftGuardIndex l)).bind fun a =>
    (readGuard (rightGuardIndex r)).relabel fun b => (a, b)

/-- The two-guard output law is exactly its actual physical observations. -/
theorem readBandGuards_prob (l r : Fin (n + 1)) (x : CWord n V)
    (o : Option (Fin n × CRecord V) × Option (Fin n × CRecord V)) :
    (readBandGuards l r).prob x o = if bandObservations x l r = o then 1 else 0 := by
  classical
  rw [readBandGuards, bind_pointmass _ _ x _ o (readGuard_prob (leftGuardIndex l) x)]
  exact relabel_pointmass _ _ x _ o (readGuard_prob (rightGuardIndex r) x)

/-- Reading both guards costs at most two physical queries. -/
theorem readBandGuards_cost (l r : Fin (n + 1)) (x : CWord n V) :
    (readBandGuards l r).cost x ≤ 2 := by
  exact (bind_cost_le _ _ x (readGuard_cost _ x) (fun _ => readGuard_cost _ x)).trans (by norm_num)

/-- Classify a tentative band from its honest extrema and exactly queried guards.
The final erasure proposal is subsequently checked by `PrimaryValid`. -/
def classifyBand (p : Fin n) (l r : Fin (n + 1)) (s : PSSummary n V)
    (obs : Option (Fin n × CRecord V) × Option (Fin n × CRecord V)) : PrimaryLabel n :=
  if l.val = 0 ∧ r.val = n then .zero else
  match obs.2 with
  | some (j, .blue b) =>
      match s.1 with
      | some (i, a) => if i < j ∧ a < b then .pair i j else .fail
      | none => .fail
  | _ =>
      match obs.1 with
      | some (i, .red a) =>
          match s.2 with
          | some (j, b) => if i < j ∧ a < b then .pair i j else .fail
          | none => .fail
      | _ => .erase p l r

/-- Complete a structurally valid proposed band with one summary and exact guard queries. -/
noncomputable def finishBand (p : Fin n) (l r : Fin (n + 1)) :
    Preparation (Fin n) (CRecord V) (PrimaryLabel n) :=
  if l.val ≤ p.val ∧ p.val < r.val then
    (psSummaryOnSet (interval n l.val r.val) 5).bind fun s =>
      (readBandGuards l r).relabel (classifyBand p l r s)
  else Preparation.pure .fail

/-- Exact guard queries collapse the output law to classification of authentic observations. -/
theorem finishBand_prob (p : Fin n) (l r : Fin (n + 1)) (h : l.val ≤ p.val ∧ p.val < r.val)
    (x : CWord n V) (o : PrimaryLabel n) :
    (finishBand p l r).prob x o =
      ∑ s, if classifyBand p l r s (bandObservations x l r) = o then
        (psSummaryOnSet (interval n l.val r.val) 5).prob x s else 0 := by
  classical
  rw [finishBand, if_pos h, bind_prob]
  apply Finset.sum_congr rfl
  intro s _
  rw [relabel_pointmass _ _ x _ o (readBandGuards_prob l r x)]
  split_ifs <;> simp

/-- The final canonical classifier output inherits the exact-summary success probability. -/
theorem finishBand_correct (p : Fin n) (l r : Fin (n + 1))
    (h : l.val ≤ p.val ∧ p.val < r.val) (x : CWord n V) :
    1 - 2 * (1 / 8 : ℝ) ^ 6 ≤ (finishBand p l r).prob x
      (classifyBand p l r (psExactSummary x (interval n l.val r.val)) (bandObservations x l r)) := by
  classical
  rw [finishBand_prob p l r h]
  apply (psSummaryOnSet_success (interval n l.val r.val) 5 x).trans
  have ht := Finset.single_le_sum (s := Finset.univ)
    (a := psExactSummary x (interval n l.val r.val))
    (f := fun s => if classifyBand p l r s (bandObservations x l r) =
        classifyBand p l r (psExactSummary x (interval n l.val r.val)) (bandObservations x l r)
      then (psSummaryOnSet (interval n l.val r.val) 5).prob x s else 0)
    (fun s _ => by split_ifs; exact prob_nonneg _ _ _; rfl) (Finset.mem_univ _)
  simpa only [ite_true] using ht

/-- Finishing an interval costs a uniform constant times its square-root length. -/
theorem finishBand_cost (p : Fin n) (l r : Fin (n + 1)) (x : CWord n V) :
    (finishBand p l r).cost x ≤ (96 * (49 * uniformExtractionConstant + 1) + 2) *
      Real.sqrt (r.val - l.val : ℕ) := by
  classical
  rw [finishBand]
  split_ifs with h
  · have hs := psSummaryOnSet_cost (interval n l.val r.val) 5 x
    rw [card_interval (show r.val ≤ n by have := r.isLt; omega)] at hs
    have hg := bind_cost_le (psSummaryOnSet (interval n l.val r.val) 5)
      (fun s => (readBandGuards l r).relabel (classifyBand p l r s)) x hs
      (fun _ => readBandGuards_cost l r x)
    have hr : 1 ≤ Real.sqrt (r.val - l.val : ℕ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ r.val - l.val by omega))
    norm_num at hg
    nlinarith
  · change (0 : ℝ) ≤ _
    unfold uniformExtractionConstant
    positivity

/-- Every classified label is charged by at most its proposed band's root length. -/
theorem classifyBand_scale (p : Fin n) (l r : Fin (n + 1))
    (h : l.val ≤ p.val ∧ p.val < r.val) (s : PSSummary n V)
    (obs : Option (Fin n × CRecord V) × Option (Fin n × CRecord V)) :
    primaryVerifierScale (classifyBand p l r s obs) ≤ Real.sqrt (r.val - l.val : ℕ) := by
  have hr : 1 ≤ Real.sqrt (r.val - l.val : ℕ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ r.val - l.val by omega))
  unfold classifyBand
  split_ifs with hwhole
  · simp [primaryVerifierScale, hwhole.1, hwhole.2]
  · repeat' split
    all_goals first | exact hr | exact le_rfl | exact Real.sqrt_nonneg _

/-- Every supported finishing output has scale at most the proposed root span. -/
theorem finishBand_scale_moment (p : Fin n) (l r : Fin (n + 1)) (x : CWord n V) :
    prepExpectation (finishBand p l r) x primaryVerifierScale ≤
      Real.sqrt (r.val - l.val : ℕ) := by
  classical
  unfold finishBand
  split_ifs with h
  · apply prepExpectation_le_of_support
    intro o ho
    obtain ⟨s, _, hs⟩ := bind_support _ _ x o ho
    obtain ⟨obs, _, he⟩ := relabel_support _ _ x o hs
    rw [← he]
    exact classifyBand_scale p l r h s obs
  · rw [prepExpectation_pure]
    exact Real.sqrt_nonneg _

/-- Classification never changes the pivot or endpoints of an erasure proposal. -/
theorem classifyBand_erase_eq (p : Fin n) (l r : Fin (n + 1)) (s : PSSummary n V)
    (obs : Option (Fin n × CRecord V) × Option (Fin n × CRecord V))
    (q : Fin n) (a b : Fin (n + 1))
    (he : classifyBand p l r s obs = .erase q a b) : p = q ∧ l = a ∧ r = b := by
  unfold classifyBand at he
  repeat' split at he
  all_goals cases he <;> exact ⟨rfl, rfl, rfl⟩

/-- Every supported erasure keeps its proposed pivot and nonempty interval. -/
theorem finishBand_erase_support (p : Fin n) (l r : Fin (n + 1)) (x : CWord n V)
    (q : Fin n) (a b : Fin (n + 1))
    (ho : 0 < (finishBand p l r).prob x (.erase q a b)) :
    q = p ∧ a = l ∧ b = r ∧ l.val ≤ p.val ∧ p.val < r.val := by
  classical
  unfold finishBand at ho
  split_ifs at ho with h
  · obtain ⟨s, _, hs⟩ := bind_support _ _ x (PrimaryLabel.erase q a b) ho
    obtain ⟨obs, _, he⟩ := relabel_support _ _ x (PrimaryLabel.erase q a b) hs
    obtain ⟨hp, hl, hr⟩ := classifyBand_erase_eq p l r s obs q a b he
    exact ⟨hp.symm, hl.symm, hr.symm, h⟩
  · have he := pure_support (.fail : PrimaryLabel n) (.erase q a b) x ho
    cases he

end MonoidProduct.ColoredInversion
