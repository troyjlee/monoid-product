import MonoidProduct.Infix.MarkedEnumeration
import MonoidProduct.Infix.LowPreparation
import MonoidProduct.Infix.SeparatorPreparation
import MonoidProduct.Infix.SuccessorWindows
import MonoidProduct.Infix.SeparatorRanks
import QuantumQueryComplexity.Quantum.ReadAll

/-!
# The concrete capped separator preparation

Enumerate up to 128 distinct verified twos. A failed enumeration selects the
low-count terminal procedure. Otherwise take a fresh uniform verified pivot,
find a checked nonzero successor through dyadic windows, and physically read
its symbol to classify the resulting separator label. All branches retain full
histories and their probability-weighted preparation costs.
-/
namespace MonoidProduct.Infix.ConcreteSeparator
open QuantumQueryComplexity CappedQueryStopped CappedQueryStopped.Preparation

/-- One exact native physical query reads a requested word symbol. -/
noncomputable def readSymbol {n : ℕ} (i : Fin n) : Preparation (Fin n) (Fin 3) (Fin 3) :=
  (Preparation.ofQAlg (readAllAlg (ι := Fin 1) (σ := Fin 3)
    (fun r => (r 0).getD 0)) 1).pullback (fun _ => i)

/-- The one-query symbol read has a point-mass law at the actual symbol. -/
theorem readSymbol_prob {n : ℕ} (i : Fin n) (x : Word n) (a : Fin 3) :
    (readSymbol i).prob x a = if x i = a then 1 else 0 := by
  have hcorrect : (readSymbol i).prob x (x i) = 1 := by
    rw [readSymbol, pullback_prob, ofQAlg_prob]
    have h := readAllAlg_prob (ι := Fin 1) (σ := Fin 3)
      (fun r => (r 0).getD 0) (fun _ => x i)
    simpa only [Fintype.card_fin, Option.getD_some, Function.comp_def] using h
  by_cases ha : x i = a
  · rw [if_pos ha, ← ha]
    exact hcorrect
  · rw [if_neg ha]
    have hs := Finset.sum_erase_add (s := Finset.univ)
      (f := fun b => (readSymbol i).prob x b) (Finset.mem_univ (x i))
    rw [hcorrect, (readSymbol i).sum_prob x] at hs
    have hle := Finset.single_le_sum
      (fun b (_ : b ∈ Finset.univ.erase (x i)) => (readSymbol i).prob_nonneg x b)
      (show a ∈ Finset.univ.erase (x i) by simp [Ne.symm ha])
    have hnon := (readSymbol i).prob_nonneg x a
    linarith

/-- Reading the classification symbol costs exactly one physical query. -/
theorem readSymbol_cost {n : ℕ} (i : Fin n) (x : Word n) : (readSymbol i).cost x = 1 := by
  simp [readSymbol, Preparation.pullback, Preparation.ofQAlg]

/-- Classify a checked physical successor; malformed or zero candidates fail. -/
def classifyLabel {n : ℕ} (r k : Fin n) (a : Fin 3) : SeparatorLabel n :=
  if h : r < k then
    if a = 2 then .PAIR r k h else if a = 1 then .SPLIT k else .FAIL
  else .FAIL

/-- Physical query followed by exact pair/split classification. -/
noncomputable def classify {n : ℕ} (r k : Fin n) :
    Preparation (Fin n) (Fin 3) (SeparatorLabel n) :=
  (readSymbol k).relabel (classifyLabel r k)

/-- Classification uses the actual queried symbol, not a guessed minimum output. -/
theorem classify_prob {n : ℕ} (r k : Fin n) (x : Word n) (l : SeparatorLabel n) :
    (classify r k).prob x l = if classifyLabel r k (x k) = l then 1 else 0 := by
  rw [classify, relabel_prob]
  simp_rw [readSymbol_prob]
  rw [Finset.sum_eq_single (x k)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

/-- The exact classification query costs one on every input. -/
theorem classify_cost {n : ℕ} (r k : Fin n) (x : Word n) : (classify r k).cost x = 1 := by
  simp only [classify, Preparation.relabel, readSymbol_cost]

/-- Given a verified pivot, search strictly to its right and classify any checked return. -/
noncomputable def afterPivot {n : ℕ} (r : Fin n) :
    Preparation (Fin n) (Fin 3) (SeparatorLabel n) :=
  (SuccessorWindows.successor VerifiedSearch.Indexed.nonzeroSymbol ((r : ℕ) + 1)
    (by omega)).bind fun o => match o with
      | none => Preparation.pure .FAIL
      | some k => classify r k

/-- Exact law of the successor/classification branch, including failed searches. -/
theorem afterPivot_prob {n : ℕ} (r : Fin n) (x : Word n) (l : SeparatorLabel n) :
    (afterPivot r).prob x l =
      (SuccessorWindows.successor VerifiedSearch.Indexed.nonzeroSymbol ((r : ℕ) + 1)
        (by omega)).prob x none * (if SeparatorLabel.FAIL = l then 1 else 0) +
      ∑ k, (SuccessorWindows.successor VerifiedSearch.Indexed.nonzeroSymbol ((r : ℕ) + 1)
        (by omega)).prob x (some k) * (if classifyLabel r k (x k) = l then 1 else 0) := by
  rw [afterPivot, bind_prob, Fintype.sum_option]
  simp only [pure_prob, classify_prob]

/-- The classification query adds at most one expected physical query. -/
theorem afterPivot_cost {n : ℕ} (r : Fin n) (x : Word n) :
    (afterPivot r).cost x ≤
      (SuccessorWindows.successor VerifiedSearch.Indexed.nonzeroSymbol ((r : ℕ) + 1)
        (by omega)).cost x + 1 := by
  rw [afterPivot, bind_cost, Fintype.sum_option]
  simp only [Preparation.pure, classify_cost, mul_zero, zero_add, mul_one]
  have h := (SuccessorWindows.successor VerifiedSearch.Indexed.nonzeroSymbol ((r : ℕ) + 1)
    (by omega)).sum_prob x
  rw [Fintype.sum_option] at h
  have hn := (SuccessorWindows.successor VerifiedSearch.Indexed.nonzeroSymbol ((r : ℕ) + 1)
    (by omega)).prob_nonneg x none
  linarith

/-- The high-count branch uses a fresh independent uniform marked pivot. -/
noncomputable def high {n : ℕ} (hn : 0 < n) :
    Preparation (Fin n) (Fin 3) (SeparatorLabel n) :=
  (MarkedEnumeration.step hn ∅).bind fun o => match o with
    | none => Preparation.pure .FAIL
    | some r => afterPivot r

/-- Exact high-branch probability law, retaining pivot-search failure explicitly. -/
theorem high_prob {n : ℕ} (hn : 0 < n) (x : Word n) (l : SeparatorLabel n) :
    (high hn).prob x l = (MarkedEnumeration.step hn ∅).prob x none *
      (if SeparatorLabel.FAIL = l then 1 else 0) +
      ∑ r, (MarkedEnumeration.step hn ∅).prob x (some r) * (afterPivot r).prob x l := by
  rw [high, bind_prob, Fintype.sum_option]
  simp only [pure_prob]

/-- Exact high-branch expected cost as a pivot-probability-weighted successor cost. -/
theorem high_cost {n : ℕ} (hn : 0 < n) (x : Word n) :
    (high hn).cost x = (MarkedEnumeration.step hn ∅).cost x +
      ∑ r, (MarkedEnumeration.step hn ∅).prob x (some r) * (afterPivot r).cost x := by
  rw [high, bind_cost, Fintype.sum_option]
  simp only [Preparation.pure, mul_zero, zero_add]

/-- The complete finite separator, with the fixed threshold `M=128`. -/
noncomputable def procedure {n : ℕ} (hn : 0 < n) :
    Preparation (Fin n) (Fin 3) (SeparatorLabel n) :=
  (MarkedEnumeration.collect hn 128 ∅).bind fun o =>
    if o.2 then lowPreparation (M := 128) (by omega) else high hn

/-- The exact separator law directly exposes each enumeration branch. -/
theorem procedure_prob {n : ℕ} (hn : 0 < n) (x : Word n) (l : SeparatorLabel n) :
    (procedure hn).prob x l =
      ∑ o, (MarkedEnumeration.collect hn 128 ∅).prob x o *
        (if o.2 then (lowPreparation (M := 128) (by omega)).prob x l else (high hn).prob x l) := by
  rw [procedure, bind_prob]
  apply Finset.sum_congr rfl
  intro o _
  cases o.2 <;> rfl

/-- Below the threshold, verified enumeration cannot enter the high branch;
therefore a split has exactly zero probability, not merely small error. -/
theorem no_small_split {n : ℕ} (hn : 0 < n) (x : Word n) (hm : twoCount x < 128) (k : Fin n) :
    (procedure hn).prob x (.SPLIT k) = 0 := by
  rw [procedure_prob]
  apply Finset.sum_eq_zero
  rintro ⟨E, b⟩ _
  cases b with
  | false => simp [MarkedEnumeration.collect_empty_no_full_of_few hn 128 x hm E]
  | true => simp [lowPreparation_no_split]

/-- The classified true nonzero successor is returned with the verified-window
success probability. The label may be a pair or split according to its actual symbol. -/
theorem afterPivot_correct {n : ℕ} (r k : Fin n) (x : Word n) (hrk : r < k)
    (hk : x k ≠ 0) (hgap : ∀ j : Fin n, r < j → j < k → x j = 0) :
    1 - (1 / 6561 : ℝ) ≤ (afterPivot r).prob x (classifyLabel r k (x k)) := by
  have hc := SuccessorWindows.successor_correct VerifiedSearch.Indexed.nonzeroSymbol
    ((r : ℕ) + 1) (by omega) x k (by exact hrk)
    (by simp [VerifiedSearch.Indexed.nonzeroSymbol, hk]) (by
      intro j hj hjk
      have hrj : r < j := by exact hj
      simp [VerifiedSearch.Indexed.nonzeroSymbol, hgap j hrj hjk])
  rw [afterPivot_prob]
  have hterm : (SuccessorWindows.successor VerifiedSearch.Indexed.nonzeroSymbol ((r : ℕ) + 1)
      (by omega)).prob x (some k) ≤
      ∑ j, (SuccessorWindows.successor VerifiedSearch.Indexed.nonzeroSymbol ((r : ℕ) + 1)
        (by omega)).prob x (some j) *
        (if classifyLabel r j (x j) = classifyLabel r k (x k) then 1 else 0) := by
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => (SuccessorWindows.successor VerifiedSearch.Indexed.nonzeroSymbol
        ((r : ℕ) + 1) (by omega)).prob x (some j) *
        (if classifyLabel r j (x j) = classifyLabel r k (x k) then 1 else 0))
      (fun j _ => mul_nonneg (Preparation.prob_nonneg _ _ _) (by positivity))
      (Finset.mem_univ k)
    simpa using h
  have hfail : 0 ≤ (SuccessorWindows.successor VerifiedSearch.Indexed.nonzeroSymbol
      ((r : ℕ) + 1) (by omega)).prob x none *
      (if SeparatorLabel.FAIL = classifyLabel r k (x k) then 1 else 0) :=
    mul_nonneg (Preparation.prob_nonneg _ _ _) (by positivity)
  linarith

/-- A central marked pivot gives one specific valid progress label with
probability at least `1−1/6561`; no median-sampling assumption is needed. -/
theorem centralPivot_good {n : ℕ} (x : Word n) (hm : 128 ≤ twoCount x) (r : Fin n)
    (hr : r ∈ SeparatorRanks.centralMarks x) :
    ∃ l : SeparatorLabel n, l.Valid 128 x ∧ ProgressLabel x l ∧
      1 - (1 / 6561 : ℝ) ≤ (afterPivot r).prob x l := by
  obtain ⟨k, hk, hgood⟩ := SeparatorRanks.central_successor_progress hm hr
  have hrk : r < k := by
    have h := (SeparatorRanks.successor_spec x r).1
    change (r : ℕ) < (k : ℕ)
    omega
  have hknz : x k ≠ 0 := by
    have h := (SeparatorRanks.successor_spec x r).2.2 (show SeparatorRanks.successor x r < n by
      rw [← hk]; exact k.isLt)
    simpa only [← hk] using h
  have hgap : ∀ j : Fin n, r < j → j < k → x j = 0 := by
    intro j hrj hjk
    apply SeparatorRanks.zero_before_successor hrj
    change (j : ℕ) < (k : ℕ) at hjk
    omega
  refine ⟨classifyLabel r k (x k), ?_, ?_, afterPivot_correct r k x hrk hknz hgap⟩
  · rcases hgood with hp | ⟨hk1, -, -⟩
    · simpa [classifyLabel, hrk, hp.2.2.1, SeparatorLabel.Valid] using hp
    · simp [classifyLabel, hrk, hk1, SeparatorLabel.Valid]
  · rcases hgood with hp | ⟨hk1, hl, hr⟩
    · simp [classifyLabel, hrk, hp.2.2.1, ProgressLabel]
    · simp only [classifyLabel, dif_pos hrk, hk1, show (1 : Fin 3) ≠ 2 by decide,
        ite_false, ite_true, ProgressLabel]
      constructor <;> omega

/-- Enumeration's full and failed branches have total mass one. -/
theorem enumeration_partition {n : ℕ} (hn : 0 < n) (x : Word n) :
    (∑ E, (MarkedEnumeration.collect hn 128 ∅).prob x (E, false)) +
      MarkedEnumeration.failureProbability hn 128 ∅ x = 1 := by
  have h := (MarkedEnumeration.collect hn 128 ∅).sum_prob x
  simpa only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib,
    MarkedEnumeration.failureProbability, add_comm] using h

/-- The complete procedure's output law is exactly a low/high mixture weighted
by the actual failed-enumeration probability. -/
theorem procedure_mixture {n : ℕ} (hn : 0 < n) (x : Word n) (l : SeparatorLabel n) :
    (procedure hn).prob x l =
      MarkedEnumeration.failureProbability hn 128 ∅ x *
        (lowPreparation (M := 128) (by omega)).prob x l +
      (1 - MarkedEnumeration.failureProbability hn 128 ∅ x) * (high hn).prob x l := by
  rw [procedure_prob]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true,
    ite_false, ite_true, Finset.sum_add_distrib, ← Finset.sum_mul]
  have h := enumeration_partition hn x
  unfold MarkedEnumeration.failureProbability at h ⊢
  have hf : (∑ E, (MarkedEnumeration.collect hn 128 ∅).prob x (E, false)) =
      1 - ∑ E, (MarkedEnumeration.collect hn 128 ∅).prob x (E, true) := by linarith
  rw [hf]

/-- With too few marks, enumeration necessarily stops in its low branch. -/
theorem enumeration_failure_of_few {n : ℕ} (hn : 0 < n) (x : Word n) (hm : twoCount x < 128) :
    MarkedEnumeration.failureProbability hn 128 ∅ x = 1 := by
  have h := enumeration_partition hn x
  have hz : ∑ E, (MarkedEnumeration.collect hn 128 ∅).prob x (E, false) = 0 :=
    Finset.sum_eq_zero (fun E _ => MarkedEnumeration.collect_empty_no_full_of_few hn 128 x hm E)
  linarith

/-- Below the threshold the full procedure has exactly the low preparation's law. -/
theorem procedure_prob_of_few {n : ℕ} (hn : 0 < n) (x : Word n) (hm : twoCount x < 128)
    (l : SeparatorLabel n) :
    (procedure hn).prob x l = (lowPreparation (M := 128) (by omega)).prob x l := by
  rw [procedure_mixture, enumeration_failure_of_few hn x hm]
  ring

/-- All low-count inputs have valid-output probability at least `15/16`. -/
theorem procedure_small_success {n : ℕ} (hn : 0 < n) (x : Word n) (hm : twoCount x < 128) :
    1 - (1 / 16 : ℝ) ≤ validMass 128 (procedure hn) x := by
  have he : validMass 128 (procedure hn) x =
      validMass 128 (lowPreparation (M := 128) (by omega)) x := by
    unfold validMass
    simp only [procedure_prob_of_few hn x hm]
  rw [he]
  exact lowPreparation_small_success (by omega) x hm

end MonoidProduct.Infix.ConcreteSeparator
