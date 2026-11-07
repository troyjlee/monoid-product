import MonoidProduct.Dyck.M2.PhysicalSuccessor
import MonoidProduct.Dyck.M2.EligibleSampling
import MonoidProduct.Stock.ColoredPreparationTools
import QuantumQueryComplexity.Quantum.ReadAll

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Eligible-separator labels and physically authenticated classification

The pair label records its measured common sign. Opposite-sign cuts retain
both endpoints in different children. Neither label assumes that a bounded-
error successor result was nearest; exact validity checks the idle interior.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

/-- Outputs of the eligible-existence separator. -/
inductive EligibleLabel (n : ℕ) where
  | pair (left right : Fin n) (sign : Bool)
  | split (left right : Fin n)
  | zero
  | fail
  deriving DecidableEq, Fintype

/-- Exact label validity for the fixed public mask and bounded low branch. -/
noncomputable def EligibleLabel.Valid {n : ℕ} (S : Finset ℕ) (M : ℕ)
    (x : Fin n → LazyLetter) : EligibleLabel n → Prop
  | .pair i j b => i.val ∈ S ∧ i < j ∧ x i = some b ∧ x j = some b ∧
      ∀ t : Fin n, i < t → t < j → x t = none
  | .split i j => i.val ∈ S ∧ ConsecutiveActive (extendWord x) i.val j.val ∧ x i ≠ x j
  | .zero => activeEligibleCount (extendWord x) (hostWindow n) S < M ∧
      eligibleResetCount (extendWord x) (hostWindow n) S = 0
  | .fail => False

/-- Exactly one physical full-symbol query reads a coordinate. -/
noncomputable def readPhysical {n : ℕ} (i : Fin n) : Preparation (Fin n) LazyLetter LazyLetter :=
  (Preparation.ofQAlg (readAllAlg (ι := Fin 1) (σ := LazyLetter)
    (fun r => (r 0).getD none)) 1).pullback (fun _ => i)

/-- A physical symbol read is error-free. -/
theorem readPhysical_prob {n : ℕ} (i : Fin n) (x : Fin n → LazyLetter) (a : LazyLetter) :
    (readPhysical i).prob x a = if x i = a then 1 else 0 := by
  have hcorrect : (readPhysical i).prob x (x i) = 1 := by
    rw [readPhysical, pullback_prob, ofQAlg_prob]
    have h := readAllAlg_prob (ι := Fin 1) (σ := LazyLetter)
      (fun r => (r 0).getD none) (fun _ => x i)
    simpa only [Fintype.card_fin, Option.getD_some, Function.comp_def] using h
  by_cases ha : x i = a
  · rw [if_pos ha, ← ha]; exact hcorrect
  · rw [if_neg ha]
    have hs := Finset.sum_erase_add (s := Finset.univ)
      (f := fun b => (readPhysical i).prob x b) (Finset.mem_univ (x i))
    rw [hcorrect, (readPhysical i).sum_prob x] at hs
    have hl := Finset.single_le_sum
      (fun b (_ : b ∈ Finset.univ.erase (x i)) => (readPhysical i).prob_nonneg x b)
      (show a ∈ Finset.univ.erase (x i) by simp [Ne.symm ha])
    have hn := (readPhysical i).prob_nonneg x a
    linarith

/-- Exactly one query is charged to each authenticated symbol read. -/
theorem readPhysical_cost {n : ℕ} (i : Fin n) (x : Fin n → LazyLetter) :
    (readPhysical i).cost x = 1 := by
  simp [readPhysical, Preparation.pullback, Preparation.ofQAlg]

/-- Classify only physical endpoint symbols. Malformed or inactive pairs fail. -/
def classifyEligible {n : ℕ} (i j : Fin n) (a b : LazyLetter) : EligibleLabel n :=
  if i < j then
    match a, b with
    | some s, some t => if s = t then .pair i j s else .split i j
    | _, _ => .fail
  else .fail

/-- Two exact physical reads authenticate both endpoints and retain the sign. -/
noncomputable def classifyPreparation {n : ℕ} (i j : Fin n) :
    Preparation (Fin n) LazyLetter (EligibleLabel n) :=
  (readPhysical i).bind fun a => (readPhysical j).relabel (classifyEligible i j a)

/-- Classification has the point-mass law given by the actual symbols. -/
theorem classifyPreparation_prob {n : ℕ} (i j : Fin n) (x : Fin n → LazyLetter)
    (o : EligibleLabel n) :
    (classifyPreparation i j).prob x o = if classifyEligible i j (x i) (x j) = o then 1 else 0 := by
  rw [classifyPreparation, bind_prob]
  simp_rw [readPhysical_prob]
  rw [Finset.sum_eq_single (x i)]
  · simp only [if_pos rfl, one_mul]
    rw [relabel_prob]
    simp_rw [readPhysical_prob]
    rw [Finset.sum_eq_single (x j)]
    · simp
    · intro a _ hne
      simp [Ne.symm hne]
    · simp
  · intro a _ hne
    simp [Ne.symm hne]
  · simp

/-- Authenticating the pair costs exactly two physical symbol queries. -/
theorem classifyPreparation_cost {n : ℕ} (i j : Fin n) (x : Fin n → LazyLetter) :
    (classifyPreparation i j).cost x = 2 := by
  rw [classifyPreparation, bind_cost]
  simp only [readPhysical_cost, Preparation.relabel]
  simp only [mul_one, sum_prob]
  norm_num

/-- From a verified pivot, find a source successor and authenticate its signs.
A failed search is retained as FAIL, not as a false zero certificate. -/
noncomputable def eligibleAfterPivot {n : ℕ} (i : Fin n) :
    Preparation (Fin n) LazyLetter (EligibleLabel n) :=
  (physicalSuccessor i).bind fun o => match o with
    | none => Preparation.pure .fail
    | some j => classifyPreparation i j

/-- Successor classification adds at most two queries on any input. -/
theorem eligibleAfterPivot_cost {n : ℕ} (i : Fin n) (x : Fin n → LazyLetter) :
    (eligibleAfterPivot i).cost x ≤
      56623116 * Real.sqrt (successorDistance x i : ℝ) + 2 := by
  apply MonoidProduct.ColoredInversion.bind_cost_le
  · exact physicalSuccessor_cost i x
  · intro o
    cases o with
    | none => change (0 : ℝ) ≤ 2; norm_num
    | some j => rw [classifyPreparation_cost]

/-- The high branch uses a fresh, exactly uniform active eligible pivot. -/
noncomputable def eligibleHigh {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n) :
    Preparation (Fin n) LazyLetter (EligibleLabel n) :=
  (eligibleStep hk e ∅).bind fun o => match o with
    | none => Preparation.pure .fail
    | some i => eligibleAfterPivot (e i)

end MonoidProduct.M2
