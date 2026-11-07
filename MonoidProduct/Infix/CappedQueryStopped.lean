import MonoidProduct.Infix.CappedQuery
import QuantumQueryComplexity.Quantum.FirstOf
import QuantumQueryComplexity.Duality.GramOn

/-!
# Retained histories for stopped independent trials

Each measured trial is an actual `OTrial`. For the stopped composition we retain
its complete final basis outcome. Success stops immediately; failure retains
that history and runs the next trial in a fresh workspace. The finite real
history states have exactly these classical probabilities. Their preparation
factors are composed directly, not extracted from the fixed-budget `firstOf`
compiler. Costs therefore obey the genuine stopped expectation recurrence.
-/

namespace MonoidProduct.Infix.CappedQueryStopped

open QuantumQueryComplexity
open QueryGram
open scoped BigOperators Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-- Tensor product of finite real vectors. -/
def tensor {H J : Type} (a : H → ℝ) (b : J → ℝ) : H × J → ℝ :=
  fun z => a z.1 * b z.2

/-- Inner product of real tensor products. -/
theorem dot_tensor {H J : Type} [Fintype H] [Fintype J]
    (a c : H → ℝ) (b d : J → ℝ) :
    dot (tensor a b) (tensor c d) = dot a c * dot b d := by
  simp only [dot, tensor, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro h _
  ring

/-- Inner product of orthogonal sums. -/
theorem dot_plus {H J : Type} [Fintype H] [Fintype J]
    (a c : H → ℝ) (b d : J → ℝ) :
    dot (Sum.elim a b) (Sum.elim c d) = dot a c + dot b d := by
  simp [dot, Fintype.sum_sum_type]

/-- Restriction of a real state to an outcome event. -/
def restrict {H : Type} (event : H → Bool) (a : H → ℝ) : H → ℝ :=
  fun h => if event h then a h else 0

/-- The two complementary outcome events partition the state Gram matrix. -/
theorem dot_partition {H : Type} [Fintype H] (event : H → Bool) (a b : H → ℝ) :
    dot (restrict event a) (restrict event b) +
      dot (restrict (fun h => !event h) a) (restrict (fun h => !event h) b) = dot a b := by
  simp only [dot, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  cases he : event h <;> simp [restrict, he]

/-- Retained-history state: a terminal outcome from the first trial, or its
failure history tensored with the next independent trial's entire state. -/
def stoppedState {H J : Type} (fail : H → Bool) (a : H → ℝ) (b : J → ℝ) :
    H ⊕ (H × J) → ℝ :=
  Sum.elim (restrict (fun h => !fail h) a) (tensor (restrict fail a) b)

/-- Exact Gram identity for stopped retained histories. -/
theorem stoppedState_gram {H J : Type} [Fintype H] [Fintype J]
    (fail : H → Bool) (a c : H → ℝ) (b d : J → ℝ) :
    dot (stoppedState fail a b) (stoppedState fail c d) =
      dot a c - dot (restrict fail a) (restrict fail c) +
        dot (restrict fail a) (restrict fail c) * dot b d := by
  rw [stoppedState, stoppedState, dot_plus, dot_tensor]
  have h := dot_partition fail a c
  linarith

/-- A stopped composition of unit trial states is again a unit state. -/
theorem stoppedState_norm {H J : Type} [Fintype H] [Fintype J]
    (fail : H → Bool) (a : H → ℝ) (b : J → ℝ)
    (ha : dot a a = 1) (hb : dot b b = 1) :
    dot (stoppedState fail a b) (stoppedState fail a b) = 1 := by
  rw [stoppedState_gram, ha, hb]
  ring

/-- Preparation factors for stopped trials: first-trial factors plus second-trial
factors tensored with the retained failure history of the first. -/
def stoppedFactor {X I H K L : Type} (fail : H → Bool) (ψ : X → H → ℝ)
    (u : X → I → K → ℝ) (v : X → I → L → ℝ) (x : X) (i : I) : K ⊕ (H × L) → ℝ :=
  Sum.elim (u x i) (tensor (restrict fail (ψ x)) (v x i))

/-- Stopped-composition factorization of its full preparation kernel. -/
theorem stoppedFactor_constraint {I S H J K L : Type}
    [Fintype I] [DecidableEq S] [Fintype H] [Fintype J] [Fintype K] [Fintype L]
    (fail : H → Bool) (ψ : (I → S) → H → ℝ) (φ : (I → S) → J → ℝ)
    (u v : (I → S) → I → K → ℝ) (u' v' : (I → S) → I → L → ℝ)
    (hP : ∀ x y, filteredSum u v x y = 1 - dot (ψ x) (ψ y))
    (hQ : ∀ x y, filteredSum u' v' x y = 1 - dot (φ x) (φ y))
    (x y : I → S) :
    filteredSum (stoppedFactor fail ψ u u') (stoppedFactor fail ψ v v') x y =
      1 - dot (stoppedState fail (ψ x) (φ x)) (stoppedState fail (ψ y) (φ y)) := by
  have he : filteredSum (stoppedFactor fail ψ u u') (stoppedFactor fail ψ v v') x y =
      filteredSum u v x y + dot (restrict fail (ψ x)) (restrict fail (ψ y)) *
        filteredSum u' v' x y := by
    unfold filteredSum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with h
    · ring
    · change dot (stoppedFactor fail ψ u u' x i) (stoppedFactor fail ψ v v' y i) = _
      rw [stoppedFactor, stoppedFactor, dot_plus, dot_tensor]
      rfl
  rw [he, hP, hQ, stoppedState_gram]
  ring

/-- Exact load recurrence: the continuation load is weighted by actual failure probability. -/
theorem stoppedFactor_load {X I H K L : Type}
    [Fintype I] [Fintype H] [Fintype K] [Fintype L]
    (fail : H → Bool) (ψ : X → H → ℝ)
    (u : X → I → K → ℝ) (u' : X → I → L → ℝ) (x : X) :
    (∑ i, dot (stoppedFactor fail ψ u u' x i) (stoppedFactor fail ψ u u' x i)) =
      (∑ i, dot (u x i) (u x i)) +
        dot (restrict fail (ψ x)) (restrict fail (ψ x)) *
          (∑ i, dot (u' x i) (u' x i)) := by
  simp only [stoppedFactor, dot_plus, dot_tensor, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Probability of a classical readout in a finite real state. -/
def mass {H O : Type} [Fintype H] [DecidableEq O]
    (readout : H → O) (ψ : H → ℝ) (o : O) : ℝ :=
  ∑ h, if readout h = o then ψ h * ψ h else 0

/-- A readout on an orthogonal sum adds the component probabilities. -/
theorem mass_plus {H J O : Type} [Fintype H] [Fintype J] [DecidableEq O]
    (r : H → O) (s : J → O) (a : H → ℝ) (b : J → ℝ) (o : O) :
    mass (Sum.elim r s) (Sum.elim a b) o = mass r a o + mass s b o := by
  simp only [mass, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- Reading only the second tensor factor multiplies its law by the first factor's norm. -/
theorem mass_tensor_snd {H J O : Type} [Fintype H] [Fintype J] [DecidableEq O]
    (r : J → O) (a : H → ℝ) (b : J → ℝ) (o : O) :
    mass (fun z : H × J => r z.2) (tensor a b) o = dot a a * mass r b o := by
  simp only [mass, tensor, dot, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro h _
  split_ifs <;> ring

/-- Realifying a quantum state and duplicating its readout preserves every outcome law. -/
theorem realify_mass {H O : Type} [Fintype H] [DecidableEq O]
    (readout : H → O) (ψ : H → ℂ) (o : O) :
    mass (Sum.elim readout readout) (CappedQuery.realify ψ) o = qProb readout ψ o := by
  simp only [mass, qProb, CappedQuery.realify, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  by_cases he : readout h = o <;> simp [he, Complex.normSq_apply]

/-- A finite real preparation, including its physical-query factors and input-dependent
cost bound. This object is constructed below from actual quantum trials. -/
structure Preparation (I S O : Type) [Fintype I] [DecidableEq S] where
  /-- Retained final history coordinates. -/
  H : Type
  /-- Finite retained histories. -/
  [fH : Fintype H]
  /-- Query-factor coordinates. -/
  K : Type
  /-- Finite query-factor dimension. -/
  [fK : Fintype K]
  /-- Normalized real states. -/
  state : (I → S) → H → ℝ
  /-- Classical readout of the retained history. -/
  readout : H → O
  /-- First query factors. -/
  u : (I → S) → I → K → ℝ
  /-- Second query factors. -/
  v : (I → S) → I → K → ℝ
  /-- Input-dependent expected-cost bound. -/
  cost : (I → S) → ℝ
  /-- The history states have unit norm. -/
  norm : ∀ x, dot (state x) (state x) = 1
  /-- Exact preparation kernel. -/
  constraint : ∀ x y, filteredSum u v x y = 1 - dot (state x) (state y)
  /-- First-family query load. -/
  load_u : ∀ x, (∑ i, dot (u x i) (u x i)) ≤ 2 * cost x
  /-- Second-family query load. -/
  load_v : ∀ x, (∑ i, dot (v x i) (v x i)) ≤ 2 * cost x

attribute [instance] Preparation.fH Preparation.fK

namespace Preparation

variable {I S O : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O]

/-- Outcome law of a retained-history preparation. -/
def prob (P : Preparation I S O) (x : I → S) (o : O) : ℝ :=
  mass P.readout (P.state x) o

/-- Every outcome probability is nonnegative. -/
theorem prob_nonneg (P : Preparation I S O) (x : I → S) (o : O) : 0 ≤ P.prob x o := by
  apply Finset.sum_nonneg
  intro h _
  split_ifs
  · exact mul_self_nonneg _
  · exact le_rfl

/-- A concrete capped quantum algorithm supplies a preparation with cost its cap. -/
def ofQAlg {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg I S O W) (T : ℕ) : Preparation I S O where
  H := QBasis I S W ⊕ QBasis I S W
  K := Fin T × (((Option S × W) ⊕ (Option S × W)) ⊕
    ((Option S × W) ⊕ (Option S × W)))
  state x := CappedQuery.realify (A.state x T)
  readout := Sum.elim A.readout A.readout
  u := U T (CappedQuery.pre A) (CappedQuery.post A)
  v := V T (CappedQuery.pre A) (CappedQuery.post A)
  cost _ := T
  norm x := by rw [CappedQuery.norm_realify]; exact A.state_isQState x T
  constraint x y := by rw [CappedQuery.dot_realify]; exact (CappedQuery.preparation A T).1 x y
  load_u x := by
    rw [(CappedQuery.preparation A T).2 x |>.1]
    exact mul_le_mul_of_nonneg_left (CappedQuery.activeCost_le_cap A T x) (by norm_num)
  load_v x := by
    rw [(CappedQuery.preparation A T).2 x |>.2]
    exact mul_le_mul_of_nonneg_left (CappedQuery.activeCost_le_cap A T x) (by norm_num)

/-- The concrete preparation has exactly the algorithm's measured outcome distribution. -/
theorem ofQAlg_prob {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg I S O W) (T : ℕ) (x : I → S) (o : O) :
    (ofQAlg A T).prob x o = A.prob x T o :=
  realify_mass A.readout (A.state x T) o

/-- Bundle a library optional-output trial without changing its probabilities. -/
def ofTrial (T : OTrial I S O) : Preparation I S (Option O) := ofQAlg T.alg T.q

/-- Concrete trial preparation preserves its optional-output law exactly. -/
theorem ofTrial_prob (T : OTrial I S O) (x : I → S) (o : Option O) :
    (ofTrial T).prob x o = T.pr x o := ofQAlg_prob T.alg T.q x o

/-- The outcome event on which another independent trial is run. -/
def fail (P : Preparation I S (Option O)) : P.H → Bool := fun h => decide (P.readout h = none)

/-- Squared failure-history norm is exactly the trial's failure probability. -/
theorem failure_norm (P : Preparation I S (Option O)) (x : I → S) :
    dot (restrict P.fail (P.state x)) (restrict P.fail (P.state x)) = P.prob x none := by
  unfold dot restrict fail prob mass
  apply Finset.sum_congr rfl
  intro h _
  by_cases he : P.readout h = none <;> simp [he]

/-- Stopped first-success composition retaining complete independent histories.
Its cost is the first cost plus failure probability times continuation cost. -/
def orElse (P Q : Preparation I S (Option O)) : Preparation I S (Option O) where
  H := P.H ⊕ (P.H × Q.H)
  K := P.K ⊕ (P.H × Q.K)
  state x := stoppedState P.fail (P.state x) (Q.state x)
  readout := Sum.elim P.readout (fun z => Q.readout z.2)
  u := stoppedFactor P.fail P.state P.u Q.u
  v := stoppedFactor P.fail P.state P.v Q.v
  cost x := P.cost x + P.prob x none * Q.cost x
  norm x := stoppedState_norm P.fail _ _ (P.norm x) (Q.norm x)
  constraint x y := stoppedFactor_constraint P.fail P.state Q.state P.u P.v Q.u Q.v
    P.constraint Q.constraint x y
  load_u x := by
    rw [stoppedFactor_load, failure_norm]
    have h := mul_le_mul_of_nonneg_left (Q.load_u x) (P.prob_nonneg x none)
    linarith [P.load_u x]
  load_v x := by
    rw [stoppedFactor_load, failure_norm]
    have h := mul_le_mul_of_nonneg_left (Q.load_v x) (P.prob_nonneg x none)
    linarith [P.load_v x]

/-- Exact first-success outcome law of the stopped-history construction. -/
theorem orElse_prob (P Q : Preparation I S (Option O)) (x : I → S) (o : Option O) :
    (P.orElse Q).prob x o = (if o = none then 0 else P.prob x o) +
      P.prob x none * Q.prob x o := by
  change mass (Sum.elim P.readout (fun z : P.H × Q.H => Q.readout z.2))
    (stoppedState P.fail (P.state x) (Q.state x)) o = _
  rw [stoppedState, mass_plus, mass_tensor_snd, failure_norm]
  congr 1
  unfold mass prob
  by_cases ho : o = none
  · subst o
    simp only [ite_true]
    apply Finset.sum_eq_zero
    intro h _
    by_cases he : P.readout h = none <;> simp [restrict, fail, he]
  · simp only [ho, ite_false]
    apply Finset.sum_congr rfl
    intro h _
    by_cases he : P.readout h = o
    · simp [restrict, fail, he, ho]
    · simp [he]

/-- Zero-query terminal failure used at the end of a finite stopped list. -/
def never : Preparation I S (Option O) where
  H := Unit
  K := Empty
  state _ _ := 1
  readout _ := none
  u _ _ := Empty.elim
  v _ _ := Empty.elim
  cost _ := 0
  norm _ := by simp [dot]
  constraint _ _ := by simp [filteredSum, dot]
  load_u _ := by simp [dot]
  load_v _ := by simp [dot]

/-- The zero-query terminal preparation outputs failure with certainty. -/
theorem never_prob (x : I → S) (o : Option O) :
    (never : Preparation I S (Option O)).prob x o = if o = none then 1 else 0 := by
  change (∑ _ : Unit, if (none : Option O) = o then (1 : ℝ) * 1 else 0) = _
  simp [eq_comm]

/-- Direct finite retained-history construction for a list of actual independent trials. -/
def firstOf : List (OTrial I S O) → Preparation I S (Option O)
  | [] => never
  | T :: ts => (ofTrial T).orElse (firstOf ts)

/-- Operational expected cost of running independent trials only until the first success. -/
noncomputable def stoppedCost (x : I → S) : List (OTrial I S O) → ℝ
  | [] => 0
  | T :: ts => T.q + T.pr x none * stoppedCost x ts

/-- The preparation cost is exactly the stopped expectation, not the fixed cap. -/
theorem firstOf_cost (ts : List (OTrial I S O)) (x : I → S) :
    (firstOf ts).cost x = stoppedCost x ts := by
  induction ts with
  | nil => rfl
  | cons T ts ih =>
    change (T.q : ℝ) + (ofTrial T).prob x none * (firstOf ts).cost x = _
    rw [ofTrial_prob, ih]
    rfl

/-- All output probabilities agree with the established `OTrial.firstOf` law,
while the preparation's load uses the smaller stopped expected cost. -/
theorem firstOf_prob (ts : List (OTrial I S O)) (x : I → S) (o : Option O) :
    (firstOf ts).prob x o = (OTrial.firstOf ts).pr x o := by
  induction ts with
  | nil =>
    rw [firstOf, never_prob, OTrial.firstOf]
    cases o with
    | none => simp [OTrial.pr_never_none]
    | some o => simp [OTrial.pr_never_some]
  | cons T ts ih =>
    rw [firstOf, orElse_prob, ofTrial_prob, ofTrial_prob, ih, OTrial.firstOf]
    cases o with
    | none => simp [OTrial.pr_orElse_none]
    | some o => simp [OTrial.pr_orElse_some]

/-- The Gram matrix of finite real vectors. -/
def kernel {X H : Type} [Fintype H] (ψ : X → H → ℝ) : Matrix X X ℝ :=
  fun x y => dot (ψ x) (ψ y)

/-- Every concrete finite real Gram matrix is positive semidefinite. -/
theorem kernel_posSemidef {X H : Type} [Fintype X] [Fintype H] (ψ : X → H → ℝ) :
    (kernel ψ).PosSemidef := by
  classical
  let M : Matrix X H ℝ := Matrix.of ψ
  have he : kernel ψ = M * Matrix.conjTranspose M := by
    ext x y
    simp [kernel, dot, M, Matrix.mul_apply]
  rw [he]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- PSD query Gram matrix of both preparation factor families. -/
def queryKernel (P : Preparation I S O) :
    Matrix (GramIdxOn (I → S) I) (GramIdxOn (I → S) I) ℝ :=
  kernel (fun z => if z.2.2 then P.v z.1 z.2.1 else P.u z.1 z.2.1)

/-- PSD kernel of the part of the retained state carrying label `o`. -/
def labelKernel (P : Preparation I S O) (o : O) : Matrix (I → S) (I → S) ℝ :=
  kernel (fun x => restrict (fun h => decide (P.readout h = o)) (P.state x))

/-- Every label kernel is positive semidefinite. -/
theorem labelKernel_posSemidef (P : Preparation I S O) (o : O) :
    (P.labelKernel o).PosSemidef := kernel_posSemidef _

/-- The preparation query Gram matrix is positive semidefinite. -/
theorem queryKernel_posSemidef (P : Preparation I S O) :
    P.queryKernel.PosSemidef := kernel_posSemidef _

/-- Label kernels sum to the full retained-history Gram matrix. -/
theorem sum_labelKernel (P : Preparation I S O) (x y : I → S) :
    ∑ o, P.labelKernel o x y = dot (P.state x) (P.state y) := by
  unfold labelKernel kernel dot
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  simp [restrict]

/-- Label diagonals are the actual outcome probabilities. -/
theorem labelKernel_diag (P : Preparation I S O) (x : I → S) (o : O) :
    P.labelKernel o x x = P.prob x o := by
  unfold labelKernel kernel dot prob mass
  apply Finset.sum_congr rfl
  intro h _
  by_cases he : P.readout h = o <;> simp [restrict, he]

/-- Ready-to-use PSD preparation data for `Purification.purify_labels`: exact
kernel, normalized label masses, and both loads bounded by twice stopped cost. -/
theorem gram_data (P : Preparation I S O) :
    P.queryKernel.PosSemidef ∧ (∀ o, (P.labelKernel o).PosSemidef) ∧
    (∀ x, ∑ o, P.labelKernel o x x = 1) ∧
    (∀ x y, gramROn (fun x : I → S => x) P.queryKernel x y =
      1 - ∑ o, P.labelKernel o x y) ∧
    (∀ b x, gramCostOn P.queryKernel b x ≤ 2 * P.cost x) := by
  refine ⟨P.queryKernel_posSemidef, P.labelKernel_posSemidef, ?_, ?_, ?_⟩
  · intro x
    rw [sum_labelKernel, P.norm]
  · intro x y
    rw [sum_labelKernel]
    exact P.constraint x y
  · intro b x
    cases b
    · exact P.load_u x
    · exact P.load_v x

end Preparation

end MonoidProduct.Infix.CappedQueryStopped
