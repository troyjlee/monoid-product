import MonoidProduct.Infix.CappedQueryStopped
import Mathlib.Analysis.Real.Sqrt

/-!
# Adaptive finite retained-history preparations

Outcome-dependent continuation and classical random seeds are realized by
finite real history vectors. The composition preserves the operational
conditional probability law and charges expected continuation cost. It is a
Gram construction from concrete preparations, not a fixed-budget circuit claim.
-/

namespace MonoidProduct.Infix.CappedQueryStopped.Preparation

open QuantumQueryComplexity QueryGram
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {I S O R : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R]

/-- State of an outcome-dependent independent continuation, retaining its branch label
and complete first-trial history. -/
def branchState (P : Preparation I S O) (Q : O → Preparation I S R) (x : I → S) :
    (Σ o, P.H × (Q o).H) → ℝ :=
  fun z => tensor (restrict (fun h => decide (P.readout h = z.1)) (P.state x))
    ((Q z.1).state x) z.2

/-- Exact outcome-branch Gram formula. -/
theorem branchState_gram (P : Preparation I S O) (Q : O → Preparation I S R)
    (x y : I → S) : dot (branchState P Q x) (branchState P Q y) =
      ∑ o, P.labelKernel o x y * dot ((Q o).state x) ((Q o).state y) := by
  unfold dot branchState
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro o _
  exact dot_tensor (restrict (fun h => decide (P.readout h = o)) (P.state x))
    (restrict (fun h => decide (P.readout h = o)) (P.state y))
    ((Q o).state x) ((Q o).state y)

/-- Adaptive history states are normalized. -/
theorem branchState_norm (P : Preparation I S O) (Q : O → Preparation I S R)
    (x : I → S) : dot (branchState P Q x) (branchState P Q x) = 1 := by
  rw [branchState_gram]
  simp_rw [Preparation.norm, mul_one]
  rw [sum_labelKernel, P.norm]

/-- Query factors for adaptive continuation, indexed by the retained outcome. -/
def branchFactor {K : Type} (P : Preparation I S O) (Q : O → Preparation I S R)
    (u : (I → S) → I → K → ℝ) (v : ∀ o, (I → S) → I → (Q o).K → ℝ)
    (x : I → S) (i : I) : K ⊕ (Σ o, P.H × (Q o).K) → ℝ :=
  Sum.elim (u x i) (fun z => tensor
    (restrict (fun h => decide (P.readout h = z.1)) (P.state x)) (v z.1 x i) z.2)

/-- Local Gram formula for adaptive query factors. -/
theorem branchFactor_dot {K : Type} [Fintype K]
    (P : Preparation I S O) (Q : O → Preparation I S R)
    (u u' : (I → S) → I → K → ℝ)
    (v v' : ∀ o, (I → S) → I → (Q o).K → ℝ) (x y : I → S) (i : I) :
    dot (branchFactor P Q u v x i) (branchFactor P Q u' v' y i) =
      dot (u x i) (u' y i) + ∑ o, P.labelKernel o x y * dot (v o x i) (v' o y i) := by
  rw [branchFactor, branchFactor, dot_plus]
  congr 1
  unfold dot
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro o _
  exact dot_tensor (restrict (fun h => decide (P.readout h = o)) (P.state x))
    (restrict (fun h => decide (P.readout h = o)) (P.state y)) (v o x i) (v' o y i)

/-- Exact preparation constraint for adaptive continuation. -/
theorem branchFactor_constraint (P : Preparation I S O) (Q : O → Preparation I S R)
    (x y : I → S) :
    filteredSum (branchFactor P Q P.u (fun o => (Q o).u))
      (branchFactor P Q P.v (fun o => (Q o).v)) x y =
      1 - dot (branchState P Q x) (branchState P Q y) := by
  have he : filteredSum (branchFactor P Q P.u (fun o => (Q o).u))
      (branchFactor P Q P.v (fun o => (Q o).v)) x y =
      filteredSum P.u P.v x y + ∑ o, P.labelKernel o x y * filteredSum (Q o).u (Q o).v x y := by
    unfold filteredSum
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : x i = y i
    · simp [h]
    · simp only [h, ite_false]
      exact branchFactor_dot P Q _ _ _ _ x y i
  rw [he, P.constraint, branchState_gram]
  simp_rw [Preparation.constraint, mul_sub, mul_one]
  rw [Finset.sum_sub_distrib, sum_labelKernel]
  ring

/-- Exact adaptive load recurrence. -/
theorem branchFactor_load {K : Type} [Fintype K]
    (P : Preparation I S O) (Q : O → Preparation I S R)
    (u : (I → S) → I → K → ℝ) (v : ∀ o, (I → S) → I → (Q o).K → ℝ)
    (x : I → S) :
    (∑ i, dot (branchFactor P Q u v x i) (branchFactor P Q u v x i)) =
      (∑ i, dot (u x i) (u x i)) +
        ∑ o, P.prob x o * (∑ i, dot (v o x i) (v o x i)) := by
  simp_rw [branchFactor_dot, labelKernel_diag]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

/-- Adaptive composition of prepared trials, with the continuation selected by
its actual measured outcome. Cost is the first expected cost plus the outcome-
weighted expected continuation costs. -/
def bind (P : Preparation I S O) (Q : O → Preparation I S R) : Preparation I S R where
  H := Σ o, P.H × (Q o).H
  K := P.K ⊕ (Σ o, P.H × (Q o).K)
  state := branchState P Q
  readout z := (Q z.1).readout z.2.2
  u := branchFactor P Q P.u (fun o => (Q o).u)
  v := branchFactor P Q P.v (fun o => (Q o).v)
  cost x := P.cost x + ∑ o, P.prob x o * (Q o).cost x
  norm := branchState_norm P Q
  constraint := branchFactor_constraint P Q
  load_u x := by
    rw [branchFactor_load]
    have h := Finset.sum_le_sum (fun o (_ : o ∈ (Finset.univ : Finset O)) =>
      mul_le_mul_of_nonneg_left ((Q o).load_u x) (P.prob_nonneg x o))
    have he : (∑ o, P.prob x o * (2 * (Q o).cost x)) =
        2 * ∑ o, P.prob x o * (Q o).cost x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      ring
    rw [he] at h
    linarith [P.load_u x]
  load_v x := by
    rw [branchFactor_load]
    have h := Finset.sum_le_sum (fun o (_ : o ∈ (Finset.univ : Finset O)) =>
      mul_le_mul_of_nonneg_left ((Q o).load_v x) (P.prob_nonneg x o))
    have he : (∑ o, P.prob x o * (2 * (Q o).cost x)) =
        2 * ∑ o, P.prob x o * (Q o).cost x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      ring
    rw [he] at h
    linarith [P.load_v x]

/-- Adaptive composition has the ordinary conditional probability law. -/
theorem bind_prob (P : Preparation I S O) (Q : O → Preparation I S R)
    (x : I → S) (r : R) : (P.bind Q).prob x r = ∑ o, P.prob x o * (Q o).prob x r := by
  change (∑ z : Σ o, P.H × (Q o).H,
    if (Q z.1).readout z.2.2 = r then branchState P Q x z * branchState P Q x z else 0) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro o _
  change mass (fun z : P.H × (Q o).H => (Q o).readout z.2)
    (tensor (restrict (fun h => decide (P.readout h = o)) (P.state x)) ((Q o).state x)) r = _
  rw [mass_tensor_snd]
  change P.labelKernel o x x * (Q o).prob x r = _
  rw [labelKernel_diag]

/-- A classical seed with a specified finite probability distribution is a
zero-query preparation. Square-root amplitudes retain the seed explicitly. -/
noncomputable def classicalSeed (p : O → ℝ) (hp : ∀ o, 0 ≤ p o) (hs : ∑ o, p o = 1) :
    Preparation I S O where
  H := O
  K := Empty
  state _ o := Real.sqrt (p o)
  readout := id
  u _ _ := Empty.elim
  v _ _ := Empty.elim
  cost _ := 0
  norm _ := by simp only [dot, Real.mul_self_sqrt (hp _)]; exact hs
  constraint _ _ := by
    simp only [filteredSum, Finset.univ_eq_empty, Finset.sum_empty, ite_self,
      dot, Real.mul_self_sqrt (hp _), hs, sub_self, Finset.sum_const_zero]
  load_u _ := by simp [dot]
  load_v _ := by simp [dot]

/-- The retained classical seed has the prescribed probability distribution. -/
theorem classicalSeed_prob (p : O → ℝ) (hp : ∀ o, 0 ≤ p o) (hs : ∑ o, p o = 1)
    (x : I → S) (o : O) : (classicalSeed p hp hs : Preparation I S O).prob x o = p o := by
  change (∑ k, if k = o then Real.sqrt (p k) * Real.sqrt (p k) else 0) = _
  simp [Real.mul_self_sqrt (hp o)]

/-- The exact conditional expected-cost recurrence of adaptive composition. -/
theorem bind_cost (P : Preparation I S O) (Q : O → Preparation I S R) (x : I → S) :
    (P.bind Q).cost x = P.cost x + ∑ o, P.prob x o * (Q o).cost x := rfl

/-- A deterministic label can be returned with no further queries. -/
def pure (o : O) : Preparation I S O where
  H := Unit
  K := Empty
  state _ _ := 1
  readout _ := o
  u _ _ := Empty.elim
  v _ _ := Empty.elim
  cost _ := 0
  norm _ := by simp [dot]
  constraint _ _ := by simp [filteredSum, dot]
  load_u _ := by simp [dot]
  load_v _ := by simp [dot]

/-- A deterministic terminal preparation has a point-mass output distribution. -/
theorem pure_prob (o r : O) (x : I → S) :
    (pure o : Preparation I S O).prob x r = if o = r then 1 else 0 := by
  change (∑ _ : Unit, if o = r then (1 : ℝ) * 1 else 0) = _
  simp

/-- Change the reported label without changing histories, query factors, or costs. -/
def relabel (P : Preparation I S O) (f : O → R) : Preparation I S R where
  H := P.H
  K := P.K
  state := P.state
  readout h := f (P.readout h)
  u := P.u
  v := P.v
  cost := P.cost
  norm := P.norm
  constraint := P.constraint
  load_u := P.load_u
  load_v := P.load_v

/-- Relabeling implements the pushforward of the classical outcome law. -/
theorem relabel_prob (P : Preparation I S O) (f : O → R) (x : I → S) (r : R) :
    (P.relabel f).prob x r = ∑ o, if f o = r then P.prob x o else 0 := by
  change (∑ h, if f (P.readout h) = r then P.state x h * P.state x h else 0) = _
  unfold prob mass
  have he (o : O) : (if f o = r then
      (∑ h, if P.readout h = o then P.state x h * P.state x h else 0) else 0) =
      ∑ h, if f o = r then
        (if P.readout h = o then P.state x h * P.state x h else 0) else 0 := by
    split_ifs <;> simp
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_eq_single (P.readout h)]
  · simp
  · intro o _ hne
    simp [Ne.symm hne]
  · intro hn
    exact False.elim (hn (Finset.mem_univ _))

/-- Mixture of preparations chosen by an independent finite classical seed. -/
noncomputable def mixture (p : O → ℝ) (hp : ∀ o, 0 ≤ p o) (hs : ∑ o, p o = 1)
    (Q : O → Preparation I S R) : Preparation I S R := (classicalSeed p hp hs).bind Q

/-- Mixture cost is exactly the probability-weighted average of component costs. -/
theorem mixture_cost (p : O → ℝ) (hp : ∀ o, 0 ≤ p o) (hs : ∑ o, p o = 1)
    (Q : O → Preparation I S R) (x : I → S) :
    (mixture p hp hs Q).cost x = ∑ o, p o * (Q o).cost x := by
  unfold mixture
  rw [bind_cost]
  simp_rw [classicalSeed_prob]
  exact zero_add _

/-- Mixture output law is exactly the probability-weighted average of component laws. -/
theorem mixture_prob (p : O → ℝ) (hp : ∀ o, 0 ≤ p o) (hs : ∑ o, p o = 1)
    (Q : O → Preparation I S R) (x : I → S) (r : R) :
    (mixture p hp hs Q).prob x r = ∑ o, p o * (Q o).prob x r := by
  unfold mixture
  rw [bind_prob]
  simp_rw [classicalSeed_prob]

end MonoidProduct.Infix.CappedQueryStopped.Preparation
