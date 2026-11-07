import MonoidProduct.Infix.CappedQueryAdaptive

/-!
# Physical-coordinate pullback of preparations

A preparation on finitely many logical coordinates can read them through any
map to physical coordinates. Each logical query-factor block is placed at its
physical coordinate; repeated coordinates remain orthogonal. No circuit
embedding assumption or even injectivity of the coordinate map is needed.
-/

namespace MonoidProduct.Infix.CappedQueryStopped.Preparation

open QuantumQueryComplexity QueryGram
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {I J S O K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O] [Fintype K]

/-- Place each logical query-factor block at its physical coordinate. -/
def pullFactor (e : J → I) (u : (J → S) → J → K → ℝ)
    (x : I → S) (i : I) (z : J × K) : ℝ :=
  if e z.1 = i then u (x ∘ e) z.1 z.2 else 0

/-- Inner product of the query blocks at a fixed physical coordinate. -/
theorem pullFactor_dot (e : J → I) (u v : (J → S) → J → K → ℝ)
    (x y : I → S) (i : I) :
    dot (pullFactor e u x i) (pullFactor e v y i) =
      ∑ j, if e j = i then dot (u (x ∘ e) j) (v (y ∘ e) j) else 0 := by
  unfold dot pullFactor
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : e j = i <;> simp [h]

/-- Pullback preserves the exact filtered query constraint. -/
theorem pullFactor_constraint (e : J → I) (u v : (J → S) → J → K → ℝ)
    (x y : I → S) :
    filteredSum (pullFactor e u) (pullFactor e v) x y =
      filteredSum u v (x ∘ e) (y ∘ e) := by
  unfold filteredSum
  have he (i : I) : (if x i = y i then 0 else
      ∑ z, pullFactor e u x i z * pullFactor e v y i z) =
      ∑ j, if e j = i then
        (if x i = y i then 0 else dot (u (x ∘ e) j) (v (y ∘ e) j)) else 0 := by
    change (if x i = y i then 0 else dot (pullFactor e u x i) (pullFactor e v y i)) = _
    rw [pullFactor_dot]
    by_cases h : x i = y i <;> simp [h]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [Function.comp_def, dot]

/-- Pullback preserves both query-family loads exactly. -/
theorem pullFactor_load (e : J → I) (u : (J → S) → J → K → ℝ) (x : I → S) :
    (∑ i, dot (pullFactor e u x i) (pullFactor e u x i)) =
      ∑ j, dot (u (x ∘ e) j) (u (x ∘ e) j) := by
  simp_rw [pullFactor_dot]
  rw [Finset.sum_comm]
  simp

/-- Interpret all logical queries through a fixed physical-coordinate map. -/
def pullback (P : Preparation J S O) (e : J → I) : Preparation I S O where
  H := P.H
  K := J × P.K
  state x := P.state (x ∘ e)
  readout := P.readout
  u := pullFactor e P.u
  v := pullFactor e P.v
  cost x := P.cost (x ∘ e)
  norm x := P.norm (x ∘ e)
  constraint x y := by rw [pullFactor_constraint]; exact P.constraint _ _
  load_u x := by rw [pullFactor_load]; exact P.load_u _
  load_v x := by rw [pullFactor_load]; exact P.load_v _

/-- Coordinate pullback leaves the measured law unchanged on the restricted input. -/
theorem pullback_prob (P : Preparation J S O) (e : J → I) (x : I → S) (o : O) :
    (P.pullback e).prob x o = P.prob (x ∘ e) o := rfl

/-- Coordinate pullback incurs no additional physical-query cost. -/
theorem pullback_cost (P : Preparation J S O) (e : J → I) (x : I → S) :
    (P.pullback e).cost x = P.cost (x ∘ e) := rfl

/-- The measured probabilities of a finite preparation sum to one. -/
theorem sum_prob (P : Preparation I S O) (x : I → S) : ∑ o, P.prob x o = 1 := by
  have h := P.gram_data.2.2.1 x
  simpa only [labelKernel_diag] using h

/-- Each preparation output has probability at most one. -/
theorem prob_le_one (P : Preparation I S O) (x : I → S) (o : O) : P.prob x o ≤ 1 := by
  rw [← P.sum_prob x]
  exact Finset.single_le_sum (fun r _ => P.prob_nonneg x r) (Finset.mem_univ o)

/-- Nonnegative squared query loads force every preparation's cost bound to be nonnegative. -/
theorem cost_nonneg (P : Preparation I S O) (x : I → S) : 0 ≤ P.cost x := by
  have h0 : 0 ≤ ∑ i, dot (P.u x i) (P.u x i) := by
    apply Finset.sum_nonneg
    intro i _
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have h := P.load_u x
  linarith

/-- Injective label conversion preserves each original outcome's probability. -/
theorem relabel_prob_of_injective {R : Type} [Fintype R] [DecidableEq R]
    (P : Preparation I S O) (f : O → R) (hf : Function.Injective f)
    (x : I → S) (o : O) : (P.relabel f).prob x (f o) = P.prob x o := by
  rw [relabel_prob]
  simp [hf.eq_iff]

end MonoidProduct.Infix.CappedQueryStopped.Preparation
