import MonoidProduct.Infix.QueryGram
import QuantumQueryComplexity.Quantum.Algorithm

/-!
# Concrete finite-query preparation factors

The preparation factorization is extracted directly from the existing complex
`QAlg` model. The physical idle sector contributes no cost. All local Gram and
norm preservation facts are proved from the actual oracle and unitary gates.
-/

namespace MonoidProduct.Infix.CappedQuery

open QuantumQueryComplexity
open scoped BigOperators Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

/-- Real and imaginary coordinates of a finite complex state. -/
def realify {H : Type} (ψ : H → ℂ) : H ⊕ H → ℝ :=
  Sum.elim (fun h => (ψ h).re) (fun h => (ψ h).im)

/-- Realification preserves the real part of the Hermitian inner product. -/
theorem dot_realify {H : Type} [Fintype H] (ψ φ : H → ℂ) :
    QueryGram.dot (realify ψ) (realify φ) = (qInner ψ φ).re := by
  simp only [QueryGram.dot, realify, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    qInner_def, Complex.re_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  simp [Complex.mul_re]

/-- Realification preserves squared norm. -/
theorem norm_realify {H : Type} [Fintype H] (ψ : H → ℂ) :
    QueryGram.dot (realify ψ) (realify ψ) = qNormSq ψ := by
  classical
  rw [dot_realify, qInner_self, Complex.ofReal_re]

variable {I S O W : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype W] [DecidableEq W]

/-- A fixed query-index sector, including the idle sector. -/
def sector (ψ : QBasis I S W → ℂ) (i : Option I) : Option S × W → ℂ :=
  fun z => ψ (i, z)

/-- The global inner product is the idle contribution plus all active sectors. -/
theorem inner_sectors (ψ φ : QBasis I S W → ℂ) :
    qInner ψ φ = qInner (sector ψ none) (sector φ none) +
      ∑ i, qInner (sector ψ (some i)) (sector φ (some i)) := by
  simp only [qInner_def, Fintype.sum_prod_type, Fintype.sum_option, sector]

/-- The physical value oracle restricted to a fixed query sector. -/
def answerPerm (s : S) : (Option S × W) ≃ (Option S × W) :=
  Equiv.prodCongr (Equiv.swap none (some s)) (Equiv.refl W)

/-- Inner products are preserved by a common finite permutation. -/
theorem inner_precomp_equiv {H : Type} [Fintype H] (e : H ≃ H) (ψ φ : H → ℂ) :
    qInner (fun h => ψ (e h)) (fun h => φ (e h)) = qInner ψ φ :=
  Equiv.sum_comp e (fun h => star (ψ h) * φ h)

/-- Actual active pre-query amplitudes, converted to real coordinates. -/
def pre (A : QAlg I S O W) (x : I → S) (t : ℕ) (i : I) :=
  realify (sector (A.state x t) (some i))

/-- Actual active post-oracle amplitudes, converted to real coordinates. -/
def post (A : QAlg I S O W) (x : I → S) (t : ℕ) (i : I) :=
  realify (fun z => sector (A.state x t) (some i) (answerPerm (x i) z))

/-- The concrete oracle preserves each active sector's norm. -/
theorem post_norm (A : QAlg I S O W) (x : I → S) (t : ℕ) (i : I) :
    QueryGram.dot (post A x t i) (post A x t i) =
      QueryGram.dot (pre A x t i) (pre A x t i) := by
  unfold post pre
  rw [dot_realify, dot_realify, inner_precomp_equiv]

/-- Equal input symbols give equal physical oracle actions on that query sector. -/
theorem same_symbol (A : QAlg I S O W) (x y : I → S) (t : ℕ) (i : I)
    (h : x i = y i) :
    QueryGram.dot (pre A x t i) (pre A y t i) =
      QueryGram.dot (post A x t i) (post A y t i) := by
  unfold post pre
  rw [dot_realify, dot_realify, h, inner_precomp_equiv]

/-- The real Gram matrix of the concrete algorithm's intermediate states. -/
def gram (A : QAlg I S O W) (t : ℕ) (x y : I → S) : ℝ :=
  (qInner (A.state x t) (A.state y t)).re

/-- Unitary gates and idle-sector cancellation prove the query-number Gram
recurrence; no abstract evolution assumption is needed. -/
theorem gram_step (A : QAlg I S O W) (x y : I → S) (t : ℕ) :
    gram A t x y - gram A (t + 1) x y =
      ∑ i, (QueryGram.dot (pre A x t i) (pre A y t i) -
        QueryGram.dot (post A x t i) (post A y t i)) := by
  unfold gram
  rw [QAlg.state_succ, QAlg.state_succ,
    qInner_mulVec_mulVec (A.step_unitary (t + 1))]
  rw [inner_sectors (A.state x t), inner_sectors (oracleMat x *ᵥ A.state x t)]
  have hidle (z : I → S) : sector (oracleMat z *ᵥ A.state z t) none =
      sector (A.state z t) none := by
    funext r
    exact oracleMat_mulVec_apply_none z _ r.1 r.2
  have hactive (z : I → S) (i : I) : sector (oracleMat z *ᵥ A.state z t) (some i) =
      fun r => sector (A.state z t) (some i) (answerPerm (z i) r) := by
    funext r
    exact oracleMat_mulVec_apply_some z _ i r.1 r.2
  simp_rw [hidle, hactive, Complex.add_re, Complex.re_sum]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pre, post, dot_realify]

/-- Input-independent initialization has Gram entry one. -/
theorem gram_zero (A : QAlg I S O W) (x y : I → S) : gram A 0 x y = 1 := by
  unfold gram
  rw [QAlg.state_zero, QAlg.state_zero, qInner_self, Complex.ofReal_re]
  exact A.state_isQState x 0

/-- The expected charge at one query number is its non-idle probability. -/
def activeProbability (A : QAlg I S O W) (x : I → S) (t : ℕ) : ℝ :=
  ∑ i, qNormSq (sector (A.state x t) (some i))

/-- Active probability is nonnegative. -/
theorem activeProbability_nonneg (A : QAlg I S O W) (x : I → S) (t : ℕ) :
    0 ≤ activeProbability A x t :=
  Finset.sum_nonneg fun _ _ => qNormSq_nonneg _

/-- At one query number the non-idle probability is at most one. -/
theorem activeProbability_le_one (A : QAlg I S O W) (x : I → S) (t : ℕ) :
    activeProbability A x t ≤ 1 := by
  have h := inner_sectors (A.state x t) (A.state x t)
  simp_rw [qInner_self] at h
  have hr := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.add_re, Complex.re_sum] at hr
  have hn := A.state_isQState x t
  change qNormSq (A.state x t) = 1 at hn
  have h0 := qNormSq_nonneg (sector (A.state x t) none)
  change (∑ i, qNormSq (sector (A.state x t) (some i))) ≤ 1
  linarith

/-- Total non-idle query mass through the fixed finite cap. -/
def activeCost (A : QAlg I S O W) (T : ℕ) (x : I → S) : ℝ :=
  ∑ t : Fin T, activeProbability A x t

/-- The total active charge is bounded by the deterministic query cap. -/
theorem activeCost_le_cap (A : QAlg I S O W) (T : ℕ) (x : I → S) :
    activeCost A T x ≤ T := by
  calc
    activeCost A T x ≤ ∑ _ : Fin T, (1 : ℝ) :=
      Finset.sum_le_sum fun t _ => activeProbability_le_one A x t
    _ = T := by simp

/-- The concrete active cost agrees with the amplitude expression used by QueryGram. -/
theorem activeCost_eq_mass (A : QAlg I S O W) (T : ℕ) (x : I → S) :
    activeCost A T x = QueryGram.activeMass T (pre A) x := by
  simp only [activeCost, activeProbability, QueryGram.activeMass, pre, norm_realify]

/-- Every existing finite `QAlg` yields explicit real preparation factors with
both loads exactly twice its non-idle query mass. This is independent of any
claim that the circuit realizes a particular stopped measured procedure. -/
theorem preparation (A : QAlg I S O W) (T : ℕ) :
    (∀ x y, QuantumQueryComplexity.filteredSum
      (QueryGram.U T (pre A) (post A)) (QueryGram.V T (pre A) (post A)) x y =
      1 - (qInner (A.state x T) (A.state y T)).re) ∧
    (∀ x, (∑ i, QueryGram.dot (QueryGram.U T (pre A) (post A) x i)
        (QueryGram.U T (pre A) (post A) x i)) = 2 * activeCost A T x ∧
      (∑ i, QueryGram.dot (QueryGram.V T (pre A) (post A) x i)
        (QueryGram.V T (pre A) (post A) x i)) = 2 * activeCost A T x) := by
  constructor
  · intro x y
    rw [QueryGram.filteredSum_eq_gram_difference T (pre A) (post A) (gram A)
      (fun x y t i h => same_symbol A x y t i h) (fun x y t => gram_step A x y t), gram_zero]
    rfl
  · intro x
    rw [activeCost_eq_mass]
    exact QueryGram.loads_eq_twice_activeMass T (pre A) (post A) x
      (fun t i => post_norm A x t i)

end MonoidProduct.Infix.CappedQuery
