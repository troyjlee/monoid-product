/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.ThresholdDetector
import MonoidProduct.Infix.QueryGram

/-!
# One step of the exact-certificate assembly

`lem:base` and `prop:lift` of the Jones manuscript turn a measured procedure into an exact dual
for the existence of a target ("From measured procedures to exact certificates"):

> Purify the output. … A valid target pair is a positive terminal, and EMPTY a negative
> terminal. A valid nontarget pair or END specifies the public children. For each child put
> `c_j = (K_j/K)^{1/4}`. On a negative input append to the preparation factor the components
> `σ_x^p ⊗ c_j u_{x_j,i}`. On a positive input append `σ_y^p ⊗ a_j(y) c_j^{-1} v_{y_j,i}`,
> `a_j(y) = r(y_j)/r(y)`, using zero for a negative child. Take orthogonal sums tagged by label
> and child. Since target counts add exactly, `∑_j a_j(y) = 1`. Thus on a shared valid
> nonterminal the child filtered constraints sum to `⟨σ_x^p, σ_y^p⟩`. A terminal cannot be shared
> by opposite-answer inputs. Together with the preparation Gram difference, the filtered sum is
> exactly one.

Every node works on a promise `Ω`, such as the weighted domain `eq:admissible` of `prop:lift`;
its dual is a `PromiseDual`, feasible between positive and negative inputs of `Ω`.

`Step r Ω ι` packages a node's purified preparation: oriented query vectors `pvec`, label states
`σ`, and the children named by each label. On the promise the preparation vectors satisfy the
Gram difference `prep`, and terminal labels are never shared (`term`). `assemble` takes the
children's promise duals and public nonzero scales `c`. A valid label must keep the input in
every child's promise. It builds the exact oriented promise dual of the parent on the same
physical query coordinates, orthogonally summed over labels and children. `assemble_load` gives its
load exactly: the preparation load plus, for each label, the label weight times the weighted
child loads.
-/

namespace MonoidProduct.Jones.CertificateAssembly

open QuantumQueryComplexity MonoidProduct.Infix.QueryGram MonoidProduct.Jones.ThresholdDetector
open scoped BigOperators

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

/-- A finite oriented exact dual for the existence of a target (`0 < r x`) on a promise `Ω`:
feasibility is required only between a positive and a negative input of the promise, as on the
weighted domains `eq:admissible` of `prop:lift`. On the whole input domain it is a `SourceDual`
(`PromiseDual.toSourceDual`). -/
structure PromiseDual (r : (I → S) → ℕ) (Ω : (I → S) → Prop) where
  /-- The workspace of the vectors. -/
  dim : Type
  /-- The workspace is finite. -/
  [fintypeDim : Fintype dim]
  /-- The vector at each input and physical query coordinate. -/
  vec : (I → S) → I → dim → ℝ
  /-- Exact feasibility between every positive and every negative input of the promise. -/
  feasible : ∀ x y, Ω x → Ω y → 0 < r x → r y = 0 → filteredSum vec vec x y = 1

attribute [instance] PromiseDual.fintypeDim

/-- The input load of a promise dual on its physical query coordinates. -/
def PromiseDual.load {r : (I → S) → ℕ} {Ω : (I → S) → Prop} (F : PromiseDual r Ω)
    (x : I → S) : ℝ :=
  ∑ i, ∑ d, F.vec x i d * F.vec x i d

/-- A promise dual on the whole input domain is a `SourceDual`. -/
def PromiseDual.toSourceDual {r : (I → S) → ℕ} {Ω : (I → S) → Prop} (F : PromiseDual r Ω)
    (hΩ : ∀ x, Ω x) : SourceDual r where
  dim := F.dim
  vec := F.vec
  feasible x y hx hy := F.feasible x y (hΩ x) (hΩ y) hx hy

omit [DecidableEq I] [Fintype S] in
/-- The conversion keeps every load. -/
theorem PromiseDual.toSourceDual_load {r : (I → S) → ℕ} {Ω : (I → S) → Prop}
    (F : PromiseDual r Ω) (hΩ : ∀ x, Ω x) (x : I → S) :
    (F.toSourceDual hΩ).load x = F.load x := rfl

/-- One assembly step for the existence of a target (`0 < r x`) on a promise `Ω`: the purified
preparation of a node, with its label states and the children named by each label. -/
structure Step (r : (I → S) → ℕ) (Ω : (I → S) → Prop) (ι : Type) where
  /-- The preparation query workspace. -/
  H : Type
  /-- The preparation query workspace is finite. -/
  [fintypeH : Fintype H]
  /-- Oriented preparation query vectors: positive inputs carry the first family of the
  preparation Gram factorization, negative inputs the second. -/
  pvec : (I → S) → I → H → ℝ
  /-- The output labels. -/
  O : Type
  /-- There are finitely many labels. -/
  [fintypeO : Fintype O]
  /-- The workspace of each label state. -/
  L : O → Type
  /-- Each label workspace is finite. -/
  [fintypeL : ∀ p, Fintype (L p)]
  /-- The purified label states; an invalid label has the zero state. -/
  σ : (I → S) → (p : O) → L p → ℝ
  /-- The public children named by each label; terminal labels name none. -/
  kids : O → Finset ι
  /-- The preparation Gram difference on a positive and a negative input of the promise. -/
  prep : ∀ x y, Ω x → Ω y → 0 < r x → r y = 0 →
    filteredSum pvec pvec x y = 1 - ∑ p, dot (σ x p) (σ y p)
  /-- A terminal label is never valid on both a positive and a negative input of the promise. -/
  term : ∀ p, kids p = ∅ → ∀ x y, Ω x → Ω y → 0 < r x → r y = 0 → σ x p = 0 ∨ σ y p = 0

attribute [instance] Step.fintypeH Step.fintypeO Step.fintypeL

variable {r : (I → S) → ℕ} {Ω : (I → S) → Prop} {ι : Type}

/-- The preparation load of an input. -/
def Step.pload (T : Step r Ω ι) (x : I → S) : ℝ := ∑ i, ∑ h, T.pvec x i h * T.pvec x i h

/-- The weight of child `μ` in an input's own vectors: `(r_μ / r) / c_μ` on a positive input and
`c_μ` on a negative one. The scale `c_μ` is public; the counts are the input's own. -/
noncomputable def weight (r : (I → S) → ℕ) (rc : ι → (I → S) → ℕ) (c : ι → ℝ) (x : I → S)
    (μ : ι) : ℝ :=
  if 0 < r x then ((rc μ x : ℝ) / r x) / c μ else c μ

omit [DecidableEq I] [Fintype S] in
private theorem filteredSum_eq_mul {K : Type} [Fintype K] (u v : (I → S) → I → K → ℝ)
    (x y : I → S) :
    filteredSum u v x y = ∑ i, (if x i = y i then (0 : ℝ) else 1) * ∑ k, u x i k * v y i k := by
  unfold filteredSum
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

private theorem sum_mul_sum_sum {α β : Type} {γ : α → Type} [Fintype α] [Fintype β]
    [∀ a, Fintype (γ a)] (δ : β → ℝ) (F : β → (a : α) → γ a → ℝ) :
    ∑ i, δ i * ∑ a, ∑ b, F i a b = ∑ a, ∑ b, ∑ i, δ i * F i a b := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The assembled exact dual of the parent: the preparation vectors, and for each label and each
child the label state tensored with the weighted child vectors, all at the original physical
query coordinate. Feasibility on the promise uses the exact addition of target counts on
positive inputs, the negativity of every child of a negative input, and the membership of both
inputs in every child's promise on a valid label. -/
noncomputable def assemble (T : Step r Ω ι) (rc : ι → (I → S) → ℕ)
    (Ωc : ι → (I → S) → Prop) (D : ∀ p, ∀ μ ∈ T.kids p, PromiseDual (rc μ) (Ωc μ))
    (c : ι → ℝ) (hc : ∀ p, ∀ μ ∈ T.kids p, c μ ≠ 0)
    (hpos : ∀ p x, Ω x → 0 < r x → T.σ x p ≠ 0 → (T.kids p).Nonempty →
      ∑ μ ∈ T.kids p, rc μ x = r x)
    (hneg : ∀ p x, Ω x → r x = 0 → T.σ x p ≠ 0 → ∀ μ ∈ T.kids p, rc μ x = 0)
    (hdom : ∀ p x, Ω x → T.σ x p ≠ 0 → ∀ μ ∈ T.kids p, Ωc μ x) : PromiseDual r Ω where
  dim := T.H ⊕ (Σ p : T.O, Σ μ : T.kids p, T.L p × (D p μ.1 μ.2).dim)
  vec x i z := match z with
    | Sum.inl h => T.pvec x i h
    | Sum.inr ⟨p, μ, l, d⟩ => T.σ x p l * weight r rc c x μ.1 * (D p μ.1 μ.2).vec x i d
  feasible := by
    intro x y hΩx hΩy hx hy
    have hrx : (0 : ℝ) < r x := by exact_mod_cast hx
    rw [filteredSum_eq_mul]
    simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type, mul_add,
      Finset.sum_add_distrib]
    rw [← filteredSum_eq_mul, T.prep x y hΩx hΩy hx hy, sum_mul_sum_sum]
    have key : ∀ p (μ : T.kids p), ∑ i, (if x i = y i then (0 : ℝ) else 1) *
        ∑ l, ∑ d, T.σ x p l * weight r rc c x μ.1 * (D p μ.1 μ.2).vec x i d *
          (T.σ y p l * weight r rc c y μ.1 * (D p μ.1 μ.2).vec y i d) =
        dot (T.σ x p) (T.σ y p) * (weight r rc c x μ.1 * weight r rc c y μ.1 *
          filteredSum (D p μ.1 μ.2).vec (D p μ.1 μ.2).vec x y) := by
      intro p μ
      rw [filteredSum_eq_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [dot, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun l _ => by ring
    have hp : ∀ p, ∑ μ : T.kids p, dot (T.σ x p) (T.σ y p) * (weight r rc c x μ.1 *
        weight r rc c y μ.1 * filteredSum (D p μ.1 μ.2).vec (D p μ.1 μ.2).vec x y) =
        dot (T.σ x p) (T.σ y p) := by
      intro p
      rw [← Finset.mul_sum]
      by_cases h0 : dot (T.σ x p) (T.σ y p) = 0
      · rw [h0, zero_mul]
      have hσx : T.σ x p ≠ 0 := by
        rintro h
        apply h0
        simp [dot, h]
      have hσy : T.σ y p ≠ 0 := by
        rintro h
        apply h0
        simp [dot, h]
      have hne : (T.kids p).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hk
        rcases T.term p hk x y hΩx hΩy hx hy with h | h
        exacts [hσx h, hσy h]
      have hsum := hpos p x hΩx hx hσx hne
      have hzero := hneg p y hΩy hy hσy
      have hterm : ∀ μ : T.kids p, weight r rc c x μ.1 * weight r rc c y μ.1 *
          filteredSum (D p μ.1 μ.2).vec (D p μ.1 μ.2).vec x y = (rc μ.1 x : ℝ) / r x := by
        intro μ
        have hw : weight r rc c x μ.1 * weight r rc c y μ.1 = (rc μ.1 x : ℝ) / r x := by
          simp [weight, hx, hy, hc p μ.1 μ.2]
        rw [hw]
        rcases Nat.eq_zero_or_pos (rc μ.1 x) with h | h
        · simp [h]
        · rw [(D p μ.1 μ.2).feasible x y (hdom p x hΩx hσx μ.1 μ.2) (hdom p y hΩy hσy μ.1 μ.2) h
            (hzero μ.1 μ.2), mul_one]
      rw [Finset.sum_congr rfl fun μ _ => hterm μ,
        Finset.sum_coe_sort (T.kids p) (fun μ => (rc μ x : ℝ) / r x), ← Finset.sum_div,
        ← Nat.cast_sum, hsum, div_self hrx.ne', mul_one]
    simp only [key, hp]
    ring

omit [DecidableEq I] [Fintype S] in
/-- The exact load of the assembled dual. -/
theorem assemble_load (T : Step r Ω ι) (rc : ι → (I → S) → ℕ)
    (Ωc : ι → (I → S) → Prop) (D : ∀ p, ∀ μ ∈ T.kids p, PromiseDual (rc μ) (Ωc μ))
    (c : ι → ℝ) (hc : ∀ p, ∀ μ ∈ T.kids p, c μ ≠ 0)
    (hpos : ∀ p x, Ω x → 0 < r x → T.σ x p ≠ 0 → (T.kids p).Nonempty →
      ∑ μ ∈ T.kids p, rc μ x = r x)
    (hneg : ∀ p x, Ω x → r x = 0 → T.σ x p ≠ 0 → ∀ μ ∈ T.kids p, rc μ x = 0)
    (hdom : ∀ p x, Ω x → T.σ x p ≠ 0 → ∀ μ ∈ T.kids p, Ωc μ x) (x : I → S) :
    (assemble T rc Ωc D c hc hpos hneg hdom).load x =
      T.pload x + ∑ p, dot (T.σ x p) (T.σ x p) *
        ∑ μ : T.kids p, weight r rc c x μ.1 ^ 2 * (D p μ.1 μ.2).load x := by
  rw [PromiseDual.load]
  change ∑ i, ∑ z : T.H ⊕ (Σ p : T.O, Σ μ : T.kids p, T.L p × (D p μ.1 μ.2).dim), _ = _
  simp only [assemble, Fintype.sum_sum_type, Fintype.sum_sigma,
    Fintype.sum_prod_type, Finset.sum_add_distrib, Step.pload, PromiseDual.load]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [dot, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun l _ => by ring

end MonoidProduct.Jones.CertificateAssembly
