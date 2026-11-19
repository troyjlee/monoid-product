/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Infix.QueryGram
import QuantumQueryComplexity.Oriented
import QuantumQueryComplexity.Duality.GramOn

/-!
# One Bellman step for a conjunction of child predicates

`square-root-products-and-optimization.tex`, proof of `jt:transfer`, the continuation rule
required by `ja:bellman`:

> On a true input, both children in `jt:contextual-and` are true; use both true child vectors
> multiplied by `c_j`.  On a false input, choose one false child, use its false vector multiplied
> by `c_j^{-1}`, and use zero in the other component.  The choice may depend on the input and the
> shared primary label.  Components are tagged by child and label, and tensored with the
> corresponding purified label state.

* `BoolDual f`: a finite oriented exact dual of a Boolean predicate on physical words, one vector
  family used on both sides; `BoolDual.hasDual` turns a uniform load bound into `HasDual`, and
  `BoolDual.ofHasDual` goes back.  `BoolDual.exists_gram`: the PSD factor of
  `1[f x ≠ f y]` used by the purification (`ja:purification`), with the same input loads, by
  placing the vectors in two orthogonal copies according to the value.
  `BoolDual.const` is the zero dual of a constant predicate, and `BoolDual.pullback` moves a dual
  along an injective map of physical coordinates (a window of a longer host), keeping every load.
* `AndStep f ι`: a purified preparation of `f` (query vectors `pvec`, label states `σ`, the Gram
  difference `prep`), and for each label a public flag `ok`, a finite set of children `kids` and
  their predicates `g`.  On a valid label (`σ x o ≠ 0`) the answer is the conjunction
  `ok o ∧ ∀ j ∈ kids o, g o j x` (`hand`).  A label without children, or with `ok o = false`,
  therefore determines the answer and is never shared by opposite answers.
* `AndStep.assemble`: from child duals and public nonzero scales `c`, the exact dual of `f`.  A
  true input uses every child with weight `c`; a false input uses one chosen false child
  (`AndStep.sel`) with weight `c⁻¹`.  **`AndStep.assemble_load`**: its load is the preparation
  load plus, for each label, the label weight times the weighted child loads.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.Transfer

open QuantumQueryComplexity MonoidProduct.Infix.QueryGram
open scoped BigOperators

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

/-- A finite oriented exact dual of a Boolean predicate on physical words: one vector family,
used as the first family on true inputs and as the second on false inputs. -/
structure BoolDual (f : (I → S) → Bool) where
  /-- The workspace of the vectors. -/
  dim : Type
  /-- The workspace is finite. -/
  [fintypeDim : Fintype dim]
  /-- The vector at each input and physical query coordinate. -/
  vec : (I → S) → I → dim → ℝ
  /-- Exact feasibility between every true and every false input. -/
  feasible : ∀ x y, f x = true → f y = false → filteredSum vec vec x y = 1

attribute [instance] BoolDual.fintypeDim

variable {f : (I → S) → Bool}

/-- The load of an input. -/
def BoolDual.load (D : BoolDual f) (x : I → S) : ℝ := ∑ i, ∑ d, D.vec x i d * D.vec x i d

omit [DecidableEq I] [Fintype S] in
theorem BoolDual.load_nonneg (D : BoolDual f) (x : I → S) : 0 ≤ D.load x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- **An oriented dual with loads at most `c` is a dual solution of cost `c`.** -/
theorem BoolDual.hasDual (D : BoolDual f) {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, D.load x ≤ c) :
    HasDual f c := by
  have := hasDual_of_oriented f D.vec D.vec D.feasible hc hc (fun x _ => h x) (fun x _ => h x)
  rwa [Real.sqrt_mul_self hc] at this

omit [Fintype S] in
/-- A dual solution of cost `c` gives an oriented dual with loads at most `c`. -/
theorem BoolDual.ofHasDual {c : ℝ} (h : HasDual f c) : ∃ D : BoolDual f, ∀ x, D.load x ≤ c := by
  obtain ⟨K, hK, P, hP⟩ := h
  let D : BoolDual f :=
    { dim := K
      vec := fun x => if f x = true then P.u x else P.v x
      feasible := by
        intro x y hx hy
        have := P.constraint x y
        simp only [hx, hy, Bool.true_eq_false, ↓reduceIte] at this
        unfold filteredSum
        simpa [hx, hy] using this }
  refine ⟨D, fun x => ?_⟩
  unfold BoolDual.load
  change ∑ i, ∑ d, (if f x = true then P.u x else P.v x) i d *
    (if f x = true then P.u x else P.v x) i d ≤ c
  split_ifs
  · exact hP.1 x
  · exact hP.2 x

/-- **The validity factor of an oriented dual**: a PSD factorization of `1[f x ≠ f y]` with the
input loads of the dual on both sides. -/
theorem BoolDual.exists_gram (D : BoolDual f) :
    ∃ G : Matrix (GramIdxOn (I → S) I) (GramIdxOn (I → S) I) ℝ,
      G.PosSemidef ∧ (∀ x y, gramROn id G x y = if f x = f y then 0 else 1) ∧
      (∀ b x, gramCostOn G b x = D.load x) := by
  have hsym : ∀ x y, filteredSum D.vec D.vec x y = filteredSum D.vec D.vec y x := by
    intro x y
    unfold filteredSum
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : x i = y i
    · simp [h]
    · simp only [h, ↓reduceIte, Ne.symm h]
      exact Finset.sum_congr rfl fun d _ => mul_comm _ _
  let P : DualPair (D.dim ⊕ D.dim) f :=
    { u := fun x i k => match k with
        | Sum.inl d => if f x = true then D.vec x i d else 0
        | Sum.inr d => if f x = true then 0 else D.vec x i d
      v := fun y i k => match k with
        | Sum.inl d => if f y = true then 0 else D.vec y i d
        | Sum.inr d => if f y = true then D.vec y i d else 0
      constraint := by
        intro x y
        have hfs : ∀ z w : I → S, filteredSum D.vec D.vec z w =
            ∑ i, if z i = w i then 0 else ∑ d, D.vec z i d * D.vec w i d := fun _ _ => rfl
        cases hx : f x <;> cases hy : f y <;>
          simp only [Fintype.sum_sum_type, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
            mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, ite_self]
        · rw [← hfs, hsym, D.feasible y x hy hx]
        · rw [← hfs, D.feasible x y hx hy] }
  refine ⟨gramOfDual P, gramOfDual_posSemidef P, fun x y => congrFun₂ (gramR_gramOfDual P) x y,
    fun b x => ?_⟩
  cases b with
  | false =>
    rw [show gramCostOn (gramOfDual P) false x = gramCost (gramOfDual P) false x from rfl,
      gramCost_gramOfDual_false]
    unfold BoolDual.load
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hfx : f x = true <;> simp [P, Fintype.sum_sum_type, hfx]
  | true =>
    rw [show gramCostOn (gramOfDual P) true x = gramCost (gramOfDual P) true x from rfl,
      gramCost_gramOfDual_true]
    unfold BoolDual.load
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hfx : f x = true <;> simp [P, Fintype.sum_sum_type, hfx]

/-- The zero dual of a constant predicate. -/
def BoolDual.const (hf : ∀ x y, f x = f y) : BoolDual f where
  dim := Unit
  vec _ _ _ := 0
  feasible x y hx hy := absurd (hf x y) (by rw [hx, hy]; decide)

omit [DecidableEq I] [Fintype S] in
@[simp] theorem BoolDual.const_load (hf : ∀ x y, f x = f y) (x : I → S) :
    (BoolDual.const hf).load x = 0 := by
  simp [BoolDual.load, BoolDual.const]

section Pullback

variable {J : Type} [Fintype J] [DecidableEq J] {e : J → I}

omit [Fintype I] [Fintype S] [DecidableEq S] in
/-- A sum over the coordinates hit by an injective map, at a hit coordinate. -/
private theorem sum_hit (he : Function.Injective e) (G : J → ℝ) (k : J) :
    (∑ k', if e k' = e k then G k' else 0) = G k := by
  simp only [he.eq_iff]
  exact Finset.sum_ite_eq' Finset.univ k G |>.trans (ite_eq_left (Finset.mem_univ k))

omit [Fintype S] [DecidableEq S] [DecidableEq J] in
/-- A coordinatewise quantity that vanishes off the image of an injective map sums like its
restriction. -/
private theorem sum_image (he : Function.Injective e) (G : I → ℝ)
    (hG : ∀ i, (∀ k, e k ≠ i) → G i = 0) : ∑ i, G i = ∑ k, G (e k) := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := e) fun a _ b _ h => he h]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hG i fun k hk => ?_).symm
  exact hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)

/-- The dual of a predicate of a window, on the physical coordinates of the host: the window
coordinate `k` carries the vector of `e k`, and every other coordinate the zero vector. -/
def BoolDual.pullback (he : Function.Injective e) {g : (J → S) → Bool} (D : BoolDual g) :
    BoolDual (fun x : I → S => g (x ∘ e)) where
  dim := D.dim
  vec x i d := ∑ k, if e k = i then D.vec (x ∘ e) k d else 0
  feasible x y hx hy := by
    rw [← D.feasible (x ∘ e) (y ∘ e) hx hy]
    unfold filteredSum
    rw [sum_image he]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Function.comp_apply, sum_hit he]
    · intro i hi
      have h0 : ∀ (z : I → S) d, (∑ k, if e k = i then D.vec (z ∘ e) k d else 0) = 0 :=
        fun z d => Finset.sum_eq_zero fun k _ => ite_eq_right (hi k)
      split_ifs
      · rfl
      · simp only [h0, zero_mul, Finset.sum_const_zero]

omit [Fintype S] in
/-- The pullback keeps every load. -/
@[simp] theorem BoolDual.pullback_load (he : Function.Injective e) {g : (J → S) → Bool}
    (D : BoolDual g) (x : I → S) : (D.pullback he).load x = D.load (x ∘ e) := by
  unfold BoolDual.load BoolDual.pullback
  dsimp only
  rw [sum_image he]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [sum_hit he]
  · intro i hi
    exact Finset.sum_eq_zero fun d _ => by
      rw [Finset.sum_eq_zero fun k _ => ite_eq_right (hi k), zero_mul]

end Pullback

/-- A purified preparation of `f` whose valid labels determine `f` as a conjunction of a public
flag and child predicates. -/
structure AndStep (f : (I → S) → Bool) (ι : Type) [Fintype ι] where
  /-- The preparation query workspace. -/
  H : Type
  /-- The preparation query workspace is finite. -/
  [fintypeH : Fintype H]
  /-- Oriented preparation query vectors. -/
  pvec : (I → S) → I → H → ℝ
  /-- The output labels. -/
  O : Type
  /-- There are finitely many labels. -/
  [fintypeO : Fintype O]
  /-- The workspace of each label state. -/
  W : O → Type
  /-- Each label workspace is finite. -/
  [fintypeW : ∀ o, Fintype (W o)]
  /-- The purified label states; an invalid label has the zero state. -/
  σ : (I → S) → (o : O) → W o → ℝ
  /-- The preparation Gram difference between a true and a false input. -/
  prep : ∀ x y, f x = true → f y = false →
    filteredSum pvec pvec x y = 1 - ∑ o, dot (σ x o) (σ y o)
  /-- The public flag of each label (the value of the omitted constant children). -/
  ok : O → Bool
  /-- The children named by each label. -/
  kids : O → Finset ι
  /-- The child predicates named by each label. -/
  g : O → ι → (I → S) → Bool
  /-- On a valid label the answer is the conjunction of the flag and the children. -/
  hand : ∀ o x, σ x o ≠ 0 → (f x = true ↔ (ok o = true ∧ ∀ j ∈ kids o, g o j x = true))

attribute [instance] AndStep.fintypeH AndStep.fintypeO AndStep.fintypeW

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The preparation load of an input. -/
def AndStep.pload (T : AndStep f ι) (x : I → S) : ℝ := ∑ i, ∑ h, T.pvec x i h * T.pvec x i h

open Classical in
/-- The false child chosen on a false input: some child of the label that is false there. -/
noncomputable def AndStep.sel (T : AndStep f ι) (o : T.O) (x : I → S) : Option ι :=
  if h : ∃ j ∈ T.kids o, T.g o j x = false then some h.choose else none

omit [DecidableEq I] [Fintype S] [DecidableEq ι] in
theorem AndStep.sel_spec (T : AndStep f ι) {o : T.O} {x : I → S} {j : ι}
    (h : T.sel o x = some j) : j ∈ T.kids o ∧ T.g o j x = false := by
  unfold AndStep.sel at h
  split_ifs at h with hex
  cases h
  exact hex.choose_spec

omit [DecidableEq I] [Fintype S] [DecidableEq ι] in
theorem AndStep.sel_isSome (T : AndStep f ι) {o : T.O} {x : I → S}
    (h : ∃ j ∈ T.kids o, T.g o j x = false) : ∃ j, T.sel o x = some j := by
  unfold AndStep.sel
  rw [dite_eq_left h]
  exact ⟨_, rfl⟩

/-- The weight of child `j` of label `o` in an input's own vectors: `c` on a true input; on a
false input `c⁻¹` for the chosen false child and zero for the others; zero off the children. -/
noncomputable def AndStep.weight (T : AndStep f ι) (c : T.O → ι → ℝ) (o : T.O) (j : ι)
    (x : I → S) : ℝ :=
  if j ∈ T.kids o then
    (if f x = true then c o j else if T.sel o x = some j then (c o j)⁻¹ else 0)
  else 0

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

omit [DecidableEq I] [Fintype S] in
/-- On a label shared by a true and a false input, the weighted child constraints sum to one. -/
private theorem continuation_one (T : AndStep f ι) (D : ∀ o j, BoolDual (T.g o j))
    (c : T.O → ι → ℝ) (hc : ∀ o, ∀ j ∈ T.kids o, c o j ≠ 0) (o : T.O) {x y : I → S}
    (hx : f x = true) (hy : f y = false) (hσx : T.σ x o ≠ 0) (hσy : T.σ y o ≠ 0) :
    ∑ j, T.weight c o j x * T.weight c o j y *
      filteredSum (D o j).vec (D o j).vec x y = 1 := by
  obtain ⟨hok, hall⟩ := (T.hand o x hσx).mp hx
  have hex : ∃ j ∈ T.kids o, T.g o j y = false := by
    by_contra hne
    push Not at hne
    have := (T.hand o y hσy).mpr ⟨hok, fun j hj => by simpa using hne j hj⟩
    rw [hy] at this
    exact Bool.false_ne_true this
  obtain ⟨j₀, hj₀⟩ := T.sel_isSome hex
  obtain ⟨hmem, hfalse⟩ := T.sel_spec hj₀
  rw [Finset.sum_eq_single j₀]
  · simp only [AndStep.weight, hmem, hx, hy, Bool.false_eq_true, ↓reduceIte, hj₀]
    rw [mul_inv_cancel₀ (hc o j₀ hmem), one_mul]
    exact (D o j₀).feasible x y (hall j₀ hmem) hfalse
  · intro j _ hj
    have : T.weight c o j y = 0 := by
      simp only [AndStep.weight, hy, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h1 h2
      · exact absurd (Option.some_injective _ (hj₀.symm.trans h2)) (Ne.symm hj)
      · rfl
      · rfl
    rw [this, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j₀) h

/-- **The assembled exact dual**: the preparation vectors, and for each label and child the label
state tensored with the weighted child vectors, all at the original physical query coordinate. -/
noncomputable def AndStep.assemble (T : AndStep f ι) (D : ∀ o j, BoolDual (T.g o j))
    (c : T.O → ι → ℝ) (hc : ∀ o, ∀ j ∈ T.kids o, c o j ≠ 0) : BoolDual f where
  dim := T.H ⊕ (Σ o : T.O, Σ j : ι, T.W o × (D o j).dim)
  vec x i z := match z with
    | Sum.inl h => T.pvec x i h
    | Sum.inr ⟨o, j, l, d⟩ => T.σ x o l * T.weight c o j x * (D o j).vec x i d
  feasible := by
    intro x y hx hy
    rw [filteredSum_eq_mul]
    simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type, mul_add,
      Finset.sum_add_distrib]
    rw [← filteredSum_eq_mul, T.prep x y hx hy, sum_mul_sum_sum]
    have key : ∀ o j, ∑ i, (if x i = y i then (0 : ℝ) else 1) *
        ∑ l, ∑ d, T.σ x o l * T.weight c o j x * (D o j).vec x i d *
          (T.σ y o l * T.weight c o j y * (D o j).vec y i d) =
        dot (T.σ x o) (T.σ y o) * (T.weight c o j x * T.weight c o j y *
          filteredSum (D o j).vec (D o j).vec x y) := by
      intro o j
      rw [filteredSum_eq_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [dot, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun l _ => by ring
    have hp : ∀ o, ∑ j, dot (T.σ x o) (T.σ y o) * (T.weight c o j x * T.weight c o j y *
        filteredSum (D o j).vec (D o j).vec x y) = dot (T.σ x o) (T.σ y o) := by
      intro o
      rw [← Finset.mul_sum]
      by_cases h0 : dot (T.σ x o) (T.σ y o) = 0
      · rw [h0, zero_mul]
      have hσx : T.σ x o ≠ 0 := by
        rintro h
        apply h0
        simp [dot, h]
      have hσy : T.σ y o ≠ 0 := by
        rintro h
        apply h0
        simp [dot, h]
      rw [continuation_one T D c hc o hx hy hσx hσy, mul_one]
    simp only [key, hp]
    ring

omit [DecidableEq I] [Fintype S] in
/-- **The exact load of the assembled dual.** -/
theorem AndStep.assemble_load (T : AndStep f ι) (D : ∀ o j, BoolDual (T.g o j))
    (c : T.O → ι → ℝ) (hc : ∀ o, ∀ j ∈ T.kids o, c o j ≠ 0) (x : I → S) :
    (T.assemble D c hc).load x =
      T.pload x + ∑ o, dot (T.σ x o) (T.σ x o) *
        ∑ j, T.weight c o j x ^ 2 * (D o j).load x := by
  rw [BoolDual.load]
  change ∑ i, ∑ z : T.H ⊕ (Σ o : T.O, Σ j : ι, T.W o × (D o j).dim), _ = _
  simp only [AndStep.assemble, Fintype.sum_sum_type, Fintype.sum_sigma,
    Fintype.sum_prod_type, Finset.sum_add_distrib, AndStep.pload, BoolDual.load]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [dot, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq I] [Fintype S] in
/-- **The scales of the continuation**: with `c_j² = √(N_j/N)` for nonempty children, child loads
at most `√N_j K` (zero for an empty child) and child lengths summing to at most `N`, the weighted
child loads of a label are at most `√N K`.  On a true input every child has weight `c_j` and
contributes `(N_j/√N) K`; on a false input only the chosen false child has a weight, `c_j⁻¹`, and
contributes `√N K`. -/
theorem AndStep.cont_le (T : AndStep f ι) (D : ∀ o j, BoolDual (T.g o j)) (c : T.O → ι → ℝ)
    (o : T.O) (x : I → S) {len : ι → ℝ} {N K : ℝ} (hN : 0 < N) (hK : 0 ≤ K)
    (hlen : ∀ j ∈ T.kids o, 0 ≤ len j) (hsum : ∑ j ∈ T.kids o, len j ≤ N)
    (hc : ∀ j ∈ T.kids o, 0 < len j → c o j ^ 2 = Real.sqrt (len j / N))
    (hD : ∀ j ∈ T.kids o, (D o j).load x ≤ Real.sqrt (len j) * K) :
    ∑ j, T.weight c o j x ^ 2 * (D o j).load x ≤ Real.sqrt N * K := by
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hempty : ∀ j ∈ T.kids o, len j = 0 → (D o j).load x ≤ 0 := fun j hj h0 => by
    simpa [h0] using hD j hj
  by_cases hfx : f x = true
  · have hw : ∀ j, T.weight c o j x ^ 2 * (D o j).load x =
        if j ∈ T.kids o then c o j ^ 2 * (D o j).load x else 0 := by
      intro j
      unfold AndStep.weight
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun j _ => hw j, Finset.sum_ite_mem, Finset.univ_inter]
    calc ∑ j ∈ T.kids o, c o j ^ 2 * (D o j).load x
        ≤ ∑ j ∈ T.kids o, len j / Real.sqrt N * K := by
          refine Finset.sum_le_sum fun j hj => ?_
          rcases (hlen j hj).lt_or_eq with hpos | hzero
          · rw [hc j hj hpos]
            calc _ ≤ Real.sqrt (len j / N) * (Real.sqrt (len j) * K) :=
                  mul_le_mul_of_nonneg_left (hD j hj) (Real.sqrt_nonneg _)
              _ = len j / Real.sqrt N * K := by
                  rw [Real.sqrt_div' _ hN.le, div_mul_eq_mul_div, ← mul_assoc,
                    Real.mul_self_sqrt hpos.le]
                  ring
          · rw [← hzero, zero_div, zero_mul]
            exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hempty j hj hzero.symm)
      _ = (∑ j ∈ T.kids o, len j) / Real.sqrt N * K := by rw [Finset.sum_div, Finset.sum_mul]
      _ ≤ N / Real.sqrt N * K := by gcongr
      _ = Real.sqrt N * K := by rw [Real.div_sqrt]
  · have hw0 : ∀ j, T.sel o x ≠ some j → T.weight c o j x = 0 := by
      intro j hj
      unfold AndStep.weight
      simp only [hfx, Bool.false_eq_true, ↓reduceIte, hj, ite_self]
    cases hs : T.sel o x with
    | none =>
      rw [Finset.sum_eq_zero fun j _ => by
        rw [hw0 j (by rw [hs]; exact (Option.some_ne_none j).symm), zero_pow two_ne_zero,
          zero_mul]]
      exact mul_nonneg hsN.le hK
    | some j₀ =>
      obtain ⟨hmem, -⟩ := T.sel_spec hs
      rw [Finset.sum_eq_single j₀ (fun j _ hj => by
          rw [hw0 j (by rw [hs]; exact fun h => hj (Option.some_injective _ h).symm),
            zero_pow two_ne_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ j₀) h)]
      have hwj : T.weight c o j₀ x = (c o j₀)⁻¹ := by
        unfold AndStep.weight
        simp only [hmem, hfx, Bool.false_eq_true, hs, ↓reduceIte]
      rw [hwj]
      rcases (hlen j₀ hmem).lt_or_eq with hl | hzero
      · have hq : 0 < Real.sqrt (len j₀ / N) := Real.sqrt_pos.mpr (div_pos hl hN)
        rw [inv_pow, hc j₀ hmem hl]
        calc (Real.sqrt (len j₀ / N))⁻¹ * (D o j₀).load x
            ≤ (Real.sqrt (len j₀ / N))⁻¹ * (Real.sqrt (len j₀) * K) :=
              mul_le_mul_of_nonneg_left (hD j₀ hmem) (inv_nonneg.mpr hq.le)
          _ = Real.sqrt N * K := by
              rw [Real.sqrt_div' _ hN.le]
              have hsl : 0 < Real.sqrt (len j₀) := Real.sqrt_pos.mpr hl
              field_simp
      · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
          (hempty j₀ hmem hzero.symm)).trans (mul_nonneg hsN.le hK)

end MonoidProduct.Jones.Transfer
