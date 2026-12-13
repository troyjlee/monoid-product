import QuantumQueryComplexity.Adaptive
import QuantumQueryComplexity.Promise.PredictionTreeCompose
import Mathlib.Tactic
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Exact-cost rules for Boolean tests on a common oracle

A Boolean postprocessing can be implemented at unit factor by tensoring
with two indicator vectors. A weighted OR selects one true coordinate on
each positive input, leaving all coordinates active on negative inputs.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real

variable {I X σ O : Type} [Fintype I] [DecidableEq I] [DecidableEq σ]
  [Fintype X] [DecidableEq X] [DecidableEq O] {read : X → I → σ} {c : ℝ}

/-- Any Boolean function determined by the answer has no greater
distinction cost, even when the answer has infinitely many possible values. -/
theorem bool_of_determined {g : X → O} {f : X → Bool}
    (h : HasDualOn read g c) (hd : ∀ x y, g x = g y → f x = f y) :
    HasDualOn read f c := by
  obtain ⟨K, inst, P, hP⟩ := h
  let u (x : X) (i : I) (k : Bool × K) := if k.1 = f x then P.u x i k.2 else 0
  let v (x : X) (i : I) (k : Bool × K) := if k.1 = !(f x) then P.v x i k.2 else 0
  refine ⟨Bool × K, inferInstance, ⟨u, v, ?_⟩, ?_, ?_⟩
  · intro x y
    by_cases he : f x = f y
    · cases hx : f x <;> have hy := he.symm.trans hx <;>
        simp [u, v, Fintype.sum_prod_type, hx, hy]
    · have hg : g x ≠ g y := fun h => he (hd x y h)
      have hp := P.constraint x y
      rw [ite_eq_right hg] at hp
      rw [ite_eq_right he, ← hp]
      apply sum_congr rfl
      intro i _
      cases hx : f x <;> cases hy : f y <;>
        simp [hx, hy, u, v, Fintype.sum_prod_type] at he ⊢
  · intro x
    change ∑ i, ∑ k, u x i k * u x i k ≤ c
    cases hx : f x <;> simpa [u, hx, Fintype.sum_prod_type] using hP.1 x
  · intro x
    change ∑ i, ∑ k, v x i k * v x i k ≤ c
    cases hx : f x <;> simpa [v, hx, Fintype.sum_prod_type] using hP.2 x

/-- Learn a descriptor, then decide the Boolean target separately on
each fibre. The recursive cost has coefficient exactly one. -/
theorem bool_after_record [Fintype O] {g : X → O} {f : X → Bool} {b : ℝ}
    (h : HasDualOn read g c)
    (h' : ∀ d, HasDualOn (fiberRead read g d) (fun z => f z.val) b) :
    HasDualOn read f (c + b) :=
  bool_of_determined (h.descriptorCompose (T := f) h') fun _ _ he => congrArg Prod.snd he

variable {J : Type} [Fintype J] [DecidableEq J]

/-- OR of all coordinates in a finite family. -/
def anyBit (p : J → Bool) := decide (∃ i, p i = true)

private def selected (p : J → Bool) (i : J) : Prop :=
  ∃ h : ∃ j, p j = true, h.choose = i

private lemma selected_true {p : J → Bool} {i : J} (hs : selected p i) : p i = true := by
  obtain ⟨h, rfl⟩ := hs
  exact h.choose_spec

private lemma selected_iff {p : J → Bool} (h : ∃ j, p j = true) (i : J) :
    selected p i ↔ h.choose = i :=
  ⟨fun ⟨_, hi⟩ => hi, fun hi => ⟨h, hi⟩⟩

open scoped Classical in
private def scale (z : J → ℝ) (Z : ℝ) (p : J → Bool) (i : J) : ℝ :=
  if anyBit p then (if selected p i then (√(z i / Z))⁻¹ else 0) else √(z i / Z)

private lemma opposite {z : J → ℝ} {Z : ℝ} (hz : ∀ i, 0 < z i) (hZ : 0 < Z)
    {p q : J → Bool} (hp : anyBit p = true) (hq : anyBit q = false) :
    (∑ i, if p i = q i then 0 else scale z Z p i * scale z Z q i) = 1 := by
  have h : ∃ i, p i = true := of_decide_eq_true hp
  have hq' (i : J) : q i = false :=
    Bool.eq_false_iff.mpr fun he => (of_decide_eq_false hq) ⟨i, he⟩
  rw [sum_eq_single h.choose]
  · have hn := (sqrt_pos.mpr (div_pos (hz h.choose) hZ)).ne'
    simp [scale, hp, hq, h.choose_spec, hq', selected_iff h, hn]
  · intro i _ hi
    simp [scale, hp, selected_iff h, Ne.symm hi]
  · simp

private lemma scale_constraint {z : J → ℝ} {Z : ℝ} (hz : ∀ i, 0 < z i) (hZ : 0 < Z)
    (p q : J → Bool) :
    (∑ i, if p i = q i then 0 else scale z Z p i * scale z Z q i) =
      if anyBit p = anyBit q then 0 else 1 := by
  cases hp : anyBit p <;> cases hq : anyBit q
  · have no (p : J → Bool) (hp : anyBit p = false) (i : J) : p i = false :=
      Bool.eq_false_iff.mpr fun he => (of_decide_eq_false hp) ⟨i, he⟩
    simp [no p hp, no q hq]
  · simpa only [eq_comm, mul_comm, Bool.true_eq_false, Bool.false_eq_true,
      ↓reduceIte] using opposite hz hZ hq hp
  · exact opposite hz hZ hp hq
  · apply sum_eq_zero
    intro i _
    by_cases h : p i = q i
    · simp [h]
    by_cases hi : selected p i
    · have hi' : ¬ selected q i := fun hq' =>
        h ((selected_true hi).trans (selected_true hq').symm)
      simp [scale, hq, hi']
    · simp [scale, hp, hi]

private lemma scale_cost {z : J → ℝ} {Z : ℝ} (hz : ∀ i, 0 < z i) (hZ : 0 < Z)
    (hbudget : ∑ i, z i ^ 2 ≤ Z ^ 2) (p : J → Bool) :
    (∑ i, z i * (scale z Z p i * scale z Z p i)) ≤ Z := by
  cases hp : anyBit p
  · simp only [scale, hp, Bool.false_eq_true, ↓reduceIte]
    calc
      _ = ∑ i, z i ^ 2 / Z := by
        apply sum_congr rfl
        intro i _
        rw [mul_self_sqrt (div_pos (hz i) hZ).le]
        ring
      _ ≤ Z := by rw [← sum_div, div_le_iff₀ hZ, ← sq]; exact hbudget
  · have h : ∃ i, p i = true := of_decide_eq_true hp
    rw [sum_eq_single h.choose]
    · simp only [scale, hp, selected_iff h, ↓reduceIte, ← mul_inv,
        mul_self_sqrt (div_pos (hz h.choose) hZ).le]
      have := hz h.choose
      field_simp
      exact le_rfl
    · intro i _ hi
      simp [scale, hp, selected_iff h, Ne.symm hi]
    · simp

/-- Weighted OR, including overlapping inner queries. One may choose
any positive upper costs and any positive Euclidean budget. -/
theorem weighted_or (p : X → J → Bool) {z : J → ℝ} {Z : ℝ}
    (hz : ∀ i, 0 < z i) (hZ : 0 < Z) (hbudget : ∑ i, z i ^ 2 ≤ Z ^ 2)
    (h : ∀ i, HasDualOn read (fun x => p x i) (z i)) :
    HasDualOn read (fun x => anyBit (p x)) Z := by
  let u (x : X) (i : J) (_ : Unit) := scale z Z (p x) i
  let Q : DualPairOn p Unit (fun x => anyBit (p x)) :=
    ⟨u, u, fun x y => by simpa [u] using scale_constraint hz hZ (p x) (p y)⟩
  have hb (x : X) : (∑ i, z i * ∑ k, u x i k * u x i k) ≤ Z := by
    simpa [u] using scale_cost hz hZ hbudget (p x)
  exact Q.hasDualOn_composeShared (c := z) ⟨hb, hb⟩ h

end MonoidProduct.Tropical.LongProduct
