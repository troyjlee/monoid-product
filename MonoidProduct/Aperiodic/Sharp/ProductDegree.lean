import MonoidProduct.Aperiodic.Sharp.DegreeBase
import MonoidProduct.Aperiodic.Sharp.SeparateDefs
import MonoidProduct.Aperiodic.Sharp.AlgebraBase
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Low degree of a word on a product of fibres

Expand each letter as a fixed value plus a difference in an ideal.
If an additive observable kills the d-th power then only terms with
at most d active coordinates are needed. The full product uses one
coefficient of the monoid algebra for each output indicator. In a
quotient, interpolate indicators by separating each pair of outputs.
-/

namespace MonoidProduct.Sharp

open QuantumQueryComplexity Tropical.ExactHistory

section Expansion

variable {ι V R : Type} [Fintype V] [Nonempty V] [Ring R]

private theorem expansion (J : Ideal R) [J.IsTwoSided]
    (w : ι → V → R) (hw : ∀ i x y, w i x - w i y ∈ J)
    (l : List ι) (d : ℕ) (f : R → ℚ) (hf : ∀ x y, f (x + y) = f x + f y)
    (hz : ∀ z ∈ J ^ d, f z = 0) :
    Degree d (fun x : ι → V => f ((l.map (fun i => w i (x i))).prod)) := by
  classical
  induction l generalizing d f with
  | nil => simp only [List.map_nil, List.prod_nil]; exact Degree.const (f 1)
  | cons a l ih =>
    cases d with
    | zero =>
      have he (z : R) : f z = 0 :=
        hz z (by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
      simp only [he]
      exact Degree.const _
    | succ d =>
      let v := Classical.arbitrary V
      let c := w a v
      let p (x : ι → V) := (l.map (fun i => w i (x i))).prod
      have h0 : Degree (d+1) (fun x => f (c * p x)) :=
        ih _ (fun z => f (c * z)) (by simp [mul_add, hf])
          (fun z h => hz _ (Ideal.mul_mem_left _ _ h))
      have h1 (b : V) :
          Degree d (fun x => f ((w a b - c) * p x)) := by
        apply ih d (fun z => f ((w a b - c) * z)) (by simp [mul_add, hf])
        intro z h
        apply hz
        rw [Ideal.IsTwoSided.pow_succ]
        exact Ideal.mul_mem_mul (hw a b v) h
      let term (b : V) (x : ι → V) :=
        f ((w a b - c) * p x) * (if x a = b then (1:ℚ) else 0)
      have ht : Degree (d+1) (fun x => ∑ b, term b x) := by
        refine Degree.sum _ term fun b _ => (h1 b).mul ?_
        exact .localize _ {a} (by simp) fun x y h => by rw [h a (by simp)]
      have eq : (fun x : ι → V => f (((a::l).map (fun i => w i (x i))).prod)) =
          (fun x => f (c * p x) + ∑ b, term b x) := by
        funext x
        change f (w a (x a) * p x) = _
        simp only [term, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true, ← hf, ← add_mul, add_sub_cancel]
      rw [eq]
      exact h0.add ht

/-- Degree of a linear readout of a product on fixed fibres of an algebra map. -/
theorem product_degree {m d : ℕ} (J : Ideal R) [J.IsTwoSided]
    (w : Fin m → V → R) (hw : ∀ i x y, w i x - w i y ∈ J)
    (f : R → ℚ) (hf : ∀ x y, f (x + y) = f x + f y)
    (hz : ∀ z ∈ J ^ d, f z = 0) :
    Degree d (fun x : Fin m → V => f (orderedProd (fun i => w i (x i)))) := by
  have h := expansion J w hw (List.ofFn id) d f hf hz
  simpa only [orderedProd_eq_prod_ofFn, List.map_ofFn, Function.comp_id] using h

end Expansion

section Interpolation

variable {ι V Y D : Type} [Fintype Y] [DecidableEq Y] [AddCommGroup D] [Module ℚ D]

private theorem prod_degree {d : ℕ} (s : Finset Y) (f : Y → (ι → V) → ℚ)
    (hf : ∀ y ∈ s, Degree d (f y)) :
    Degree (s.card * d) (fun x => ∏ y ∈ s, f y x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Degree.const 1
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul]
    rw [Nat.add_comm]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih (fun y hy => hf y (Finset.mem_insert_of_mem hy)))

/-- Pairwise linear separation turns a vector readout on a finite set
into all output indicators with at most a factor of the image size. -/
theorem indicator_degree {d : ℕ} (g : (ι → V) → Y)
    (e : Y → D) (he : Function.Injective e)
    (h : ∀ f : D →ₗ[ℚ] ℚ, Degree d (fun x => f (e (g x)))) (y : Y) :
    Degree (Fintype.card Y * d) (fun x => if g x = y then 1 else 0) := by
  classical
  have ex (z : Y) : ∃ f : D →ₗ[ℚ] ℚ, z ≠ y → f (e y - e z) = 1 := by
    by_cases hz : z = y
    · exact ⟨0, fun h' => (h' hz).elim⟩
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ
      (sub_ne_zero.mpr (he.ne (Ne.symm hz)))
    exact ⟨f, fun _ => hf⟩
  choose f hf using ex
  let g' (z : Y) (x : ι → V) := f z (e (g x) - e z)
  have hg' (z : Y) : Degree d (g' z) := by
    simp only [g', map_sub]
    simp only [sub_eq_add_neg]
    exact (h (f z)).add (Degree.const _)
  let s := Finset.univ.erase y
  have eq : (fun x => if g x = y then (1:ℚ) else 0) =
      (fun x => ∏ z ∈ s, g' z x) := by
    funext x
    by_cases hx : g x = y
    · rw [ite_eq_left hx]
      exact (Finset.prod_eq_one (fun z hz => by
        simp only [g', hx, hf z (Finset.mem_erase.mp hz).1])).symm
    · rw [ite_eq_right hx]
      exact (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩)
        (by simp [g'] : g' (g x) x = 0)).symm
  rw [eq]
  exact (prod_degree s g' (fun z _ => hg' z)).mono
    (Nat.mul_le_mul_right _ (Finset.card_le_univ _))

end Interpolation

end MonoidProduct.Sharp
