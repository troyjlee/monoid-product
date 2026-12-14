import MonoidProduct.Aperiodic.Sharp.Projection
import MonoidProduct.Aperiodic.Sharp.Degree

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Degrees and query profiles on separated pieces

The alphabet of the i-th piece is its set of values on a fixed transcript.
Extend each alphabet independently to a copy of the entire monoid by a
retraction. This lets us apply the degree argument to a Cartesian product
even when only some joint records are possible on the transcript.
-/

namespace MonoidProduct.Sharp
open QuantumQueryComplexity Tropical.ExactHistory

variable {M T : Type} [Monoid M] [Monoid T] [DecidableEq M] [Fintype M]
variable {I : Finset M} {φ : M →* T} {d : ℕ}

/-- Uniform indicator degree on products of compatible alphabets. -/
def FibreDegree (I : Finset M) (φ : M →* T) (d : ℕ) : Prop :=
  ∀ (m : ℕ) (w : Fin m → M → M),
    (∀ i x y, Compatible I φ (w i x) (w i y)) →
    ∀ y : M, Degree d (fun x : Fin m → M =>
      if orderedProd (fun i => w i (x i)) = y then 1 else 0)

/-- The decision tree for the full Cartesian product also works on the actual records. -/
theorem FibreDegree.cost (h : FibreDegree I φ d) :
    SeparatedCost I φ (4 * (d : ℝ) ^ 3) := by
  classical
  intro m X ι S _ _ _ _ read v C hC hv hp
  by_cases hx : Nonempty X
  case neg =>
    exact (HasProfile.const read (fun x => orderedProd (v x))
      (fun x => (hx ⟨x⟩).elim)).mono (fun x => (hx ⟨x⟩).elim)
  let x₀ := hx.some
  let w (i : Fin m) (z : M) := if ∃ x, v x i = z then z else v x₀ i
  have hw (i : Fin m) (z : M) : ∃ x, v x i = w i z := by
    unfold w
    split
    · assumption
    · exact ⟨x₀, rfl⟩
  have hf := h m w fun i z z' => by
    obtain ⟨x, hx⟩ := hw i z
    obtain ⟨y, hy⟩ := hw i z'
    rw [← hx, ← hy]
    exact hp i x y
  have he (x : X) (i : Fin m) : w i (v x i) = v x i := ite_eq_left ⟨x, rfl⟩
  simpa only [he] using degree_profile_strong
    (f := fun z : Fin m → M => orderedProd fun i => w i (z i)) (h := v) hf hC hv

variable [IsAperiodicMonoid M] {t : ℕ}

/-- On a fixed projection transcript the difference of two piece products
lies in the tail ideal. The basis coefficient recovers each indicator directly. -/
theorem tail_degree (hz : (tailIdeal t M) ^ d = ⊥) :
    FibreDegree (freeIdeal t M) (onto (stableKer t M)) d := by
  intro m w hw y
  let e := MonoidAlgebra.of ℚ M
  have hd (i : Fin m) (x z : M) : e (w i x) - e (w i z) ∈ tailIdeal t M := by
    rcases hw i x z with h | ⟨a, ha, u, v, he, hu, hv⟩
    · rw [h, sub_self]
      exact zero_mem _
    rw [hu, hv, map_mul, map_mul, ← mul_sub]
    exact tail_mem ha ((onto_eq _).mp he)
  have hf := product_degree (d := d) (tailIdeal t M) (fun i z => e (w i z)) hd
    (fun r => r.coeff y) (by simp [MonoidAlgebra.coeff_add]) (by
      intro z h
      rw [hz, Submodule.mem_bot] at h
      subst z
      rfl)
  simp only [← map_orderedProd e] at hf
  simpa only [e, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply] using hf

/-- In the quotient by the stable power of the small-coordinate kernel, all
linear readouts have degree at most the monoid order. Interpolation costs
at most one more factor of the order. -/
theorem stable_degree (t : ℕ) (M : Type) [Monoid M] [Fintype M] [DecidableEq M]
    [IsAperiodicMonoid M] :
    FibreDegree Finset.univ (forget t M) (Fintype.card M ^ 2) := by
  intro m w hw y
  let K := stableKer t M
  let e := MonoidAlgebra.of ℚ M
  let r := reprOf K
  let g (x : Fin m → Image K) := orderedProd (fun i => w i (x i))
  have hd (i : Fin m) (x z : Image K) :
      e (r (w i x)) - e (r (w i z)) ∈ smallKer t M := by
    apply (onto_eq _).mp
    rw [← forget_onto, ← forget_onto]
    simp only [r, K, onto_reprOf]
    rcases hw i x z with h | ⟨a, _, u, v, he, hu, hv⟩
    · rw [h]
    rw [hu, hv, map_mul, map_mul, he]
  have hsize : Fintype.card (Image K) * Fintype.card M ≤ Fintype.card M ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (card_image K)
  refine Degree.mono (indicator_degree g (fun z => z.val) Subtype.val_injective ?_ y) hsize
  intro f
  have hf := product_degree (d := Fintype.card M) (smallKer t M)
    (fun i z => e (r (w i z))) hd (fun z => f (Ideal.Quotient.mk K z))
    (by simp [map_add]) (by
      intro z h
      rw [(Ideal.Quotient.eq_zero_iff_mem (I := K)).mpr h, map_zero])
  have he (x : Fin m → Image K) :
      Ideal.Quotient.mk K (orderedProd (fun i => e (r (w i (x i))))) = (g x).val := by
    rw [← map_orderedProd e]
    change (onto K (orderedProd (fun i => r (w i (x i))))).val = _
    rw [map_orderedProd]
    simp only [r, onto_reprOf, g]
  simpa only [he] using hf

end MonoidProduct.Sharp
