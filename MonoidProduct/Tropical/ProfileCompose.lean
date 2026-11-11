import MonoidProduct.Tropical.ExactHistory

set_option linter.style.header false

/-!
# Joint outputs and shared-query substitution with inputwise profiles

The two consequences of `adv:history` stated after its proof in
`square-root-products-and-optimization.tex`, in the pointwise-profile form of
`HasProfile`.  Both keep the original physical query positions: every inner
function reads the same `read : X → I → S`, and supports may overlap.

* `HasProfile.seq`: one exact-history step, a second call chosen on each fiber
  of the first answer; the loads add at every input.
* `HasProfile.pair`: joint outputs.  The loads of the two calls add, at every
  input.  It is one exact-history step with a constant second call.
* `substDual`, `HasProfile.substitute_weighted`, `HasProfile.substitute`:
  shared-query substitution.  An outer clean factorization reads derived
  records `h_p(x)`, through a promise `readY : Y → P → V` of derived words, and
  every derived record has its own clean factorization on the original
  positions.  Tensoring the outer factor at coordinate `p` with the inner
  factors of `h_p` and taking the direct sum over `p` gives a clean
  factorization of the composite.  Its load at `x` is
  `∑_p ‖U_{w(x),p}‖² · c_p(x)`, where `w(x)` is the derived word; with an outer
  profile `T` and a common inner profile `c` this is at most `T(w(x)) · c(x)`.

`HasProfile.nonneg`: a profile is nonnegative wherever it is attained.
-/

namespace MonoidProduct.Tropical.ExactHistory

open QuantumQueryComplexity

variable {I S X A B O : Type} [Fintype I] [DecidableEq S] [Fintype X]
  [DecidableEq A] [DecidableEq B] [DecidableEq O]

namespace HasProfile

variable {read : X → I → S}

/-- A load profile is nonnegative: it bounds a sum of squares. -/
theorem nonneg {f : X → A} {c : X → ℝ} (h : HasProfile read f c) (x : X) : 0 ≤ c x := by
  obtain ⟨K, hK, Q, hQ⟩ := h
  exact (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_self_nonneg _).trans
    (hQ.1 x)

/-- **Joint outputs**: computing `f` and `g` together costs the sum of their
profiles, at every input.  No finiteness of the output types is needed. -/
theorem pair {f : X → A} {g : X → B} {c d : X → ℝ}
    (hf : HasProfile read f c) (hg : HasProfile read g d) :
    HasProfile read (fun x => (f x, g x)) (fun x => c x + d x) := by
  classical
  let : Fintype (Set.range f) := Fintype.ofFinite _
  let f₀ : X → Set.range f := fun x => ⟨f x, x, rfl⟩
  have hf₀ : HasProfile read f₀ c := hf.ofKer fun x y => by simp [f₀, Subtype.ext_iff]
  have h := hf₀.descriptorCompose (g := g) (d := d) fun a => hg.comap fun z : Fiber f₀ a => z.val
  exact h.ofKer fun x y => by simp [f₀, Subtype.ext_iff]

/-- **One exact-history step**: a call `g` that has the profile `d` on every fiber of
an earlier output `f` can be appended to `f`, and the profiles add at every input.
No finiteness of the output type of `f` is needed. -/
theorem seq {f : X → A} {g : X → O} {c d : X → ℝ}
    (hf : HasProfile read f c)
    (hg : ∀ a, HasProfile (fun z : {x // f x = a} => read z.1) (fun z => g z.1)
      (fun z => d z.1)) :
    HasProfile read (fun x => (f x, g x)) (fun x => c x + d x) := by
  classical
  let : Fintype (Set.range f) := Fintype.ofFinite _
  let f₀ : X → Set.range f := fun x => ⟨f x, x, rfl⟩
  have hf₀ : HasProfile read f₀ c := hf.ofKer fun x y => by simp [f₀, Subtype.ext_iff]
  have h := hf₀.descriptorCompose (g := g) (d := d) fun a =>
    (hg a.1).comap fun z : Fiber f₀ a => (⟨z.1, congrArg Subtype.val z.2⟩ : {x // f x = a.1})
  exact h.ofKer fun x y => by simp [f₀, Subtype.ext_iff]

end HasProfile

/-! ## Shared-query substitution -/

section Substitution

variable {P V Y K : Type} [Fintype P] [DecidableEq V] [Fintype Y] [Fintype K]
  {K' : P → Type} [∀ p, Fintype (K' p)]

/-- **Shared-query substitution, the vectors.**  The outer factor `Q` reads
derived words through `readY`; `e x` is the derived word of `x`, whose `p`-th
record is `g p x`.  The inner factors `R p` compute `g p` on the original
positions.  The composite vectors at `(x, i)` are
`⊕_p U_{e x, p} ⊗ u^{(p)}_{x, i}`. -/
noncomputable def substDual {read : X → I → S} {readY : Y → P → V} {F : Y → O}
    (Q : DualPairOn readY K F) (e : X → Y) {g : P → X → V}
    (he : ∀ x p, readY (e x) p = g p x) (R : ∀ p, DualPairOn read (K' p) (g p)) :
    DualPairOn read (Σ p, K × K' p) (fun x => F (e x)) where
  u x i c := Q.u (e x) c.1 c.2.1 * (R c.1).u x i c.2.2
  v y i c := Q.v (e y) c.1 c.2.1 * (R c.1).v y i c.2.2
  constraint x y := by
    classical
    set W : P → ℝ := fun p => ∑ k, Q.u (e x) p k * Q.v (e y) p k with hW
    have hstep (i : I) :
        (if read x i = read y i then (0 : ℝ) else
          ∑ c : Σ p, K × K' p, (Q.u (e x) c.1 c.2.1 * (R c.1).u x i c.2.2) *
            (Q.v (e y) c.1 c.2.1 * (R c.1).v y i c.2.2)) =
        ∑ p, W p * (if read x i = read y i then (0 : ℝ) else
          ∑ k', (R p).u x i k' * (R p).v y i k') := by
      by_cases hi : read x i = read y i
      · simp [hi]
      · rw [ite_eq_right hi, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [ite_eq_right hi, hW, Finset.sum_mul, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k' _ => by ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (R _).constraint x y, ← he x, ← he y]
    rw [← Q.constraint (e x) (e y)]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : readY (e x) p = readY (e y) p <;> simp [hp, hW]

/-- The first load of the substituted factorization, exactly. -/
theorem substDual_sum_u_sq {read : X → I → S} {readY : Y → P → V} {F : Y → O}
    (Q : DualPairOn readY K F) (e : X → Y) {g : P → X → V}
    (he : ∀ x p, readY (e x) p = g p x) (R : ∀ p, DualPairOn read (K' p) (g p)) (x : X) :
    (∑ i, ∑ c, (substDual Q e he R).u x i c * (substDual Q e he R).u x i c) =
      ∑ p, (∑ k, Q.u (e x) p k * Q.u (e x) p k) *
        ∑ i, ∑ k', (R p).u x i k' * (R p).u x i k' := by
  change (∑ i, ∑ c : Σ p, K × K' p, (Q.u (e x) c.1 c.2.1 * (R c.1).u x i c.2.2) *
    (Q.u (e x) c.1 c.2.1 * (R c.1).u x i c.2.2)) = _
  simp_rw [Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k' _ => by ring

/-- The second load of the substituted factorization, exactly. -/
theorem substDual_sum_v_sq {read : X → I → S} {readY : Y → P → V} {F : Y → O}
    (Q : DualPairOn readY K F) (e : X → Y) {g : P → X → V}
    (he : ∀ x p, readY (e x) p = g p x) (R : ∀ p, DualPairOn read (K' p) (g p)) (x : X) :
    (∑ i, ∑ c, (substDual Q e he R).v x i c * (substDual Q e he R).v x i c) =
      ∑ p, (∑ k, Q.v (e x) p k * Q.v (e x) p k) *
        ∑ i, ∑ k', (R p).v x i k' * (R p).v x i k' := by
  change (∑ i, ∑ c : Σ p, K × K' p, (Q.v (e x) c.1 c.2.1 * (R c.1).v x i c.2.2) *
    (Q.v (e x) c.1 c.2.1 * (R c.1).v x i c.2.2)) = _
  simp_rw [Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k' _ => by ring

end Substitution

namespace HasProfile

variable {P V Y K : Type} [Fintype P] [DecidableEq V] [Fintype Y] [Fintype K]
  {read : X → I → S}

/-- **Shared-query substitution with per-record profiles.**  The load at `x`
is the outer squared norm at coordinate `p`, weighted by the inner profile of
the `p`-th derived record at `x`, summed over `p` (for each of the two
families). -/
theorem substitute_weighted {readY : Y → P → V} {F : Y → O}
    (Q : DualPairOn readY K F) (e : X → Y) {g : P → X → V}
    (he : ∀ x p, readY (e x) p = g p x) {c : P → X → ℝ}
    (hR : ∀ p, HasProfile read (g p) (c p)) :
    HasProfile read (fun x => F (e x)) (fun x =>
      max (∑ p, (∑ k, Q.u (e x) p k * Q.u (e x) p k) * c p x)
        (∑ p, (∑ k, Q.v (e x) p k * Q.v (e x) p k) * c p x)) := by
  choose K' hK' R hRc using hR
  refine ⟨Σ p, K × K' p, inferInstance, substDual Q e he R, fun x => ?_, fun x => ?_⟩
  · rw [substDual_sum_u_sq]
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left ((hRc p).1 x)
      (Finset.sum_nonneg fun k _ => mul_self_nonneg _)
  · rw [substDual_sum_v_sq]
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (le_max_right _ _)
    exact mul_le_mul_of_nonneg_left ((hRc p).2 x)
      (Finset.sum_nonneg fun k _ => mul_self_nonneg _)

/-- **Shared-query substitution** (`A · B`): an outer function of the derived
records with profile `T` on the derived words, and derived records each with
profile at most `c` on the original positions, give the composite profile
`T(w(x)) · c(x)`.  All inner functions may use the same physical positions. -/
theorem substitute {readY : Y → P → V} {F : Y → O} {T : Y → ℝ}
    (hF : HasProfile readY F T) (e : X → Y) {g : P → X → V}
    (he : ∀ x p, readY (e x) p = g p x) {c : X → ℝ}
    (hR : ∀ p, HasProfile read (g p) (fun x => c x)) (hc : ∀ x, 0 ≤ c x) :
    HasProfile read (fun x => F (e x)) (fun x => T (e x) * c x) := by
  classical
  obtain ⟨K, hK, Q, hQ⟩ := hF
  refine (substitute_weighted Q e he (c := fun _ x => c x) hR).mono fun x => max_le ?_ ?_
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hQ.1 (e x)) (hc x)
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hQ.2 (e x)) (hc x)

end HasProfile

end MonoidProduct.Tropical.ExactHistory
