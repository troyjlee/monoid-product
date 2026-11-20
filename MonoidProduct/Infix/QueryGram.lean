import QuantumQueryComplexity.Oriented

set_option linter.style.header false

/-!
# Finite active-query Gram telescoping

The algebraic part of the purification lemma in Section 3.5. Pre-query active
amplitudes and oracle-updated amplitudes are explicit finite real vectors.
The hypotheses state precisely the Gram evolution and oracle preservation
required of them. No compilation of a measured quantum procedure is asserted.
-/

namespace MonoidProduct.Infix.QueryGram

open scoped BigOperators

/-- Finite real inner product, in the coordinates used by the adversary library. -/
def dot {K : Type*} [Fintype K] (a b : K → ℝ) : ℝ := ∑ k, a k * b k

/-- A finite coordinate-permutation oracle preserves real inner products.
This gives an actual preservation proof for reversible basis permutations,
rather than assuming preservation for those oracle actions. -/
theorem dot_precomp_equiv {K : Type*} [Fintype K] (e : K ≃ K) (a b : K → ℝ) :
    dot (fun k => a (e k)) (fun k => b (e k)) = dot a b := by
  exact Equiv.sum_comp e (fun k => a k * b k)

/-- A symbol-indexed reversible permutation oracle preserves the cross Gram
when its two controlling input symbols agree. -/
theorem symbol_oracle_dot_eq {S K : Type*} [Fintype K] (O : S → K ≃ K)
    {s t : S} (h : s = t) (a b : K → ℝ) :
    dot (fun k => a (O s k)) (fun k => b (O t k)) = dot a b := by
  subst t
  exact dot_precomp_equiv (O s) a b

/-- First query factor: pre-query and post-query active amplitudes in two copies. -/
def plus {K : Type*} (a b : K → ℝ) : K ⊕ K → ℝ := Sum.elim a b

/-- Second query factor, with the post-query copy negated. -/
def minus {K : Type*} (a b : K → ℝ) : K ⊕ K → ℝ := Sum.elim a (fun k => -b k)

/-- The two-copy factors give the exact local Gram decrease. -/
theorem plus_minus_dot {K : Type*} [Fintype K] (a b c d : K → ℝ) :
    dot (plus a b) (minus c d) = dot a c - dot b d := by
  simp [dot, plus, minus, Fintype.sum_sum_type, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The local contribution is zero whenever the oracle preserves the cross Gram. -/
theorem plus_minus_dot_zero {K : Type*} [Fintype K] (a b c d : K → ℝ)
    (h : dot a c = dot b d) : dot (plus a b) (minus c d) = 0 := by
  rw [plus_minus_dot, h, sub_self]

/-- Under norm preservation the first query factor has twice the active mass. -/
theorem plus_load {K : Type*} [Fintype K] (a b : K → ℝ)
    (h : dot b b = dot a a) : dot (plus a b) (plus a b) = 2 * dot a a := by
  simp only [dot, plus, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  change dot a a + dot b b = 2 * dot a a
  rw [h]; ring

/-- Under norm preservation the second query factor also has twice the active mass. -/
theorem minus_load {K : Type*} [Fintype K] (a b : K → ℝ)
    (h : dot b b = dot a a) : dot (minus a b) (minus a b) = 2 * dot a a := by
  simp only [dot, minus, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul_neg]
  change dot a a + dot b b = 2 * dot a a
  rw [h]; ring

/-- The orthogonal sum of the first factors over the finitely many query numbers. -/
def U {X I K : Type*} (T : ℕ) (a b : X → ℕ → I → K → ℝ)
    (x : X) (i : I) (z : Fin T × (K ⊕ K)) : ℝ := plus (a x z.1 i) (b x z.1 i) z.2

/-- The orthogonal sum of the second factors over the finitely many query numbers. -/
def V {X I K : Type*} (T : ℕ) (a b : X → ℕ → I → K → ℝ)
    (x : X) (i : I) (z : Fin T × (K ⊕ K)) : ℝ := minus (a x z.1 i) (b x z.1 i) z.2

/-- Expected active-query count expressed as total pre-query active mass.
Identifying this number with an operational expectation is a separate premise
of any application to a measured algorithm. -/
def activeMass {X I K : Type*} [Fintype I] [Fintype K]
    (T : ℕ) (a : X → ℕ → I → K → ℝ) (x : X) : ℝ :=
  ∑ t : Fin T, ∑ i, dot (a x t i) (a x t i)

/-- Both global query-factor loads equal twice the total active-query mass,
assuming oracle norm preservation at every active query position. -/
theorem loads_eq_twice_activeMass {X I K : Type*} [Fintype I] [Fintype K]
    (T : ℕ) (a b : X → ℕ → I → K → ℝ) (x : X)
    (hnorm : ∀ t : Fin T, ∀ i, dot (b x t i) (b x t i) = dot (a x t i) (a x t i)) :
    (∑ i, dot (U T a b x i) (U T a b x i)) = 2 * activeMass T a x ∧
    (∑ i, dot (V T a b x i) (V T a b x i)) = 2 * activeMass T a x := by
  have hu (i : I) : dot (U T a b x i) (U T a b x i) =
      ∑ t : Fin T, 2 * dot (a x t i) (a x t i) := by
    simp only [dot, U, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun t _ => plus_load _ _ (hnorm t i)
  have hv (i : I) : dot (V T a b x i) (V T a b x i) =
      ∑ t : Fin T, 2 * dot (a x t i) (a x t i) := by
    simp only [dot, V, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun t _ => minus_load _ _ (hnorm t i)
  constructor
  · simp_rw [hu]
    rw [Finset.sum_comm]
    simp only [activeMass, Finset.mul_sum]
  · simp_rw [hv]
    rw [Finset.sum_comm]
    simp only [activeMass, Finset.mul_sum]

/-- The finite telescope for scalar Gram entries. -/
theorem finite_gram_telescope (G : ℕ → ℝ) (T : ℕ) :
    (∑ t : Fin T, (G t - G (t + 1))) = G 0 - G T := by
  rw [Fin.sum_univ_eq_sum_range (fun t => G t - G (t + 1)) T]
  have h := Finset.sum_range_sub G T
  have he (t : ℕ) : G t - G (t + 1) = -(G (t + 1) - G t) := by ring
  simp_rw [he]
  rw [Finset.sum_neg_distrib, h]
  ring

/-- Exact initial-to-final Gram factorization. Hypotheses provide (1) preservation
of the local cross Gram whenever the queried symbols agree, and (2) the global
Gram decrease as the sum of local active decreases at each query number. -/
theorem filteredSum_eq_gram_difference {I S K : Type} [Fintype I]
    [DecidableEq S] [Fintype K]
    (T : ℕ) (a b : (I → S) → ℕ → I → K → ℝ)
    (G : ℕ → (I → S) → (I → S) → ℝ)
    (hsame : ∀ x y, ∀ t : Fin T, ∀ i, x i = y i →
      dot (a x t i) (a y t i) = dot (b x t i) (b y t i))
    (hstep : ∀ x y, ∀ t : Fin T, G t x y - G (t + 1) x y =
      ∑ i, (dot (a x t i) (a y t i) - dot (b x t i) (b y t i)))
    (x y : I → S) :
    QuantumQueryComplexity.filteredSum (U T a b) (V T a b) x y = G 0 x y - G T x y := by
  unfold QuantumQueryComplexity.filteredSum
  have hi (i : I) :
      (if x i = y i then 0 else ∑ z, U T a b x i z * V T a b y i z) =
      ∑ t : Fin T, (dot (a x t i) (a y t i) - dot (b x t i) (b y t i)) := by
    by_cases h : x i = y i
    · simp only [h, ite_true]
      symm
      apply Finset.sum_eq_zero
      intro t _
      rw [hsame x y t i h, sub_self]
    · simp only [h, ite_false, U, V, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun t _ => plus_minus_dot _ _ _ _
  simp_rw [hi]
  rw [Finset.sum_comm]
  simp_rw [← hstep x y]
  exact finite_gram_telescope (fun t => G t x y) T

/-- With initial Gram entry one and a specified final-state Gram matrix, the
finite active-query factors give exactly the preparation kernel `1 - Gram`.
All amplitude evolution premises remain explicit. -/
theorem filteredSum_eq_one_sub_final_gram
    {I S K H : Type} [Fintype I]
    [DecidableEq S] [Fintype K] [Fintype H]
    (T : ℕ) (a b : (I → S) → ℕ → I → K → ℝ)
    (G : ℕ → (I → S) → (I → S) → ℝ) (psi : (I → S) → H → ℝ)
    (hsame : ∀ x y, ∀ t : Fin T, ∀ i, x i = y i →
      dot (a x t i) (a y t i) = dot (b x t i) (b y t i))
    (hstep : ∀ x y, ∀ t : Fin T, G t x y - G (t + 1) x y =
      ∑ i, (dot (a x t i) (a y t i) - dot (b x t i) (b y t i)))
    (hinit : ∀ x y, G 0 x y = 1)
    (hfinal : ∀ x y, G T x y = dot (psi x) (psi y)) (x y : I → S) :
    QuantumQueryComplexity.filteredSum (U T a b) (V T a b) x y =
      1 - dot (psi x) (psi y) := by
  rw [filteredSum_eq_gram_difference T a b G hsame hstep, hinit, hfinal]

/-! ### Tensor vectors

The algebra shared by the assemblies of exact duals from a label state tensored with weighted
child vectors. -/

/-- A filtered sum is the sum, over the coordinates where the inputs differ, of the inner
products of the two vectors there. -/
theorem filteredSum_eq_mul {I S K : Type} [Fintype I] [DecidableEq S] [Fintype K]
    (u v : (I → S) → I → K → ℝ) (x y : I → S) :
    QuantumQueryComplexity.filteredSum u v x y =
      ∑ i, (if x i = y i then (0 : ℝ) else 1) * ∑ k, u x i k * v y i k := by
  unfold QuantumQueryComplexity.filteredSum
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- Moving a weighted outer sum inside a double sum. -/
theorem sum_mul_sum_sum {α β : Type} {γ : α → Type} [Fintype α] [Fintype β]
    [∀ a, Fintype (γ a)] (δ : β → ℝ) (F : β → (a : α) → γ a → ℝ) :
    ∑ i, δ i * ∑ a, ∑ b, F i a b = ∑ a, ∑ b, ∑ i, δ i * F i a b := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The filtered inner product of the tensor vectors `a ⊗ α u` and `b ⊗ β v` is
`⟨a, b⟩ α β` times the filtered inner product of `u` and `v`. -/
theorem filteredSum_tensor {I S L K : Type} [Fintype I] [DecidableEq S] [Fintype L] [Fintype K]
    (a b : L → ℝ) (α β : ℝ) (u v : (I → S) → I → K → ℝ) (x y : I → S) :
    ∑ i, (if x i = y i then (0 : ℝ) else 1) *
        ∑ l, ∑ d, a l * α * u x i d * (b l * β * v y i d) =
      dot a b * (α * β * QuantumQueryComplexity.filteredSum u v x y) := by
  rw [filteredSum_eq_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dot, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun l _ => by ring

/-- The load of the tensor vector `a ⊗ α u` is `⟨a, a⟩ α²` times the load of `u`. -/
theorem load_tensor {I L K : Type} [Fintype I] [Fintype L] [Fintype K] (a : L → ℝ) (α : ℝ)
    (u : I → K → ℝ) :
    ∑ i, ∑ l, ∑ d, a l * α * u i d * (a l * α * u i d) =
      dot a a * (α ^ 2 * ∑ i, ∑ d, u i d * u i d) := by
  simp only [dot, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun l _ => by ring

end MonoidProduct.Infix.QueryGram
