import MonoidProduct.Dyck.FixedHeight.AtomicEncoding
import QuantumQueryComplexity.HasDual
import QuantumQueryComplexity.Quantum.UniformHasDual
import Mathlib.Analysis.Asymptotics.Defs
import QuantumQueryComplexity.Quantum.Postcomp

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Exact polynomial-overhead reduction of `Mₖ` product to lazy zero

The fixed-width code is local: every virtual letter depends on at most one
original input. (k+1)² contextual zero tests determine the product. Shared-input
dual composition charges two for each virtual query, including repeated access
to the same original coordinate; no free-oracle simulation is assumed.
-/

namespace MonoidProduct.FixedHeight.GeneralBoundary
variable {k : ℕ}
open QuantumQueryComplexity FixedHeight

/-- The original coordinate owning a slot in the fixed-width encoding. -/
def blockIndex {n : ℕ} (slot : Fin (n * atomicWidth k)) : Fin n :=
  ⟨slot.val / atomicWidth k, (Nat.div_lt_iff_lt_mul (by unfold atomicWidth; omega)).mpr slot.isLt⟩

/-- Flatten the fixed-width representatives without deleting lazy identities. -/
def encode {n : ℕ} (x : Fin n → DyckNF k) (slot : Fin (n * atomicWidth k)) : LazyLetter :=
  code (x (blockIndex slot)) ⟨slot.val % atomicWidth k, Nat.mod_lt _ (by unfold atomicWidth; omega)⟩

/-- Flattening preserves the exact ordered product. -/
theorem encode_product {n : ℕ} (x : Fin n → DyckNF k) :
    lazyProduct k (n * atomicWidth k) (encode x) = orderedProd x := by
  unfold lazyProduct
  rw [orderedProd_eq_prod_ofFn, List.ofFn_mul, List.prod_flatten, List.map_ofFn]
  rw [orderedProd_eq_prod_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  have hi : (fun j : Fin (atomicWidth k) => lazyLetter k (encode x
      ⟨i.val * atomicWidth k + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩)) =
      fun j => lazyLetter k (code (x i) j) := by
    funext j
    have hb : blockIndex (⟨i.val * atomicWidth k + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩ :
        Fin (n * atomicWidth k)) = i := by
      apply Fin.ext
      simp only [blockIndex, Nat.mul_comm i.val, Nat.mul_add_div (by unfold atomicWidth; omega : 0 < atomicWidth k), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    simp only [encode, hb]
    congr 2
    apply Fin.ext
    exact Nat.mul_add_mod_of_lt j.isLt
  dsimp only [Function.comp_apply]
  rw [hi]
  simpa only [lazyProduct, orderedProd_eq_prod_ofFn] using code_product (x i)

/-- Lazy products split at a known concatenation boundary. -/
theorem lazyProduct_append {m n : ℕ} (x : Fin m → LazyLetter) (y : Fin n → LazyLetter) :
    lazyProduct k (m + n) (Fin.append x y) = lazyProduct k m x * lazyProduct k n y := by
  have hm : (fun i => lazyLetter k (Fin.append x y i)) =
      Fin.append (fun i => lazyLetter k (x i)) (fun i => lazyLetter k (y i)) := by
    funext i
    exact Fin.addCases (fun j => by simp) (fun j => by simp) i
  simp only [lazyProduct, orderedProd_eq_prod_ofFn, hm,
    List.ofFn_fin_append, List.prod_append]

/-- Casting a known length equality does not alter the ordered product. -/
theorem lazyProduct_cast {m n : ℕ} (h : m = n) (x : Fin n → LazyLetter) :
    lazyProduct k m (fun i => x (Fin.cast h i)) = lazyProduct k n x := by
  subst n
  rfl

/-- The two singleton contexts, each padded to the atomic width. -/
def rawContext {n : ℕ} (ij : Fin (k + 1) × Fin (k + 1)) (x : Fin n → DyckNF k) :
    Fin (atomicWidth k + n * atomicWidth k + atomicWidth k) → LazyLetter :=
  Fin.append (Fin.append (code (singleton 0 ij.1)) (encode x)) (code (singleton ij.2 0))

/-- A contextual lazy word of the fixed physical length `(3k+1)(n+2)`. -/
def contextWord {n : ℕ} (ij : Fin (k + 1) × Fin (k + 1)) (x : Fin n → DyckNF k)
    (slot : Fin (atomicWidth k * n + 2 * atomicWidth k)) : LazyLetter :=
  rawContext ij x (Fin.cast (by ring) slot)

/-- Exact evaluation of every contextual encoding. -/
theorem contextWord_product {n : ℕ} (ij : Fin (k + 1) × Fin (k + 1)) (x : Fin n → DyckNF k) :
    lazyProduct k (atomicWidth k * n + 2 * atomicWidth k) (contextWord ij x) =
      singleton 0 ij.1 * orderedProd x * singleton ij.2 0 := by
  unfold contextWord
  rw [lazyProduct_cast]
  unfold rawContext
  rw [lazyProduct_append, lazyProduct_append, code_product, code_product, encode_product]

/-- Each zero test is exactly its corresponding entry of the zero profile. -/
theorem contextWord_zero {n : ℕ} (ij : Fin (k + 1) × Fin (k + 1)) (x : Fin n → DyckNF k) :
    lazyZero k (atomicWidth k * n + 2 * atomicWidth k) (contextWord ij x) = zeroProfile (orderedProd x) ij := by
  simp only [lazyZero, contextWord_product, zeroProfile]

/-- The (k+1)² lazy zero tests determine the full arbitrary-input product. -/
theorem product_eq_of_context_tests {n : ℕ} {x y : Fin n → DyckNF k}
    (h : ∀ ij, lazyZero k (atomicWidth k * n + 2 * atomicWidth k) (contextWord ij x) =
      lazyZero k (atomicWidth k * n + 2 * atomicWidth k) (contextWord ij y)) : orderedProd x = orderedProd y := by
  apply zeroProfile_injective k
  funext ij
  simpa only [contextWord_zero] using h ij

private theorem append_hasDual {n m l : ℕ}
    (a : (Fin n → DyckNF k) → Fin m → LazyLetter)
    (b : (Fin n → DyckNF k) → Fin l → LazyLetter)
    (ha : ∀ i, HasDual (fun x => a x i) 2)
    (hb : ∀ i, HasDual (fun x => b x i) 2) (i : Fin (m + l)) :
    HasDual (fun x => Fin.append (a x) (b x) i) 2 := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa using ha j
  · intro j
    simpa using hb j

/-- A virtual contextual letter has dual cost at most two physical queries. -/
theorem contextWord_coord_hasDual (n : ℕ) (ij : Fin (k + 1) × Fin (k + 1)) (slot : Fin (atomicWidth k * n + 2 * atomicWidth k)) :
    HasDual (fun x : Fin n → DyckNF k => contextWord ij x slot) 2 := by
  unfold contextWord rawContext
  apply append_hasDual
  · intro i
    apply append_hasDual
    · intro j
      exact (hasDual_const (fun _ _ => rfl)).mono (by positivity)
    · intro j
      exact hasDual_ofCoord (blockIndex j) (fun a => code a
        ⟨j.val % atomicWidth k, Nat.mod_lt _ (by unfold atomicWidth; omega)⟩)
  · intro j
    exact (hasDual_const (fun _ _ => rfl)).mono (by positivity)

/-- Charge the local oracle simulation using shared-input composition. -/
theorem contextTest_hasDual (n : ℕ) {c : ℝ}
    (h : HasDual (lazyZero k (atomicWidth k * n + 2 * atomicWidth k)) c) (ij : Fin (k + 1) × Fin (k + 1)) :
    HasDual (fun x : Fin n → DyckNF k =>
      lazyZero k (atomicWidth k * n + 2 * atomicWidth k) (contextWord ij x)) (2 * c) := by
  exact (h.weighted_const (c₀ := 2) (by positivity)).composeShared
    (fun _ => by positivity) (contextWord_coord_hasDual n ij)

/-- Polynomial-overhead dual reduction: (k+1)² tests, each with simulation cost two,
and the factor-two general joint-output construction. -/
theorem product_hasDual_of_lazyZero (n : ℕ) {c : ℝ}
    (h : HasDual (lazyZero k (atomicWidth k * n + 2 * atomicWidth k)) c) :
    HasDual (orderedProd : (Fin n → DyckNF k) → DyckNF k) (4 * (k + 1 : ℝ)^2 * c) := by
  have hfamily := HasDual.combine (id : ((Fin (k + 1) × Fin (k + 1)) → Bool) → _)
    (c := fun _ => 2 * c) (fun _ => mul_nonneg (by positivity) h.nonneg)
    (contextTest_hasDual n h)
  have hprod := hfamily.ofKer (f' := (orderedProd : (Fin n → DyckNF k) → DyckNF k))
    (fun x y => ⟨fun hxy => product_eq_of_context_tests (fun ij => congrFun hxy ij),
      fun hxy => by funext ij; simp only [contextWord_zero, hxy]⟩)
  convert hprod using 1
  simp
  ring

/-- Uniform bounded-error query extraction for arbitrary-input `Mₖ` product. -/
theorem product_qQuery_of_lazyZero (n : ℕ) {c : ℝ}
    (h : HasDual (lazyZero k (atomicWidth k * n + 2 * atomicWidth k)) c) :
    (qQuery (orderedProd : (Fin n → DyckNF k) → DyckNF k) (1 / 3) : ℝ) ≤
      uniformExtractionConstant * (1 + 4 * (k + 1 : ℝ)^2 * c) := by
  let : Nonempty (DyckNF k) := ⟨1⟩
  exact qQueryOn_third_le_of_hasDualOn_uniform (product_hasDual_of_lazyZero n h).hasDualOn
    (mul_nonneg (by positivity) h.nonneg)

private theorem context_sqrt_le (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt ((atomicWidth k * n + 2 * atomicWidth k : ℕ) : ℝ) ≤
      (3 * atomicWidth k : ℝ) * Real.sqrt (n : ℝ) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw : (1 : ℝ) ≤ atomicWidth k := by exact_mod_cast (show 1 ≤ atomicWidth k by unfold atomicWidth; omega)
  have algebra (w t : ℝ) (hw : 1 ≤ w) (ht : 1 ≤ t) : w*t+2*w ≤ (3*w)^2*t := by
    have h1 : w ≤ w*t := by nlinarith
    have h2 : w*t ≤ w^2*t := by
      exact mul_le_mul_of_nonneg_right (by nlinarith : w ≤ w^2) (by linarith)
    nlinarith
  have hlen : ((atomicWidth k * n + 2 * atomicWidth k : ℕ) : ℝ) ≤
      (3 * atomicWidth k : ℝ)^2 * n := by
    convert algebra (atomicWidth k) n hw hnR using 1 <;> push_cast <;> ring
  calc
    _ ≤ Real.sqrt ((3 * atomicWidth k : ℝ)^2 * n) := Real.sqrt_le_sqrt hlen
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- A lazy-zero square-root bound transports to every arbitrary-input product.
The empty input is treated as a constant, without paying for its fixed contexts. -/
theorem product_hasDual_sqrt_of_lazyZero (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (h : HasDual (lazyZero k (atomicWidth k * n + 2 * atomicWidth k)) (A * Real.sqrt ((atomicWidth k * n + 2 * atomicWidth k : ℕ) : ℝ))) :
    HasDual (orderedProd : (Fin n → DyckNF k) → DyckNF k)
      (((12 * (k + 1 : ℝ)^2 * atomicWidth k) * A) * Real.sqrt (n : ℝ)) := by
  by_cases hn : n = 0
  · subst n
    simpa using (hasDual_const (f := (orderedProd : (Fin 0 → DyckNF k) → DyckNF k))
      (fun x y => congrArg _ (Subsingleton.elim x y)))
  · apply (product_hasDual_of_lazyZero n h).mono
    have hs := mul_le_mul_of_nonneg_left (context_sqrt_le (k := k) n (by omega)) hA
    nlinarith

/-- Conditional native quantum query bound, including length zero. -/
theorem product_qQuery_sqrt_of_lazyZero (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (h : HasDual (lazyZero k (atomicWidth k * n + 2 * atomicWidth k)) (A * Real.sqrt ((atomicWidth k * n + 2 * atomicWidth k : ℕ) : ℝ))) :
    (qQuery (orderedProd : (Fin n → DyckNF k) → DyckNF k) (1 / 3) : ℝ) ≤
      (8192 * (1 + (12 * (k + 1 : ℝ)^2 * atomicWidth k) * A)) * Real.sqrt (n : ℝ) := by
  let : Nonempty (DyckNF k) := ⟨1⟩
  by_cases hn : n = 0
  · subst n
    have hz : qQuery (orderedProd : (Fin 0 → DyckNF k) → DyckNF k) (1 / 3) = 0 :=
      qQueryOn_const_eq_zero id
        (c := orderedProd (fun i : Fin 0 => Fin.elim0 i))
        (fun x => congrArg _ (Subsingleton.elim _ _)) (by positivity)
    rw [hz]
    simp
  · have hs : 1 ≤ Real.sqrt (n : ℝ) :=
      Real.one_le_sqrt.2 (by exact_mod_cast (show 1 ≤ n by omega))
    have hu := qQueryOn_third_le_of_hasDualOn_uniform
      (product_hasDual_sqrt_of_lazyZero n A hA h).hasDualOn (by positivity)
    change (qQuery _ _ : ℝ) ≤ _ at hu
    norm_num only [uniformExtractionConstant] at hu
    nlinarith

/-- The polynomial-overhead reduction preserves the requested `O(√n)` rate. -/
theorem product_qQuery_isBigO_sqrt_of_lazyZero (A : ℝ) (hA : 0 ≤ A)
    (h : ∀ n, HasDual (lazyZero k n) (A * Real.sqrt (n : ℝ))) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (qQuery (orderedProd : (Fin n → DyckNF k) → DyckNF k) (1 / 3) : ℝ))
      (fun n : ℕ => Real.sqrt (n : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (8192 * (1 + (12 * (k + 1 : ℝ)^2 * atomicWidth k) * A))
  apply Filter.Eventually.of_forall
  intro n
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_nonneg (Real.sqrt_nonneg _)] using product_qQuery_sqrt_of_lazyZero n A hA (h _)

/-- The fully charged recovery overhead is cubic in the height. -/
theorem productRecovery_coefficient_le (k : ℕ) :
    12 * (k + 1 : ℝ)^2 * atomicWidth k ≤ 36 * (k + 1 : ℝ)^3 := by
  calc
    _ ≤ 12 * (k + 1 : ℝ)^2 * (3 * (k + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      norm_num [atomicWidth]
      linarith
    _ = _ := by ring

end MonoidProduct.FixedHeight.GeneralBoundary
