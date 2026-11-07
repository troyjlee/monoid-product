import MonoidProduct.Dyck.M2.Algebra
import QuantumQueryComplexity.HasDual
import QuantumQueryComplexity.Quantum.UniformHasDual
import Mathlib.Analysis.Asymptotics.Defs
import QuantumQueryComplexity.Quantum.Postcomp

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Exact constant-overhead reduction of `M₂` product to lazy zero

The four-letter code is local: every virtual letter depends on at most one
original input. Nine contextual zero tests determine the product. Shared-input
dual composition charges two for each virtual query, including repeated access
to the same original coordinate; no free-oracle simulation is assumed.
-/

namespace MonoidProduct.M2
open QuantumQueryComplexity

/-- The original coordinate owning a slot in the four-letter encoding. -/
def blockIndex {n : ℕ} (k : Fin (n * 4)) : Fin n :=
  ⟨k.val / 4, by have := k.isLt; omega⟩

/-- Flatten the four-slot representatives without deleting lazy identities. -/
def encode {n : ℕ} (x : Fin n → DyckNF 2) (k : Fin (n * 4)) : LazyLetter :=
  code (x (blockIndex k)) ⟨k.val % 4, Nat.mod_lt _ (by norm_num)⟩

/-- Flattening preserves the exact ordered product. -/
theorem encode_product {n : ℕ} (x : Fin n → DyckNF 2) :
    lazyProduct (n * 4) (encode x) = orderedProd x := by
  unfold lazyProduct
  rw [orderedProd_eq_prod_ofFn, List.ofFn_mul, List.prod_flatten, List.map_ofFn]
  rw [orderedProd_eq_prod_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  have hi : (fun j : Fin 4 => lazyLetter (encode x
      ⟨i.val * 4 + j.val, by have := i.isLt; have := j.isLt; omega⟩)) =
      fun j => lazyLetter (code (x i) j) := by
    funext j
    have hb : blockIndex (⟨i.val * 4 + j.val, by have := i.isLt; have := j.isLt; omega⟩ :
        Fin (n * 4)) = i := by
      apply Fin.ext
      simp [blockIndex]
      omega
    simp only [encode, hb]
    congr 2
    apply Fin.ext
    simp
  dsimp only [Function.comp_apply]
  rw [hi]
  exact code_product (x i)

/-- Lazy products split at a known concatenation boundary. -/
theorem lazyProduct_append {m n : ℕ} (x : Fin m → LazyLetter) (y : Fin n → LazyLetter) :
    lazyProduct (m + n) (Fin.append x y) = lazyProduct m x * lazyProduct n y := by
  have hm : (fun i => lazyLetter (Fin.append x y i)) =
      Fin.append (fun i => lazyLetter (x i)) (fun i => lazyLetter (y i)) := by
    funext i
    exact Fin.addCases (fun j => by simp) (fun j => by simp) i
  simp only [lazyProduct, orderedProd_eq_prod_ofFn, hm,
    List.ofFn_fin_append, List.prod_append]

/-- Casting a known length equality does not alter the ordered product. -/
theorem lazyProduct_cast {m n : ℕ} (h : m = n) (x : Fin n → LazyLetter) :
    lazyProduct m (fun i => x (Fin.cast h i)) = lazyProduct n x := by
  subst n
  rfl

/-- The two singleton contexts, each padded to four letters. -/
def rawContext {n : ℕ} (ij : Fin 3 × Fin 3) (x : Fin n → DyckNF 2) :
    Fin (4 + n * 4 + 4) → LazyLetter :=
  Fin.append (Fin.append (code (singleton 0 ij.1)) (encode x)) (code (singleton ij.2 0))

/-- A contextual lazy word of the paper's length `4n + 8`. -/
def contextWord {n : ℕ} (ij : Fin 3 × Fin 3) (x : Fin n → DyckNF 2)
    (k : Fin (4 * n + 8)) : LazyLetter :=
  rawContext ij x (Fin.cast (by omega) k)

/-- Exact evaluation of every contextual encoding. -/
theorem contextWord_product {n : ℕ} (ij : Fin 3 × Fin 3) (x : Fin n → DyckNF 2) :
    lazyProduct (4 * n + 8) (contextWord ij x) =
      singleton 0 ij.1 * orderedProd x * singleton ij.2 0 := by
  unfold contextWord
  rw [lazyProduct_cast]
  simp only [rawContext, lazyProduct_append, code_product, encode_product]

/-- Each zero test is exactly its corresponding entry of the zero profile. -/
theorem contextWord_zero {n : ℕ} (ij : Fin 3 × Fin 3) (x : Fin n → DyckNF 2) :
    lazyZero (4 * n + 8) (contextWord ij x) = zeroProfile (orderedProd x) ij := by
  simp only [lazyZero, contextWord_product, zeroProfile]

/-- The nine lazy zero tests determine the full arbitrary-input product. -/
theorem product_eq_of_context_tests {n : ℕ} {x y : Fin n → DyckNF 2}
    (h : ∀ ij, lazyZero (4 * n + 8) (contextWord ij x) =
      lazyZero (4 * n + 8) (contextWord ij y)) : orderedProd x = orderedProd y := by
  apply zeroProfile_injective
  funext ij
  simpa only [contextWord_zero] using h ij

private theorem append_hasDual {n m l : ℕ}
    (a : (Fin n → DyckNF 2) → Fin m → LazyLetter)
    (b : (Fin n → DyckNF 2) → Fin l → LazyLetter)
    (ha : ∀ i, HasDual (fun x => a x i) 2)
    (hb : ∀ i, HasDual (fun x => b x i) 2) (i : Fin (m + l)) :
    HasDual (fun x => Fin.append (a x) (b x) i) 2 := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa using ha j
  · intro j
    simpa using hb j

/-- A virtual contextual letter has dual cost at most two physical queries. -/
theorem contextWord_coord_hasDual (n : ℕ) (ij : Fin 3 × Fin 3) (k : Fin (4 * n + 8)) :
    HasDual (fun x : Fin n → DyckNF 2 => contextWord ij x k) 2 := by
  unfold contextWord rawContext
  apply append_hasDual
  · intro i
    apply append_hasDual
    · intro j
      exact (hasDual_const (fun _ _ => rfl)).mono (by norm_num)
    · intro j
      exact hasDual_ofCoord (blockIndex j) (fun a => code a
        ⟨j.val % 4, Nat.mod_lt _ (by norm_num)⟩)
  · intro j
    exact (hasDual_const (fun _ _ => rfl)).mono (by norm_num)

/-- Charge the local oracle simulation using shared-input composition. -/
theorem contextTest_hasDual (n : ℕ) {c : ℝ}
    (h : HasDual (lazyZero (4 * n + 8)) c) (ij : Fin 3 × Fin 3) :
    HasDual (fun x : Fin n → DyckNF 2 =>
      lazyZero (4 * n + 8) (contextWord ij x)) (2 * c) := by
  exact (h.weighted_const (c₀ := 2) (by norm_num)).composeShared
    (fun _ => by norm_num) (contextWord_coord_hasDual n ij)

/-- Constant-overhead dual reduction: nine tests, each with simulation cost two,
and the factor-two general joint-output construction. -/
theorem product_hasDual_of_lazyZero (n : ℕ) {c : ℝ}
    (h : HasDual (lazyZero (4 * n + 8)) c) :
    HasDual (orderedProd : (Fin n → DyckNF 2) → DyckNF 2) (36 * c) := by
  have hfamily := HasDual.combine (id : ((Fin 3 × Fin 3) → Bool) → _)
    (c := fun _ => 2 * c) (fun _ => mul_nonneg (by norm_num) h.nonneg)
    (contextTest_hasDual n h)
  have hprod := hfamily.ofKer (f' := (orderedProd : (Fin n → DyckNF 2) → DyckNF 2))
    (fun x y => ⟨fun hxy => product_eq_of_context_tests (fun ij => congrFun hxy ij),
      fun hxy => by funext ij; simp only [contextWord_zero, hxy]⟩)
  convert hprod using 1
  simp
  ring

/-- Uniform bounded-error query extraction for arbitrary-input `M₂` product. -/
theorem product_qQuery_of_lazyZero (n : ℕ) {c : ℝ}
    (h : HasDual (lazyZero (4 * n + 8)) c) :
    (qQuery (orderedProd : (Fin n → DyckNF 2) → DyckNF 2) (1 / 3) : ℝ) ≤
      uniformExtractionConstant * (1 + 36 * c) := by
  let : Nonempty (DyckNF 2) := ⟨1⟩
  exact qQueryOn_third_le_of_hasDualOn_uniform (product_hasDual_of_lazyZero n h).hasDualOn
    (mul_nonneg (by norm_num) h.nonneg)

/-- Restriction to the lazy subalphabet followed by the zero test.
The alphabet map is injective, so only output postprocessing costs a factor two. -/
theorem lazyZero_hasDual_of_product (n : ℕ) {c : ℝ}
    (h : HasDual (orderedProd : (Fin n → DyckNF 2) → DyckNF 2) c) :
    HasDual (lazyZero n) (2 * c) := by
  let : Nonempty (DyckNF 2) := ⟨1⟩
  have hinj : Function.Injective lazyLetter := by decide
  exact (h.alphaMap hinj).postcomp h.nonneg (fun p => decide (p = DyckNF.zero))

private theorem context_sqrt_le (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt ((4 * n + 8 : ℕ) : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have ht := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (4 * n + 8))
  push_cast at ht ⊢
  nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sqrt_nonneg ((4 * n + 8 : ℕ) : ℝ)]

/-- A lazy-zero square-root bound transports to every arbitrary-input product.
The empty input is treated as a constant, without paying for its fixed contexts. -/
theorem product_hasDual_sqrt_of_lazyZero (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (h : HasDual (lazyZero (4 * n + 8)) (A * Real.sqrt ((4 * n + 8 : ℕ) : ℝ))) :
    HasDual (orderedProd : (Fin n → DyckNF 2) → DyckNF 2)
      ((144 * A) * Real.sqrt (n : ℝ)) := by
  by_cases hn : n = 0
  · subst n
    simpa using (hasDual_const (f := (orderedProd : (Fin 0 → DyckNF 2) → DyckNF 2))
      (fun x y => congrArg _ (Subsingleton.elim x y)))
  · apply (product_hasDual_of_lazyZero n h).mono
    have hs := mul_le_mul_of_nonneg_left (context_sqrt_le n (by omega)) hA
    nlinarith

/-- Conditional native quantum query bound, including length zero. -/
theorem product_qQuery_sqrt_of_lazyZero (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (h : HasDual (lazyZero (4 * n + 8)) (A * Real.sqrt ((4 * n + 8 : ℕ) : ℝ))) :
    (qQuery (orderedProd : (Fin n → DyckNF 2) → DyckNF 2) (1 / 3) : ℝ) ≤
      (8192 * (1 + 144 * A)) * Real.sqrt (n : ℝ) := by
  let : Nonempty (DyckNF 2) := ⟨1⟩
  by_cases hn : n = 0
  · subst n
    have hz : qQuery (orderedProd : (Fin 0 → DyckNF 2) → DyckNF 2) (1 / 3) = 0 :=
      qQueryOn_const_eq_zero id
        (c := orderedProd (fun i : Fin 0 => Fin.elim0 i))
        (fun x => congrArg _ (Subsingleton.elim _ _)) (by norm_num)
    rw [hz]
    simp
  · have hs : 1 ≤ Real.sqrt (n : ℝ) :=
      Real.one_le_sqrt.2 (by exact_mod_cast (show 1 ≤ n by omega))
    have hu := qQueryOn_third_le_of_hasDualOn_uniform
      (product_hasDual_sqrt_of_lazyZero n A hA h).hasDualOn (by positivity)
    change (qQuery _ _ : ℝ) ≤ _ at hu
    norm_num [uniformExtractionConstant] at hu
    nlinarith

/-- The constant-overhead reduction preserves the requested `O(√n)` rate. -/
theorem product_qQuery_isBigO_sqrt_of_lazyZero (A : ℝ) (hA : 0 ≤ A)
    (h : ∀ n, HasDual (lazyZero n) (A * Real.sqrt (n : ℝ))) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (qQuery (orderedProd : (Fin n → DyckNF 2) → DyckNF 2) (1 / 3) : ℝ))
      (fun n : ℕ => Real.sqrt (n : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (8192 * (1 + 144 * A))
  apply Filter.Eventually.of_forall
  intro n
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_nonneg (Real.sqrt_nonneg _)] using product_qQuery_sqrt_of_lazyZero n A hA (h _)

end MonoidProduct.M2
