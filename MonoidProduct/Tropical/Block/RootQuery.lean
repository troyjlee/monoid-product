import MonoidProduct.Tropical.Block.Induction
import MonoidProduct.Tropical.Block.Special

set_option linter.style.header false

/-!
# The block theorem conditional on the diagonal family, and native extraction

`main:block-product` and `main:statement` of `square-root-products-and-optimization.tex`, with
the diagonal square-root family (`DiagonalRootFamily cfg.Diag A`, supplied in the manuscript by
`jt:aperiodic`) as the only hypothesis.

* `hasDual_product_sqrt_of_diagonalRoot`: the exact full product of a word of length `n` over
  any finite record alphabet has a clean dual solution of cost `productConst cfg A · √n`.
* `product_queryCounts_of_diagonalRoot`: an attained bounded-error native query count at most
  `rootQueryConst cfg A · √n`, with the whole output matrix correct with probability at least
  `2/3`; the empty word costs no query.
* `product_qQuery_sqrt_of_diagonalRoot`: the same bound on the bounded-error query complexity.
* `productSqrtBound_of_diagonalRoot`: the target statement `ProductSqrtBound cfg`.  The
  coefficient is fixed from the configuration and `A` before the alphabet and the length.
* `diagonalRootFamily_of_subsingleton`, `productSqrtBound_scalar`: a trivial diagonal monoid has
  the diagonal family with coefficient `0`, so the theorem is unconditional for scalar diagonal
  blocks, i.e. for max-plus upper unitriangular products.
-/

namespace MonoidProduct.BlockTriangular

open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory Hulls

variable {cfg : BlockConfig}

/-- The full product is the matrix of the weighted product of the word. -/
private theorem rq_fullProd_eq {S : Type} (letter : S → BlockLetter cfg) {n : ℕ} (x : Fin n → S) :
    fullProd letter x = (wprod letter (id : (Fin n → S) → Fin n → S) x 0 n).mat := by
  rw [fullProd, ← blockProd_mat, blockProd, ← orderedProd_eq_prod_ofFn]
  rfl

/-- The full product as a profile on all words. -/
private theorem rq_hasProfile {A : ℝ} (hA : DiagonalRootFamily cfg.Diag A) (S : Type) [Fintype S]
    [DecidableEq S] (letter : S → BlockLetter cfg) (n : ℕ) :
    HasProfile (id : (Fin n → S) → Fin n → S) (fun x : Fin n → S => fullProd letter x)
      (fun _ => productConst cfg A * Real.sqrt n) := by
  classical
  refine (hasProfile_product_of_diagonalRoot hA letter (id : (Fin n → S) → Fin n → S)).ofKer
    fun x y => ?_
  rw [rq_fullProd_eq, rq_fullProd_eq]
  exact ⟨fun h => h ▸ rfl, fun h => BlockLetter.ext h⟩

/-- **The native query coefficient** of the block theorem, conditional on the diagonal family. -/
noncomputable def rootQueryConst (cfg : BlockConfig) (A : ℝ) : ℝ :=
  uniformExtractionConstant * (1 + productConst cfg A)

/-- **The block theorem, dual form** (`main:block-product`, conditional on the diagonal family):
the exact full product has a clean dual solution of cost `productConst cfg A · √n`, for every
finite record alphabet. -/
theorem hasDual_product_sqrt_of_diagonalRoot {A : ℝ} (hA : DiagonalRootFamily cfg.Diag A)
    (S : Type) [Finite S] [DecidableEq S] (letter : S → BlockLetter cfg) (n : ℕ) :
    HasDual (fun x : Fin n → S => fullProd letter x) (productConst cfg A * Real.sqrt n) := by
  have := Fintype.ofFinite S
  exact HasDual.of_hasDualOn_id ((rq_hasProfile hA S letter n).hasDualOn fun _ => le_rfl)

/-- **The block theorem, attained query counts** (conditional on the diagonal family). -/
theorem product_queryCounts_of_diagonalRoot {A : ℝ} (hA : DiagonalRootFamily cfg.Diag A)
    (S : Type) [Fintype S] [DecidableEq S] (letter : S → BlockLetter cfg) (n : ℕ) :
    ∃ q ∈ QueryCounts (id : (Fin n → S) → Fin n → S) (fun x : Fin n → S => fullProd letter x)
      (1 / 3), (q : ℝ) ≤ rootQueryConst cfg A * Real.sqrt n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, zero_mem_queryCounts_fullProd_zero letter (by norm_num), by simp⟩
  have hP := productConst_nonneg (cfg := cfg) hA.nonneg
  obtain ⟨K, hK, Q, hQ⟩ := (rq_hasProfile hA S letter n).hasDualOn fun _ => le_rfl
  let _ := hK
  let _ := Classical.decEq K
  obtain ⟨q, hq, hqle⟩ := exists_algorithm_of_dualPairOn_uniform Q hQ (by positivity)
  refine ⟨q, queryCounts_mono (by norm_num) hq, hqle.trans ?_⟩
  have h1 : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  unfold rootQueryConst uniformExtractionConstant
  nlinarith

/-- **The block theorem, bounded-error query complexity** (conditional on the diagonal family). -/
theorem product_qQuery_sqrt_of_diagonalRoot {A : ℝ} (hA : DiagonalRootFamily cfg.Diag A)
    (S : Type) [Fintype S] [DecidableEq S] (letter : S → BlockLetter cfg) (n : ℕ) :
    (qQueryOn (id : (Fin n → S) → Fin n → S) (fun x : Fin n → S => fullProd letter x) (1 / 3) :
      ℝ) ≤ rootQueryConst cfg A * Real.sqrt n := by
  obtain ⟨q, hq, hqle⟩ := product_queryCounts_of_diagonalRoot hA S letter n
  exact (Nat.cast_le.2 (Nat.sInf_le hq)).trans hqle

/-- **`main:statement` from the diagonal family**: the target statement holds for every
configuration whose diagonal monoids have a diagonal square-root family. -/
theorem productSqrtBound_of_diagonalRoot {A : ℝ} (hA : DiagonalRootFamily cfg.Diag A) :
    ProductSqrtBound cfg := by
  refine ⟨rootQueryConst cfg A, ?_, fun S _ _ letter n =>
    product_queryCounts_of_diagonalRoot hA S letter n⟩
  have := productConst_nonneg (cfg := cfg) hA.nonneg
  unfold rootQueryConst uniformExtractionConstant
  positivity

/-- A trivial monoid has the diagonal family with coefficient `0`: every product is `1`. -/
theorem diagonalRootFamily_of_subsingleton (M : Type) [Monoid M] [DecidableEq M]
    [Subsingleton M] : DiagonalRootFamily M 0 := by
  intro S _ _ δ n
  rw [zero_mul]
  exact HasDual.of_hasDualOn_id (hasDualOn_of_const _ fun _ _ => Subsingleton.elim _ _)

/-- **Scalar diagonal blocks, unconditionally**: max-plus upper unitriangular products of fixed
width have the square-root bound, uniformly over all finite numerical alphabets. -/
theorem productSqrtBound_scalar (k : ℕ) (hk : 0 < k) : ProductSqrtBound (scalarConfig k hk) := by
  have : Subsingleton (scalarConfig k hk).Diag :=
    ⟨fun a b => funext fun r => Subtype.ext ((Submonoid.mem_bot.1 (a r).2).trans
      (Submonoid.mem_bot.1 (b r).2).symm)⟩
  exact productSqrtBound_of_diagonalRoot (diagonalRootFamily_of_subsingleton _)

end MonoidProduct.BlockTriangular
