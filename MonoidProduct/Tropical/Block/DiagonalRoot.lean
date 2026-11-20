import MonoidProduct.Tropical.Block.StreamUpper
import MonoidProduct.Tropical.ExactHistory

set_option linter.style.header false

/-!
# The diagonal square-root family

The block theorem of `square-root-products-and-optimization.tex` uses canonical
diagonal products with clean coefficient `A_D`: an interval of length `L` has
diagonal-product cost at most `A_D √L` (Section `alg:section`, where it is
supplied by `jt:aperiodic`).  In this file it is an explicit hypothesis.

* `DiagonalRootFamily M A`: for every finite physical record alphabet `S`,
  every letter map `δ : S → M` and every length `n`, the ordered product
  `δ(x₀) ⋯ δ(x_{n-1})` has a clean factorization on the physical word with
  cost at most `A √n`.  One coefficient serves every alphabet.  It is the only
  hypothesis of the block theorem (`productSqrtBound_of_diagonalRoot`).
  `RootInstances.lean` proves instances for finite commutative aperiodic
  monoids, Rees matrix monoids over the trivial group, `UT_k(𝔹)` and the
  partial-translation monoids `Mₖ`; `RootClosure.lean` transfers them to
  divisors and finite direct products.  The general finite aperiodic case
  (`jt:aperiodic`) is `BlockTriangular.hasRootFamily` (`Jones/LevelOne.lean`).

The derived forms below call nothing but the family itself.  The family at the
window's length is restricted to the promise and pulled back along the
window's coordinate embedding, so no new product oracle is introduced:

* `DiagonalRootFamily.window`: on any finite promise `read : X → Fin n → S`,
  the product over a window `[a, b) ⊆ [0, n)` has the constant profile
  `A √(b - a)`, on the original physical positions;
* `DiagonalRootFamily.promise`: the whole word, cost `A √n`;
* `DiagonalRootFamily.diagonal_window`, `diagonal_full`: for block letters
  `letter : S → BlockLetter cfg` and `M = cfg.Diag`, the diagonal tuple of the
  block product of a window, or of the whole word, read off by the free
  diagonal projection `BlockLetter.diagHom`;
* `DiagonalRootFamily.nonneg`: the coefficient is nonnegative.
-/

namespace MonoidProduct.BlockTriangular

open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory

/-- **The diagonal square-root prerequisite**: one coefficient `A` such that,
for every finite record alphabet `S`, letter map `δ : S → M` and length `n`, the
ordered product of the word has a clean (total, all-pairs) factorization of
cost at most `A √n` on the physical records. -/
def DiagonalRootFamily (M : Type) [Monoid M] [DecidableEq M] (A : ℝ) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (δ : S → M) (n : ℕ),
    HasDual (fun x : Fin n → S => orderedProd fun i => δ (x i)) (A * Real.sqrt n)

namespace DiagonalRootFamily

variable {M : Type} [Monoid M] [DecidableEq M] {A : ℝ}

/-- The coefficient of a diagonal family is nonnegative (look at length one). -/
theorem nonneg (h : DiagonalRootFamily M A) : 0 ≤ A := by
  obtain ⟨K, hK, P, hP⟩ := h Unit (fun _ => 1) 1
  have h1 := hP.1 fun _ => ()
  rw [Nat.cast_one, Real.sqrt_one, mul_one] at h1
  exact (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_self_nonneg _).trans h1

variable {S : Type} [Finite S] [DecidableEq S] {n : ℕ} {X : Type} [Fintype X]

/-- **Window products on a promise.**  For a window `[a, b)` of the physical
word, the ordered product of its letters has the constant profile
`A √(b - a)` on any finite promise, with the original query positions. -/
theorem window (h : DiagonalRootFamily M A) (δ : S → M) (read : X → Fin n → S) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ n) :
    HasProfile read (fun x => rangeProd (fun i => δ (read x i)) a b)
      (fun _ => A * Real.sqrt (b - a : ℕ)) := by
  classical
  have := Fintype.ofFinite S
  let emb : Fin (b - a) → Fin n := fun j => ⟨a + j, by omega⟩
  have hemb : Function.Injective emb := fun j j' hj =>
    Fin.ext (by simpa [emb] using congrArg Fin.val hj)
  have h1 := (h S δ (b - a)).restrictToOn fun x j => read x (emb j)
  have h2 := HasProfile.of_hasDualOn (HasDualOn.pullbackCoord hemb h1)
  have heq (x : X) : (orderedProd fun j => δ (read x (emb j))) =
      rangeProd (fun i => δ (read x i)) a b := by
    rw [orderedProd, rangeProd, rangeProd, Nat.sub_zero]
    refine congrArg List.prod (List.map_congr_left fun k hk => ?_)
    rw [List.mem_range] at hk
    rw [padAt_of_lt _ (by omega), padAt_of_lt _ (by omega)]
    simp [emb]
  exact h2.ofKer fun x y => by
    change (orderedProd fun j => δ (read x (emb j))) = orderedProd (fun j => δ (read y (emb j)))
      ↔ _
    rw [heq x, heq y]

/-- **The whole word on a promise**, at cost `A √n`. -/
theorem promise (h : DiagonalRootFamily M A) (δ : S → M) (read : X → Fin n → S) :
    HasProfile read (fun x => orderedProd fun i => δ (read x i)) (fun _ => A * Real.sqrt n) := by
  simpa [orderedProd] using h.window δ read (Nat.zero_le n) le_rfl

variable {cfg : BlockConfig}

/-- **Diagonal tuples of window products of block letters.**  The diagonal
tuple is read off each queried matrix by the free projection `diagHom`. -/
theorem diagonal_window (h : DiagonalRootFamily cfg.Diag A) (letter : S → BlockLetter cfg)
    (read : X → Fin n → S) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    HasProfile read
      (fun x => BlockLetter.diagHom (rangeProd (fun i => letter (read x i)) a b))
      (fun _ => A * Real.sqrt (b - a : ℕ)) := by
  classical
  refine (h.window (fun s => BlockLetter.diagHom (letter s)) read hab hb).ofKer fun x y => ?_
  rw [diagHom_rangeProd (fun i => letter (read x i)),
    diagHom_rangeProd (fun i => letter (read y i))]

/-- **The diagonal tuple of the full block product**, at cost `A √n`. -/
theorem diagonal_full (h : DiagonalRootFamily cfg.Diag A) (letter : S → BlockLetter cfg)
    (read : X → Fin n → S) :
    HasProfile read (fun x => BlockLetter.diagHom (blockProd fun i => letter (read x i)))
      (fun _ => A * Real.sqrt n) := by
  classical
  have hw := h.diagonal_window letter read (Nat.zero_le n) le_rfl
  rw [Nat.sub_zero] at hw
  refine hw.ofKer fun x y => ?_
  rw [blockProd, blockProd, ← orderedProd_eq_prod_ofFn, ← orderedProd_eq_prod_ofFn]
  rfl

end DiagonalRootFamily

end MonoidProduct.BlockTriangular
