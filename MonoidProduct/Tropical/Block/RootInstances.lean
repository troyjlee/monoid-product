import MonoidProduct.Tropical.Block.RootClosure
import MonoidProduct.Infix.SquareRootUpperBound
import MonoidProduct.UT.Upper
import MonoidProduct.WidthCerts
import MonoidProduct.Dyck.FixedHeight.RootQuery

set_option linter.style.header false

/-!
# Diagonal square-root families from the proved product theorems

The library already proves unconditional square-root full-product duals for four families of
finite aperiodic monoids.  Each becomes a diagonal square-root family, with a coefficient fixed by
the monoid alone:

* `diagonalRootFamily_comm`: every finite commutative aperiodic monoid `M`, coefficient
  `16 √|M|` (the essential-width certificate with width `|M| - 1`,
  `hasDual_prodFun_card_monoid`);
* `diagonalRootFamily_rees`: every finite Rees matrix monoid `Rees1 P` over the trivial group
  (in particular `A₂¹` and `B₂¹`), coefficient `2 (8 z(P) c_inf + 48)`, `z(P)` the number of zero
  sandwich entries and `c_inf = infixSqrtConstant` (`hasDual_wordProd_rees_sqrt`, relabelled
  by `DiagonalRootFamily.of_self`);
* `diagonalRootFamily_but`: the Boolean unitriangular monoid `UT_k(𝔹)`, coefficient
  `8 √(k choose 2)` (`hasDual_wordProd_but`, already for arbitrary letter maps);
* `exists_diagonalRootFamily_dyck`: the partial-translation monoids `Mₖ = DyckNF k`, with one
  exponent `c` for all heights: coefficient `2^(c (k+1)^3)` (the physical product duals of
  `exists_heightData_exp_cubic`, transported to arbitrary inputs, then relabelled).

The `HasRootFamily` forms follow.  With `HasRootFamily.of_divides` and `HasRootFamily.pi`, every
divisor of a finite direct product of such monoids has a diagonal square-root family.
-/

namespace MonoidProduct.BlockTriangular

open QuantumQueryComplexity

/-- **Commutative aperiodic monoids**: coefficient `16 √|M|`. -/
theorem diagonalRootFamily_comm (M : Type) [CommMonoid M] [Fintype M] [DecidableEq M]
    [IsAperiodicMonoid M] : DiagonalRootFamily M (16 * Real.sqrt (Fintype.card M)) := by
  intro S _ _ δ n
  have hcost : 0 ≤ 16 * Real.sqrt (Fintype.card M) * Real.sqrt n := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (hasDual_const fun x y => by rw [Subsingleton.elim x y]).mono hcost
  by_cases hM : 2 ≤ Fintype.card M
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ((hasDual_prodFun_card_monoid (ι := Fin n) (σ := S) hM δ).ofEq fun x => ?_).mono ?_
    · rw [orderedProd_eq_prod_ofFn, List.prod_ofFn]
    · rw [Fintype.card_fin, mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
  · have : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact (hasDual_const fun _ _ => Subsingleton.elim _ _).mono hcost

/-- **Rees matrix monoids over the trivial group**: coefficient `2 (8 z(P) c_inf + 48)`. -/
theorem diagonalRootFamily_rees {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    [DecidableEq Λ] (P : Λ → I → Bool) :
    DiagonalRootFamily (Infix.Rees1 P)
      (2 * (8 * (Infix.numZero P : ℝ) * Infix.infixSqrtConstant + 48)) := by
  exact DiagonalRootFamily.of_self fun n => Infix.hasDual_wordProd_rees_sqrt P n

/-- **Boolean unitriangular matrices `UT_k(𝔹)`**: coefficient `8 √(k choose 2)`. -/
theorem diagonalRootFamily_but (k : ℕ) :
    DiagonalRootFamily (BUT k) (8 * Real.sqrt (k.choose 2 : ℝ)) := by
  intro S _ _ δ n
  refine (hasDual_wordProd_but (k := k) (n := n) δ).mono ?_
  rw [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right _ _) (Nat.cast_nonneg n)

/-- **Partial-translation monoids `Mₖ`**: one exponent `c` serves every height,
coefficient `2^(c (k+1)^3)`. -/
theorem exists_diagonalRootFamily_dyck :
    ∃ c : ℕ, ∀ k : ℕ, DiagonalRootFamily (DyckNF k) ((2 : ℝ) ^ (c * (k + 1) ^ 3)) := by
  obtain ⟨c₀, hc₀⟩ := FixedHeight.exists_heightData_exp_cubic
  refine ⟨c₀ + 15, fun k => ?_⟩
  obtain ⟨P⟩ := hc₀ k
  let D := P.product k le_rfl
  have hD : D.coefficient ≤ (2 : ℝ) ^ (c₀ * (k + 1) ^ 3) := P.product_bound k le_rfl
  have hD0 := D.nonneg
  refine (DiagonalRootFamily.of_self fun n =>
    FixedHeight.GeneralBoundary.product_hasDual_sqrt_of_lazyZero n _ (by positivity)
      (D.lazyZero_hasDual _)).mono ?_
  have hover : (8192 : ℝ) * (1 + 24 * (k + 1 : ℝ) ^ 2 * FixedHeight.atomicWidth k) ≤
      2 ^ (3 * k + 24) := by
    exact_mod_cast FixedHeight.GeneralTerminal.physicalProduct_overhead_le k
  have h48 : 48 * (k + 1 : ℝ) ^ 2 * FixedHeight.atomicWidth k ≤ 2 ^ (3 * k + 12) := by
    have : (2 : ℝ) ^ (3 * k + 24) = 2 ^ (3 * k + 12) * 4096 := by
      rw [show 3 * k + 24 = (3 * k + 12) + 12 by omega, pow_add]; norm_num
    nlinarith
  have hexp : (2 : ℝ) ^ (3 * k + 12) * 2 ^ (c₀ * (k + 1) ^ 3) ≤
      2 ^ ((c₀ + 15) * (k + 1) ^ 3) := by
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have he : (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 := by ring
    nlinarith
  calc 2 * ((12 * (k + 1 : ℝ) ^ 2 * FixedHeight.atomicWidth k) * (2 * D.coefficient))
      = (48 * (k + 1 : ℝ) ^ 2 * FixedHeight.atomicWidth k) * D.coefficient := by ring
    _ ≤ 2 ^ (3 * k + 12) * 2 ^ (c₀ * (k + 1) ^ 3) := mul_le_mul h48 hD hD0 (by positivity)
    _ ≤ _ := hexp

theorem hasRootFamily_comm (M : Type) [CommMonoid M] [Finite M] [IsAperiodicMonoid M] :
    HasRootFamily M := by
  classical
  have := Fintype.ofFinite M
  exact hasRootFamily_iff.mpr ⟨_, diagonalRootFamily_comm M⟩

theorem hasRootFamily_rees {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    [DecidableEq Λ] (P : Λ → I → Bool) : HasRootFamily (Infix.Rees1 P) :=
  hasRootFamily_iff.mpr ⟨_, diagonalRootFamily_rees P⟩

theorem hasRootFamily_but (k : ℕ) : HasRootFamily (BUT k) :=
  hasRootFamily_iff.mpr ⟨_, diagonalRootFamily_but k⟩

theorem hasRootFamily_dyck (k : ℕ) : HasRootFamily (DyckNF k) := by
  obtain ⟨c, hc⟩ := exists_diagonalRootFamily_dyck
  exact hasRootFamily_iff.mpr ⟨_, hc k⟩

end MonoidProduct.BlockTriangular
