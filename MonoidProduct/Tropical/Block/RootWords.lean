import MonoidProduct.Tropical.Block.RootClosure

set_option linter.style.header false

/-!
# Diagonal root families from fixed-length words

A square-root family on one fixed finite alphabet `G`, read through `ι : G → M`
(`RootFamilyOn ι A`), extends to every record alphabet and every letter map as soon as each
element of `M` is the product of a word over `G` of one common length `c`
(`DiagonalRootFamily.of_words`, coefficient `2 A √c`).  This is the arbitrary-letter step of
`jt:jones` (`square-root-products-and-optimization.tex`): each original position is expanded
into its fixed word of length `c`; a virtual position reads its original record once and
applies the fixed table, so the expanded word of length `c n` is answered with the shared
history of one product dual (`HasWeightedDual.composeShared`, a factor `2` for each virtual
read, `hasDual_ofCoord`).
-/

namespace MonoidProduct.BlockTriangular

open QuantumQueryComplexity

variable {G M : Type} [DecidableEq G] [Monoid M] [DecidableEq M] {A : ℝ}

/-- A square-root product family on the fixed alphabet `G`, read through `ι`: for every length
`m`, the products of the words over `G` have a clean dual of cost `A √m`. -/
def RootFamilyOn (ι : G → M) (A : ℝ) : Prop :=
  ∀ m : ℕ, HasDual (fun y : Fin m → G => orderedProd fun p => ι (y p)) (A * Real.sqrt m)

/-- A diagonal family restricts to every fixed alphabet. -/
theorem DiagonalRootFamily.rootFamilyOn [Finite G] (h : DiagonalRootFamily M A) (ι : G → M) :
    RootFamilyOn ι A := by
  have := Fintype.ofFinite G
  intro m
  exact h G ι m

/-- An ordinary bound is a constant-weight bound, for an arbitrary (possibly infinite) letter
alphabet. -/
private theorem hasWeightedDual_const {ι σ O : Type} [Fintype ι] [DecidableEq σ]
    [DecidableEq O] {f : (ι → σ) → O} {c c₀ : ℝ} (hc₀ : 0 ≤ c₀) (h : HasDual f c) :
    HasWeightedDual f (fun _ => c₀) (c₀ * c) := by
  obtain ⟨K, hK, P, hP⟩ := h
  refine ⟨K, hK, P, fun x => ?_, fun x => ?_⟩
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hP.1 x) hc₀
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hP.2 x) hc₀

/-- **Fixed-length words**: coefficient `2 A √c`. -/
theorem DiagonalRootFamily.of_words (ι : G → M) (c : ℕ) (w : M → Fin c → G)
    (hw : ∀ m, (List.ofFn fun j => ι (w m j)).prod = m) (h : RootFamilyOn ι A) :
    DiagonalRootFamily M (2 * A * Real.sqrt c) := by
  intro S _ _ δ n
  have hout := hasWeightedDual_const (zero_le_two (α := ℝ)) (h (n * c))
  have hc := HasWeightedDual.composeShared
    (g := fun (p : Fin (n * c)) (x : Fin n → S) => w (δ (x p.divNat)) p.modNat) hout
    (fun _ => zero_le_two) fun p => hasDual_ofCoord p.divNat fun s => w (δ s) p.modNat
  have hcost : 2 * (A * Real.sqrt (n * c : ℕ)) = 2 * A * Real.sqrt c * Real.sqrt n := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
    ring
  rw [← hcost]
  refine hc.ofEq fun x => ?_
  rw [sharedFun_apply, orderedProd_eq_prod_ofFn, orderedProd_eq_prod_ofFn, List.ofFn_mul,
    List.prod_flatten, List.map_ofFn]
  refine congrArg List.prod (List.ofFn_inj.2 (funext fun i => ?_))
  rw [Function.comp_apply, ← hw (δ (x i))]
  refine congrArg List.prod (List.ofFn_inj.2 (funext fun j => ?_))
  have hc0 : 0 < c := Nat.zero_lt_of_lt j.isLt
  have hq : (i.val * c + j.val) / c = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc0, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hr : (i.val * c + j.val) % c = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  dsimp only
  congr 4
  · exact Fin.ext (by rw [Fin.coe_divNat]; exact hq)
  · exact Fin.ext (by rw [Fin.coe_modNat]; exact hr)

/-- The `HasRootFamily` form. -/
theorem HasRootFamily.of_words (ι : G → M) (c : ℕ) (w : M → Fin c → G)
    (hw : ∀ m, (List.ofFn fun j => ι (w m j)).prod = m) (h : ∃ A, RootFamilyOn ι A) :
    HasRootFamily M := by
  obtain ⟨A, hA⟩ := h
  exact hasRootFamily_iff.2 ⟨_, DiagonalRootFamily.of_words ι c w hw hA⟩

end MonoidProduct.BlockTriangular
