import MonoidProduct.Tropical.Block.RootQuery
import MonoidProduct.Tropical.Block.StreamChecks

set_option linter.style.header false

/-!
# Regression checks for the conditional block theorem

* `idxWindow_first_left`, `idxWindow_center`: the window around the first atom reads the
  sentinel at every negative offset, and its centre is the atom itself.
* `topEntry_selMat_single`: one letter and one stream: the top entry is the stream's value.
* `topEntry_selMat_short`: more streams than letters: the top entry is `-∞`, the empty maximum.
* `stepConst_formula`: the coefficient of a class step, displayed:
  `3 · 10^9 (k + 1)^2 (1 + d² |patterns| utriConst k) (1 + A + C)`; it depends on the
  configuration, `A` and `C` only.
* `classFamily_top`: the class of the identity has no class strictly above it, so its routine
  needs no higher-class family.
* `hasProfile_product_empty`: the empty word costs nothing.
* `qQuery_two_alphabets`: two different finite record alphabets get the same coefficient.
* `productSqrtBound_width_three`: scalar diagonal blocks of width three (colored inversion is
  the width-three case), unconditionally.
-/

namespace MonoidProduct.BlockTriangular.TheoremChecks

open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory Hulls
open MonoidProduct.HiddenAtoms.Unitriangular

variable {cfg : BlockConfig}

/-- **The first atom's window** reads the sentinel at every negative offset. -/
theorem idxWindow_first_left {P : Type} {m : ℕ} (Z : Fin m → P) (h : ℕ) (r : Fin (2 * h + 1))
    (hr : (r : ℕ) < h) : idxWindow Z h 0 r = none := by
  unfold idxWindow
  rw [dite_eq_right (by omega)]

/-- **The centre of a window** is the indexed entry itself. -/
theorem idxWindow_center {P : Type} {m : ℕ} (Z : Fin m → P) (h : ℕ) (j : Fin m) :
    idxWindow Z h j ⟨h, by omega⟩ = some (Z j) := by
  simp [idxWindow]

/-- **One letter, one stream**: the top entry is the stream's value at that letter. -/
theorem topEntry_selMat_single (g : Fin 1 → Fin 1 → Trop) :
    topEntry (lprod (List.ofFn fun j : Fin 1 => selMat fun r => g r j)) = g 0 0 := by
  rw [topEntry_lprod_selMat]
  refine le_antisymm (orderedObjective_le fun j _ => ?_) ?_
  · rw [Fin.sum_univ_one, Subsingleton.elim (j 0) 0]
  · have := le_orderedObjective g (j := fun _ => 0) (fun a b hab => absurd hab (by
      rw [Subsingleton.elim a b]; exact lt_irrefl b))
    simpa using this

/-- **More streams than letters**: the top entry is `-∞`. -/
theorem topEntry_selMat_short {t m : ℕ} (g : Fin t → Fin m → Trop) (h : m < t) :
    topEntry (lprod (List.ofFn fun j : Fin m => selMat fun r => g r j)) = ⊥ := by
  rw [topEntry_lprod_selMat, StreamChecks.orderedObjective_eq_bot_of_lt g h]

/-- **The coefficient of a class step**, displayed. -/
theorem stepConst_formula (A C : ℝ) :
    stepConst cfg A C = 3 * 10 ^ 9 * ((cfg.k : ℝ) + 1) ^ 2 *
      (1 + (cfg.d : ℝ) ^ 2 * (Fintype.card (Pattern cfg) : ℝ) * utriConst cfg.k) *
        (1 + A + C) := by
  simp only [stepConst_eq, stepFactor, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

/-- **The top class** (the class of the identity) has no class strictly above it. -/
theorem classFamily_top {A : ℝ} (hA : DiagonalRootFamily cfg.Diag A) :
    ClassFamily cfg 1 (stepConst cfg A 0) := by
  have h1 : twoIdeal (1 : cfg.Diag) = Finset.univ :=
    Finset.eq_univ_of_forall fun w => mem_twoIdeal.2 ⟨w, 1, by simp⟩
  refine classFamily_step hA le_rfl fun b hb => absurd hb ?_
  rw [h1]
  exact not_ssubset_of_subset (Finset.subset_univ _)

/-- **The empty word costs nothing.** -/
theorem hasProfile_product_empty {A : ℝ} (hA : DiagonalRootFamily cfg.Diag A) {S X : Type}
    [Finite S] [DecidableEq S] [Fintype X] (letter : S → BlockLetter cfg)
    (read : X → Fin 0 → S) :
    HasProfile read (fun x => wprod letter read x 0 0) (fun _ => 0) := by
  simpa using hasProfile_product_of_diagonalRoot hA letter read

/-- **Two alphabets, one coefficient**: the bound for records `Bool` and for records `Fin 7`,
with any letter maps, is the same `rootQueryConst cfg A · √n`. -/
theorem qQuery_two_alphabets {A : ℝ} (hA : DiagonalRootFamily cfg.Diag A)
    (letter₁ : Bool → BlockLetter cfg) (letter₂ : Fin 7 → BlockLetter cfg) (n : ℕ) :
    (qQueryOn (id : (Fin n → Bool) → Fin n → Bool) (fun x => fullProd letter₁ x) (1 / 3) : ℝ) ≤
        rootQueryConst cfg A * Real.sqrt n ∧
      (qQueryOn (id : (Fin n → Fin 7) → Fin n → Fin 7) (fun x => fullProd letter₂ x) (1 / 3) :
        ℝ) ≤ rootQueryConst cfg A * Real.sqrt n :=
  ⟨product_qQuery_sqrt_of_diagonalRoot hA Bool letter₁ n,
    product_qQuery_sqrt_of_diagonalRoot hA (Fin 7) letter₂ n⟩

/-- **Width three, unconditionally**: scalar diagonal blocks of width three. -/
theorem productSqrtBound_width_three : ProductSqrtBound (scalarConfig 3 (by norm_num)) :=
  productSqrtBound_scalar 3 _

end MonoidProduct.BlockTriangular.TheoremChecks
