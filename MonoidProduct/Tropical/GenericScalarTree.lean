import MonoidProduct.Stock.OptimizationTree
import MonoidProduct.Tropical.GenericScalarAlphabet

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 65536

/-! # Exact arbitrary-width scalar optimization on the public recursion tree

The finite cyclic base-256 tree uses the unchanged original full-record oracle.
The successor identity is proved by exact contiguous block regrouping, including
nodes whose physical addresses repeat. No scalar optimizer is assumed.
-/
namespace MonoidProduct.Tropical.GenericScalar
open MonoidProduct.Stock.Optimization

variable {k L : ℕ} [NeZero L] {S : Type} [Fintype S] [DecidableEq S]

/-- Actual full top of the ordered word at a public cyclic subtree. -/
noncomputable def treeTop (letter : S → TMat (k + 3)) (d : ℕ) (node : Fin L)
    (x : Fin L → S) : Trop :=
  linProd letter (256 ^ d) (fun i => x (stockIndex d node i)) 0 (Fin.last (k + 2))

/-- Actual crossing scalar for the 256 public children of a subtree. -/
noncomputable def treeCross (letter : S → TMat (k + 3)) (d : ℕ) (node : Fin L)
    (x : Fin L → S) : Trop :=
  crossingValue letter (fun a => stockIndex d (stockChild node a)) x

/-- A pure arbitrary-width single letter cannot reach the full top. -/
theorem treeTop_zero {letter : S → TMat (k + 3)} (hL : ∀ a, IsPure (letter a))
    (node : Fin L) (x : Fin L → S) : treeTop letter 0 node x = ⊥ := by
  change tmul (tone (k + 3)) (letter (x (stockIndex 0 node 0))) 0 (Fin.last (k + 2)) = ⊥
  rw [tone_tmul]
  exact (hL _).skip 0 (Fin.last (k + 2)) (by simp)

private theorem linProd_cast (letter : S → TMat (k + 3)) {n m : ℕ}
    (h : n = m) (x : Fin m → S) :
    linProd letter n (fun i => x (i.cast h)) = linProd letter m x := by
  subst m
  rfl

/-- Multiplication of the 256 actual child matrices is the actual parent
matrix, with every original physical address preserved. -/
theorem tree_product_children (letter : S → TMat (k + 3)) (d : ℕ) (node : Fin L)
    (x : Fin L → S) :
    linProd (fun a : Fin 256 => linProd letter (256 ^ d)
      (fun i => x (stockIndex d (stockChild node a) i))) 256 id =
      linProd letter (256 ^ (d + 1)) (fun i => x (stockIndex (d + 1) node i)) := by
  let w : Fin (256 * 256 ^ d) → S :=
    fun i => x (stockIndex (d + 1) node (i.cast (pow_succ' 256 d).symm))
  have hb (a : Fin 256) : PureOptimizationSplit.equalBlock letter w (256 ^ d) a.val =
      linProd letter (256 ^ d) (fun i => x (stockIndex d (stockChild node a) i)) := by
    have ha : a.val * 256 ^ d + 256 ^ d ≤ 256 * 256 ^ d := by
      have hh := Nat.mul_le_mul_right (256 ^ d) (Nat.succ_le_of_lt a.isLt)
      simpa only [Nat.succ_mul] using hh
    unfold PureOptimizationSplit.equalBlock
    rw [dite_eq_left ha]
    congr 1
    funext i
    change x (stockIndex (d + 1) node _) = _
    rw [← stockIndex_child]
    congr 2
    apply Fin.ext
    change a.val * 256 ^ d + i.val = i.val + 256 ^ d * a.val
    ring
  calc
    _ = linProd (fun a : Fin 256 => PureOptimizationSplit.equalBlock letter w
        (256 ^ d) a.val) 256 id := by congr 1; funext a; exact (hb a).symm
    _ = linProd letter (256 * 256 ^ d) w :=
      PureOptimizationSplit.equalBlock_whole letter 256 (256 ^ d) w
    _ = _ := linProd_cast letter (pow_succ' 256 d).symm
      (fun i => x (stockIndex (d + 1) node i))

/-- Exact scalar optimization decomposition at every public subtree. -/
theorem treeTop_succ {letter : S → TMat (k + 3)} (hL : ∀ a, IsPure (letter a))
    (d : ℕ) (node : Fin L) (x : Fin L → S) :
    treeTop letter (d + 1) node x = treeCross letter d node x ⊔
      Finset.univ.sup (fun a : Fin 256 => treeTop letter d (stockChild node a) x) := by
  exact (congrArg (fun M : TMat (k + 3) => M 0 (Fin.last (k + 2)))
    (tree_product_children letter d node x)).symm.trans
      (child_product_top_eq hL (fun a => stockIndex d (stockChild node a)) x)

/-- At a complete tree root the scalar is the original word's full top. -/
theorem treeTop_root (letter : S → TMat (k + 3)) (D : ℕ) (x : Fin (256 ^ D) → S) :
    treeTop letter D 0 x = linProd letter (256 ^ D) x 0 (Fin.last (k + 2)) := by
  simp only [treeTop, stockIndex_root]

end MonoidProduct.Tropical.GenericScalar
