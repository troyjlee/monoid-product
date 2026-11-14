import MonoidProduct.Tropical.Block.Selection
import MonoidProduct.Tropical.Block.StreamReduction
import MonoidProduct.Tropical.Block.Hulls.Sources
import MonoidProduct.Tropical.HiddenAtoms.InflateProduct

set_option linter.style.header false

/-!
# The stream objectives on the hidden macroletters

The semantic bridge between the finite local stream reduction (`alg:stream-reduction`, stated
on a visible word) and the hidden macroletter partition of `alg:atom-access` of
`square-root-products-and-optimization.tex`.

* `macroZ a letter read q x`: the macroletters of `x`, in order, as an indexed word.
  `blockProd_macroZ`: they multiply to the weighted product of the whole word;
  `class_macroZ`, `class_blockProd_macroZ`: on the promise, every macroletter and their product
  lie in the class, which are the hypotheses of the stream reduction.
* `firstLabel_macroZ`, `lastLabel_macroZ`: the prepared first and last diagonal labels are the
  diagonal tuples of the macroletters containing the two extreme ticks, so the containing
  locator prepares them.
* `window_eq_idxWindow`: the windows of radius `k` of the stream reduction are the generic
  windows of `AtomIndex.lean`.
* `patLetter`: the letters of a pattern on the window-inflated macroletters, the selection
  matrices of its streams; `topEntry_product_inflate`: the top entry of their hidden product is
  the pattern's ordered objective on the macroletters.  One mass inflation of radius `k`, whose
  derived record is the whole window, serves every entry and every pattern.
* `wprod_eq_of_patterns`: the diagonal tuple of the word and the objectives of all patterns of
  all entries determine the weighted product of the word.
-/

namespace MonoidProduct.BlockTriangular.Hulls

open Finset MonoidProduct.HiddenAtoms MonoidProduct.HiddenAtoms.Partition
open MonoidProduct.HiddenAtoms.Unitriangular

variable {cfg : BlockConfig} {S X : Type} {n D : ℕ} {a : cfg.Diag}
  {letter : S → BlockLetter cfg} {read : X → Fin n → S} {q : DyadicNode D} {x : X}

/-- The windows of radius `k` of the stream reduction are the generic windows. -/
theorem window_eq_idxWindow {m : ℕ} (Z : Fin m → BlockLetter cfg) (j : ℕ) :
    window Z j = idxWindow Z cfg.k j := by
  funext o
  unfold window letterAt idxWindow
  split_ifs with h1 h2 h2
  · congr 2
    ext
    simp only
    omega
  · exfalso
    omega
  · exfalso
    omega
  · rfl

/-- **The macroletters of an input**, in order, as an indexed word. -/
noncomputable abbrev macroZ (a : cfg.Diag) (letter : S → BlockLetter cfg) (read : X → Fin n → S)
    (q : DyadicNode D) (x : X) :
    Fin (hostList (macroPart a letter read q) x).length → BlockLetter cfg :=
  payWord (macroPart a letter read q) x

/-- The host of the macroletter partition is nonempty, so it has an atom. -/
private theorem ms_length_pos : 0 < (hostList (macroPart a letter read q) x).length :=
  hostList_length_pos (by change 0 < 2 ^ (D + 1); positivity)

/-- **The macroletters multiply to the whole word.** -/
theorem blockProd_macroZ (hD : n ≤ 2 ^ D) :
    blockProd (macroZ a letter read q x) = wprod letter read x 0 n := by
  rw [blockProd, macroZ, ofFn_payWord]
  change (macroWord a letter read q x).prod = _
  rw [macroWord_prod, wprod_clip 0 (2 ^ D), Nat.zero_min, min_eq_right hD]

/-- On the promise, every macroletter lies in the class. -/
theorem class_macroZ (hx : InClass a letter read x) (hq : IsLastHull a letter read x q)
    (i : Fin (hostList (macroPart a letter read q) x).length) :
    twoIdeal (BlockLetter.diagHom (macroZ a letter read q x i)) = twoIdeal a :=
  class_source hx hq (mem_hostList.1 (List.getElem_mem i.2))

/-- On the promise, the product of the macroletters lies in the class. -/
theorem class_blockProd_macroZ (hD : n ≤ 2 ^ D) (hx : InClass a letter read x) :
    twoIdeal (BlockLetter.diagHom (blockProd (macroZ a letter read q x))) = twoIdeal a := by
  rw [blockProd_macroZ hD, diagHom_wprod]
  exact hx

/-- **The prepared first label** is the diagonal tuple of the macroletter containing tick `0`. -/
theorem firstLabel_macroZ :
    firstLabel (macroZ a letter read q x) =
      BlockLetter.diagHom ((macroPart a letter read q).locate x 0).2.2 := by
  have hlen := ms_length_pos (a := a) (letter := letter) (read := read) (q := q) (x := x)
  rw [firstLabel, padAt_of_lt _ hlen]
  exact congrArg _ (locate_lo_payload hlen).symm

/-- **The prepared last label** is the diagonal tuple of the macroletter containing the last
tick. -/
theorem lastLabel_macroZ :
    lastLabel (macroZ a letter read q x) =
      BlockLetter.diagHom ((macroPart a letter read q).locate x (2 ^ (D + 1) - 1)).2.2 := by
  have hlen := ms_length_pos (a := a) (letter := letter) (read := read) (q := q) (x := x)
  rw [lastLabel, padAt_of_lt _ (by omega)]
  exact congrArg _ (locate_last_payload hlen).symm

/-- **The letters of a pattern** on a window: the selection matrix of the values of its cluster
streams there. -/
noncomputable def patLetter (a : cfg.Diag) (s t : Fin cfg.d) (p : Pattern cfg)
    (first last : cfg.Diag) (W : Fin (2 * cfg.k + 1) → Option (BlockLetter cfg)) :
    TMat ((p.nc : ℕ) + 1) :=
  selMat fun r => stream a s t p r first last W

theorem isUtri_patLetter (a : cfg.Diag) (s t : Fin cfg.d) (p : Pattern cfg)
    (first last : cfg.Diag) (W : Fin (2 * cfg.k + 1) → Option (BlockLetter cfg)) :
    IsUtri (patLetter a s t p first last W) :=
  isUtri_selMat _

/-- **The objective of a pattern is a hidden unitriangular top entry**: on the window-inflated
macroletters, with the prepared labels of the input, the top entry of the hidden product of the
pattern's letters is the pattern's ordered objective on the macroletters. -/
theorem topEntry_product_inflate {u v : ℕ} (huv : u ≤ v) (s t : Fin cfg.d) (p : Pattern cfg)
    (first last : cfg.Diag) (z : (macroPart a letter read q).RootFiber cfg.k u v)
    (hf : firstLabel (macroZ a letter read q z.1) = first)
    (hl : lastLabel (macroZ a letter read q z.1) = last) :
    topEntry (product ((macroPart a letter read q).inflate cfg.k payWin u v huv)
        (fun w => patLetter a s t p first last w.2.2) z) =
      patternObjective a s t p (macroZ a letter read q z.1) := by
  rw [product_inflate_payWin huv (patLetter a s t p first last) z]
  unfold patLetter
  rw [topEntry_lprod_selMat, patternObjective, hf, hl]
  congr 1
  funext r j
  rw [window_eq_idxWindow]

/-- **The objectives determine the product**: on two inputs of the promise with the same last
hull, the same diagonal tuple and the same objectives of all patterns of all entries, the
weighted products of the words agree. -/
theorem wprod_eq_of_patterns (hD : n ≤ 2 ^ D) {x y : X}
    (hx : InClass a letter read x) (hqx : IsLastHull a letter read x q)
    (hy : InClass a letter read y) (hqy : IsLastHull a letter read y q)
    (hd : dprod letter read x 0 n = dprod letter read y 0 n)
    (hp : ∀ (s t : Fin cfg.d) (p : Pattern cfg),
      patternObjective a s t p (macroZ a letter read q x) =
        patternObjective a s t p (macroZ a letter read q y)) :
    wprod letter read x 0 n = wprod letter read y 0 n := by
  apply BlockLetter.ext
  rw [← blockProd_macroZ (a := a) (q := q) hD, ← blockProd_macroZ (a := a) (q := q) hD,
    blockProd_mat, blockProd_mat]
  funext s t
  rw [wordMat_entry_cases a (macroZ a letter read q x) (class_macroZ hx hqx)
      (class_blockProd_macroZ hD hx) s t,
    wordMat_entry_cases a (macroZ a letter read q y) (class_macroZ hy hqy)
      (class_blockProd_macroZ hD hy) s t]
  have hdiag : BlockLetter.diagHom (blockProd (macroZ a letter read q x)) =
      BlockLetter.diagHom (blockProd (macroZ a letter read q y)) := by
    rw [blockProd_macroZ hD, blockProd_macroZ hD, diagHom_wprod, diagHom_wprod, hd]
  simp only [hdiag, hp]

end MonoidProduct.BlockTriangular.Hulls
