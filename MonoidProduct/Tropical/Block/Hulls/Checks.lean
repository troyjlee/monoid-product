import MonoidProduct.Tropical.Block.Hulls.Nonregular
import MonoidProduct.Tropical.Block.Hulls.Sources

set_option linter.style.header false

/-!
# Regression checks for diagonal hulls, hull access and macroletters

* `leaf_isHull`: a single position whose diagonal tuple lies in the class is a hull (saturated
  leaves are allowed).
* `macroPart_single`: when no hull lies left of `q` (so `q` is the only hull when it is the last
  one), the macroletter partition has the single atom `[0, 2^(D+1))`, whose macroletter is the
  whole padded word.
* `last_source`: the atom ending at the host's right end carries the word from the end of the
  last hull before `q` (or from position `0`) to `2^D`; it contains `q` and the final tail.
* `macroWord_prod_eq`: the macroletters multiply to the whole word when the tree covers it.
* `exists_classFamily_of_nonregular`, `nonregular_window`: for a nonregular class, one
  coefficient depending only on `A` and `C`, and its window form.
-/

namespace MonoidProduct.BlockTriangular.Hulls.Checks

open Finset MonoidProduct.HiddenAtoms MonoidProduct.HiddenAtoms.Partition
open MonoidProduct.Tropical.ExactHistory

variable {cfg : BlockConfig} {S X : Type} {n D : ℕ} {a : cfg.Diag}
  {letter : S → BlockLetter cfg} {read : X → Fin n → S} {x : X} {q : DyadicNode D}

/-- **Saturated leaves are hulls.** -/
theorem leaf_isHull {u : DyadicNode D} (h0 : u.height = 0)
    (hu : twoIdeal (dprod letter read x u.lo u.hi) = twoIdeal a) :
    IsHull a letter read x u := by
  exact (isHull_leaf_iff h0).2 hu.subset

/-- **A single hull**: one atom carrying the whole padded word. -/
theorem macroPart_single (h : preHulls a letter read q x = ∅) :
    (macroPart a letter read q).locate x 0 = (0, 2 ^ (D + 1), wprod letter read x 0 (2 ^ D)) := by
  have hbd : ∀ b ∈ (macroBase a letter read q).bd x, b = 0 ∨ b = 2 ^ (D + 1) := by
    intro b hb
    rcases (mem_mbd (a := a) (letter := letter) (read := read) (q := q) (x := x)).1 hb with
      h1 | h1 | ⟨v, hv, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
    · simp [h] at hv
  have hstop : (macroBase a letter read q).stop x 0 = 2 ^ (D + 1) := by
    refine stop_eq_of (A := macroBase a letter read q) ((macroBase a letter read q).hi_mem x)
      (Nat.two_pow_pos _) fun b hb hb' => ?_
    rcases hbd b hb with rfl | rfl
    · omega
    · exact le_rfl
  have hstart : (macroPart a letter read q).start x 0 = 0 :=
    start_of_mem (A := macroPart a letter read q) ((macroPart a letter read q).lo_mem x)
  unfold locate
  rw [hstart, macroPart_stop, hstop, macroPart_pay]
  unfold source
  rw [hstop, srcEnd_zero, srcEnd_top]

/-- **The last atom** carries `q` and the final tail. -/
theorem last_source {s : ℕ} (hs : s ∈ (macroPart a letter read q).starts x)
    (hlast : (macroPart a letter read q).stop x s = 2 ^ (D + 1)) :
    source a letter read q x s = wprod letter read x (srcEnd a letter read q x s) (2 ^ D) ∧
      srcEnd a letter read q x s ≤ q.lo := by
  have hlast' : (macroBase a letter read q).stop x s = 2 ^ (D + 1) := hlast
  refine ⟨by unfold source; rw [hlast', srcEnd_top], ?_⟩
  obtain ⟨hsb, hslt⟩ := mem_starts.1 hs
  rcases (mem_mbd (a := a) (letter := letter) (read := read) (q := q) (x := x)).1 hsb with
    rfl | rfl | ⟨v, hv, rfl⟩
  · rw [srcEnd_zero]
    exact Nat.zero_le _
  · exact absurd hslt (lt_irrefl _)
  · rw [srcEnd_dmid hv]
    exact (mem_preHulls.1 hv).2

/-- The macroletters multiply to the whole word. -/
theorem macroWord_prod_eq (hD : n ≤ 2 ^ D) :
    (macroWord a letter read q x).prod = wprod letter read x 0 n := by
  rw [macroWord_prod, wprod_clip 0 (2 ^ D), Nat.zero_min, min_eq_right hD]

/-- **One coefficient for a nonregular class**, depending only on `A` and `C`. -/
theorem exists_classFamily_of_nonregular {A C : ℝ} (hA : DiagonalRootFamily cfg.Diag A)
    (hC : 0 ≤ C) (hF : AboveFamily cfg a C) (hreg : ¬ IsRegularClass a) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ClassFamily cfg a C' := by
  exact ⟨nonregConst A C, nonregConst_nonneg hA.nonneg hC,
    classFamily_of_nonregular hA hC hF hreg⟩

/-- **Nonregular classes on windows.** -/
theorem nonregular_window [Finite S] [DecidableEq S] [Fintype X] {A C : ℝ}
    (hA : DiagonalRootFamily cfg.Diag A) (hC : 0 ≤ C) (hF : AboveFamily cfg a C)
    (hreg : ¬ IsRegularClass a) (lo hi : ℕ)
    (hw : ∀ x, twoIdeal (dprod letter read x lo hi) = twoIdeal a) :
    HasProfile read (fun x => wprod letter read x lo hi)
      (fun _ => nonregConst A C * Real.sqrt ((hi - lo : ℕ) : ℝ)) := by
  exact (classFamily_of_nonregular hA hC hF hreg).window (nonregConst_nonneg hA.nonneg hC)
    letter read lo hi hw

end MonoidProduct.BlockTriangular.Hulls.Checks
