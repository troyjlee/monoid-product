/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.LinkPatterns
import MonoidProduct.Jones.CrossingReconstruction
import MonoidProduct.Jones.RankQuotientFinder

/-!
# Recovering the rank layers of a Jones monoid

`square-root-products-and-optimization.tex`, Section `jt:actions-section`, for the concrete
Jones monoid `J_w = Diagram w` and its rank quotients `J_w / I_p = RankQuotient w p`, on any
physical alphabet `letter : S → Diagram w`.

* `rankLoss letter p`: the predicate `rank (x₁ ⋯ x_N) < p`.
* **`jt:recover-layer`** (`recoverLayer`): a verified product family of `J_w / I_p` and a verified
  rank-loss family at `p` give a verified product family of `J_w / I_{p-2}`, for `p ≡ w mod 2`.
  A nonzero quotient value lifts; a rank loss gives zero; otherwise the rank is exactly `p`, and the
  product is the diagram with the upper pattern of the first prefix entering `I_p` and the lower
  pattern of the latest suffix entering `I_p` (`Diagram.patternGlue_of_factors`).
* **`jt:rectangular-lift`** for `J_w` (`minRankLift`): a verified product family of the quotient
  by the minimum-rank ideal `I_{w mod 2}` gives one of `J_w` itself.  Every product in that ideal
  has the minimum rank, so the same reconstruction applies with no predicate.

Both are instances of `QuotientSearch.reconstructFamily`, with coefficients
`521 C_F + 3 C_G + 2` and `521 C_F + 2`.
-/

namespace MonoidProduct.Jones.RankLayers

open Diagram QuotientSearch RankFinder

variable {w : ℕ} {S : Type} [Fintype S] [DecidableEq S]

/-- The rank-loss predicate at `p`: the product of the word has rank below `p`. -/
noncomputable def rankLoss (letter : S → Diagram w) (p n : ℕ) (x : Fin n → S) : Bool :=
  decide ((MonoidProduct.wordProd letter x).rank < p)

omit [Fintype S] [DecidableEq S] in
/-- **The reconstruction step in a rank layer**: if the product has rank `p`, then it is the
diagram with the upper pattern of any prefix of rank at most `p` and the lower pattern of any
suffix of rank at most `p`. -/
theorem patternGlue_prefix_suffix (letter : S → Diagram w) {n : ℕ} (x : Fin n → S)
    {p b a : ℕ} (hb : b ≤ n) (ha : a ≤ n) (hx : (MonoidProduct.wordProd letter x).rank = p)
    (hA : (winProd letter x 0 b).rank ≤ p) (hB : (winProd letter x a n).rank ≤ p) :
    patternGlue (winProd letter x 0 b) (winProd letter x a n) =
      MonoidProduct.wordProd letter x := by
  have hpre : winProd letter x 0 b * winProd letter x b n = MonoidProduct.wordProd letter x :=
    rangeProd_split _ (Nat.zero_le b) hb
  have hsuf : winProd letter x 0 a * winProd letter x a n = MonoidProduct.wordProd letter x :=
    rangeProd_split _ (Nat.zero_le a) ha
  have h1 := rank_mul_le_left (winProd letter x 0 b) (winProd letter x b n)
  have h2 := rank_mul_le_right (winProd letter x 0 a) (winProd letter x a n)
  rw [hpre] at h1
  rw [hsuf] at h2
  exact patternGlue_of_factors hpre hsuf (by omega) (by omega)

variable {p p' : ℕ}

omit [Fintype S] [DecidableEq S] in
/-- In the recovered layer, a rank loss gives zero. -/
private theorem layer_zero (letter : S → Diagram w) [Fact (w % 2 ≤ p')] (hp : p' + 2 = p)
    (hpar : p % 2 = w % 2) (n : ℕ) (x : Fin n → S) (hl : rankLoss letter p n x = true) :
    rankProjection p' (MonoidProduct.wordProd letter x) = 0 := by
  rw [rankProjection_eq_zero_iff]
  have hlt : (MonoidProduct.wordProd letter x).rank < p := by
    simpa only [rankLoss, decide_eq_true_eq] using hl
  have hmod := rank_mod_two (MonoidProduct.wordProd letter x)
  omega

omit [Fintype S] [DecidableEq S] in
/-- In the recovered layer, without a rank loss, the glued patterns give the product. -/
private theorem layer_comb (letter : S → Diagram w) [Fact (w % 2 ≤ p)] [Fact (w % 2 ≤ p')]
    (n : ℕ) (x : Fin n → S) (b a : ℕ) (hb : b ≤ n) (ha : a ≤ n)
    (h0 : rankProjection p (MonoidProduct.wordProd letter x) = 0)
    (hl : rankLoss letter p n x = false)
    (hA : rankProjection p (winProd letter x 0 b) = 0)
    (hB : rankProjection p (winProd letter x a n) = 0) :
    rankProjection p' (patternGlue (winProd letter x 0 b) (winProd letter x a n)) =
      rankProjection p' (MonoidProduct.wordProd letter x) := by
  rw [rankProjection_eq_zero_iff] at h0 hA hB
  have hge : ¬(MonoidProduct.wordProd letter x).rank < p := by
    simpa only [rankLoss, decide_eq_false_iff_not] using hl
  rw [patternGlue_prefix_suffix letter x hb ha (by omega) hA hB]

/-- **`jt:recover-layer`**: the product family of `J_w / I_{p'}`, `p' = p - 2`, from that of
`J_w / I_p` and the rank-loss family at `p`. -/
noncomputable def recoverLayer (letter : S → Diagram w) {p p' : ℕ} [Fact (w % 2 ≤ p)]
    [Fact (p < w)] [Fact (w % 2 ≤ p')] [Fact (p' < w)] (hp : p' + 2 = p)
    (hpar : p % 2 = w % 2) (F : RankProductFamily (p := p) letter)
    (G : PredFamily (rankLoss letter p)) : RankProductFamily (p := p') letter :=
  ((reconstructFamily (rankProjection p) rankLift letter (rankProjection p') F G
    (fun A B => rankProjection p' (patternGlue A B)) 0
    (fun n x _ hl => layer_zero letter hp hpar n x hl)
    (fun n x b a hb ha h0 hl hA hB => layer_comb letter n x b a hb ha h0 hl hA hB)).congr
    fun _ x => map_wordProd (rankProjection p') letter x).toWordFamily

/-- The coefficient of `recoverLayer`. -/
theorem recoverLayer_coefficient (letter : S → Diagram w) {p p' : ℕ} [Fact (w % 2 ≤ p)]
    [Fact (p < w)] [Fact (w % 2 ≤ p')] [Fact (p' < w)] (hp : p' + 2 = p)
    (hpar : p % 2 = w % 2) (F : RankProductFamily (p := p) letter)
    (G : PredFamily (rankLoss letter p)) :
    (recoverLayer letter hp hpar F G).coefficient = 521 * F.coefficient + 3 * G.coefficient + 2 :=
  rfl

omit [Fintype S] [DecidableEq S] in
/-- At the minimum rank, every product in the ideal has exactly that rank, so the glued
patterns give the product. -/
private theorem minRank_comb (letter : S → Diagram w) [Fact (w % 2 ≤ p)] (hp : p = w % 2)
    (n : ℕ) (x : Fin n → S) (b a : ℕ) (hb : b ≤ n) (ha : a ≤ n)
    (h0 : rankProjection p (MonoidProduct.wordProd letter x) = 0)
    (hA : rankProjection p (winProd letter x 0 b) = 0)
    (hB : rankProjection p (winProd letter x a n) = 0) :
    patternGlue (winProd letter x 0 b) (winProd letter x a n) =
      MonoidHom.id (Diagram w) (MonoidProduct.wordProd letter x) := by
  rw [rankProjection_eq_zero_iff] at h0 hA hB
  have hmin := mod_two_le_rank (MonoidProduct.wordProd letter x)
  exact patternGlue_prefix_suffix letter x hb ha (by omega) hA hB

/-- **`jt:rectangular-lift`** for `J_w`: the product family of `J_w` from that of the quotient by
the minimum-rank ideal. -/
noncomputable def minRankLift (letter : S → Diagram w) {p : ℕ} [Fact (w % 2 ≤ p)]
    [Fact (p < w)] (hp : p = w % 2) (F : RankProductFamily (p := p) letter) :
    OutputFamily (Diagram w) fun _ x => MonoidProduct.wordProd letter x :=
  reconstructFamily (rankProjection p) rankLift letter (MonoidHom.id (Diagram w)) F
    PredFamily.never patternGlue 1 (fun _ _ _ h => absurd h Bool.false_ne_true)
    (fun n x b a hb ha h0 _ hA hB => minRank_comb letter hp n x b a hb ha h0 hA hB)

/-- The coefficient of `minRankLift`. -/
theorem minRankLift_coefficient (letter : S → Diagram w) {p : ℕ} [Fact (w % 2 ≤ p)]
    [Fact (p < w)] (hp : p = w % 2) (F : RankProductFamily (p := p) letter) :
    (minRankLift letter hp F).coefficient = 521 * F.coefficient + 2 := by
  change 521 * F.coefficient + 3 * 0 + 2 = _
  ring

end MonoidProduct.Jones.RankLayers
