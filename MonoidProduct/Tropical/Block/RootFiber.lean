import MonoidProduct.Tropical.Block.MacroStreams
import MonoidProduct.Tropical.Block.Hulls.Access
import MonoidProduct.Tropical.HiddenAtoms.Inflation
import MonoidProduct.Tropical.HiddenAtoms.Utri.WidthStep

set_option linter.style.header false

/-!
# The paid stream objectives on one root fiber

The innermost layer of the class step of `main:block-product` of
`square-root-products-and-optimization.tex`.  Fix a promise in the class whose last hull is `q`
and whose prepared first and last diagonal labels are fixed.  The macroletters carry the strong
interface (`alg:atom-access`); one mass inflation of radius `k` (`mass:inflation`) makes every
stream of `alg:stream-reduction` a function of one derived payload, the window of radius `k`;
on each fiber of the inflated root context, `hid:unitriangular` computes the objective of every
pattern of every entry as the top entry of a hidden product of selection matrices.  With the
diagonal tuple of the word, these objectives determine the full weighted product
(`wprod_eq_of_patterns`), which is computed with one final output mask.

* `ObjIdx cfg`: the objectives, one for each entry and pattern; their number depends only on the
  configuration.
* `blockCoef cfg A C`: the coefficient of the layers of the class step,
  `10^8 (k + 1)^2 (1 + |ObjIdx| · utriConst k) (1 + A + C)`.
* `hasProfile_rootFiber`: the full weighted product on a root fiber of the inflated
  macroletters, with profile `blockCoef · √(2^(D+1))` at every input.
-/

namespace MonoidProduct.BlockTriangular.Hulls

open Finset MonoidProduct.HiddenAtoms MonoidProduct.HiddenAtoms.Partition
open MonoidProduct.HiddenAtoms.Unitriangular MonoidProduct.Tropical.ExactHistory

/-- **The objectives** of the class step: one for each entry `(s, t)` and pattern `p`. -/
abbrev ObjIdx (cfg : BlockConfig) : Type := Fin cfg.d × Fin cfg.d × Pattern cfg

/-- **The coefficient of the layers of one class step**: linear in `1 + A + C`, with a factor
depending only on the configuration, through `k`, the number of objectives and the hidden
unitriangular coefficient `utriConst k`. -/
noncomputable def blockCoef (cfg : BlockConfig) (A C : ℝ) : ℝ :=
  10 ^ 8 * ((cfg.k : ℝ) + 1) ^ 2 * (1 + (Fintype.card (ObjIdx cfg) : ℝ) * utriConst cfg.k) *
    (1 + A + C)

theorem blockCoef_nonneg (cfg : BlockConfig) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    0 ≤ blockCoef cfg A C := by
  unfold blockCoef
  have := utriConst_nonneg cfg.k
  positivity

/-- The hidden unitriangular coefficient is monotone in the width. -/
private theorem rf_utriConst_mono {j k : ℕ} (h : j ≤ k) : utriConst j ≤ utriConst k := by
  unfold utriConst
  have h1 : (2 : ℝ) ^ (j + 1) ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : ∑ r ∈ range (j + 1), pureConst r ≤ ∑ r ∈ range (k + 1), pureConst r :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
      fun r _ _ => pureConst_nonneg r
  have h3 : 0 ≤ ∑ r ∈ range (j + 1), pureConst r := sum_nonneg fun r _ => pureConst_nonneg r
  exact mul_le_mul h1 h2 h3 (by positivity)

/-- The final arithmetic of the root fiber: the diagonal tuple and `N` objectives, each the top
entry of a hidden unitriangular product on the inflated macroletters, then one output mask. -/
private theorem rf_arith {k N : ℕ} {A C U sL sn sw : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hU : 0 ≤ U) (hsL : 0 ≤ sL) (hsn : sn ≤ sL) (hsw : sw ≤ (2 * k + 1) * sL) {l : List ℝ}
    (hlen : l.length = N)
    (hl : ∀ t ∈ l, t ≤ 2 * (U * (1 + 1 / 16) * (16 * ((24 * k + 20) * scanConst A C)) * sw)) :
    2 * (A * sn + l.sum) ≤
      10 ^ 8 * ((k : ℝ) + 1) ^ 2 * (1 + (N : ℝ) * U) * (1 + A + C) * sL := by
  have hs : 0 ≤ 1 + A + C := by linarith
  have key : (24 * (k : ℝ) + 20) * (2 * k + 1) ≤ 48 * ((k : ℝ) + 1) ^ 2 := by nlinarith
  have hT : 2 * (U * (1 + 1 / 16) * (16 * ((24 * k + 20) * scanConst A C)) * sw) ≤
      340000 * 48 * ((k : ℝ) + 1) ^ 2 * U * (1 + A + C) * sL := by
    unfold scanConst
    calc _ = 340000 * U * (1 + A + C) * (24 * k + 20) * sw := by ring
      _ ≤ 340000 * U * (1 + A + C) * (24 * k + 20) * ((2 * k + 1) * sL) := by gcongr
      _ = 340000 * U * (1 + A + C) * sL * ((24 * k + 20) * (2 * k + 1)) := by ring
      _ ≤ 340000 * U * (1 + A + C) * sL * (48 * ((k : ℝ) + 1) ^ 2) := by gcongr
      _ = _ := by ring
  have hsum : l.sum ≤ N * (340000 * 48 * ((k : ℝ) + 1) ^ 2 * U * (1 + A + C) * sL) := by
    have := List.sum_le_length_nsmul l _ fun t ht => (hl t ht).trans hT
    rwa [hlen, nsmul_eq_mul] at this
  have hAs : A * sn ≤ (1 + A + C) * sL :=
    (mul_le_mul_of_nonneg_left hsn hA).trans (mul_le_mul_of_nonneg_right (by linarith) hsL)
  have hK : 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  have hX : 0 ≤ (1 + A + C) * sL := by positivity
  have hY : 0 ≤ (N : ℝ) * U := by positivity
  have hXY : 0 ≤ ((k : ℝ) + 1) ^ 2 * ((N : ℝ) * U) * ((1 + A + C) * sL) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hK hX]

variable {cfg : BlockConfig} {S X : Type} {n D : ℕ} {a : cfg.Diag}
  {letter : S → BlockLetter cfg} {read : X → Fin n → S} {q : DyadicNode D}

/-- **The full product on a root fiber of the inflated macroletters**: on a promise in the class
with last hull `q` and fixed prepared labels, the inputs of each inflated root context compute
the weighted product of the word with profile `blockCoef · √(2^(D+1))`. -/
theorem hasProfile_rootFiber [Finite S] [DecidableEq S] [Fintype X] {A C : ℝ}
    (hA : DiagonalRootFamily cfg.Diag A) (hC : 0 ≤ C) (hF : AboveFamily cfg a C)
    (hD : n ≤ 2 ^ D) (hx : ∀ x, InClass a letter read x) (hq : ∀ x, IsLastHull a letter read x q)
    {first last : cfg.Diag}
    (hf : ∀ x, BlockLetter.diagHom ((macroPart a letter read q).locate x 0).2.2 = first)
    (hl : ∀ x, BlockLetter.diagHom
      ((macroPart a letter read q).locate x (2 ^ (D + 1) - 1)).2.2 = last)
    (u v : ℕ) :
    HasProfile (fun z : (macroPart a letter read q).RootFiber cfg.k u v => read z.1)
      (fun z => wprod letter read z.1 0 n)
      (fun _ => blockCoef cfg A C * Real.sqrt ((2 ^ (D + 1) : ℕ) : ℝ)) := by
  classical
  by_cases huv : u ≤ v
  swap
  · have hz : ∀ z : (macroPart a letter read q).RootFiber cfg.k u v, False := fun z => huv (by
      have h1 := (Prod.mk.inj z.2).1
      have h2 := (Prod.mk.inj z.2).2
      have := inflY_mono (A := macroPart a letter read q) (x := z.1) cfg.k
        (macroPart a letter read q).lo_le_hi
      simp only [rootCtx] at h1 h2
      omega)
    exact (HasProfile.const _ _ fun z => (hz z).elim).mono fun z => (hz z).elim
  have hκ : 0 ≤ scanConst A C := scanConst_nonneg hA.nonneg hC
  have hsc := hasScanner_macroPart hA hC hF hx hq
  have hS₂ := inflate_hasStrongInterface hsc hκ cfg.k payWin u v huv
  have hc₂ : (0 : ℝ) ≤ 16 * ((24 * (cfg.k : ℝ) + 20) * scanConst A C) := by positivity
  let G : ObjIdx cfg → (macroPart a letter read q).RootFiber cfg.k u v → Trop := fun e z =>
    topEntry (product ((macroPart a letter read q).inflate cfg.k payWin u v huv)
      (fun w => patLetter a e.1 e.2.1 e.2.2 first last w.2.2) z)
  let d : ObjIdx cfg → (macroPart a letter read q).RootFiber cfg.k u v → ℝ := fun e _ =>
    2 * (utriConst ((e.2.2.nc : ℕ) + 1) * (1 + 1 / 16) *
      (16 * ((24 * (cfg.k : ℝ) + 20) * scanConst A C)) * Real.sqrt ((v - u : ℕ) : ℝ))
  have hG : ∀ e ∈ (univ : Finset (ObjIdx cfg)).toList,
      HasProfile (fun z : (macroPart a letter read q).RootFiber cfg.k u v => read z.1)
        (G e) (d e) := by
    intro e _
    have h := utriBound_all ((e.2.2.nc : ℕ) + 1) _ _ _ _
      ((macroPart a letter read q).inflate cfg.k payWin u v huv) (fun z => read z.1) _ (1 / 16)
      hc₂ (by norm_num) hS₂ (fun w => patLetter a e.1 e.2.1 e.2.2 first last w.2.2)
      fun w => isUtri_patLetter _ _ _ _ _ _ _
    exact h.output (G e) fun z₁ z₂ h => by simp only [G, h]
  have hM := hasProfile_mapList _ G d hG
  have hdp := hasProfile_dprod hA letter
    (fun z : (macroPart a letter read q).RootFiber cfg.k u v => read z.1) 0 n
  have hP := (hdp.pair hM).output (fun z => wprod letter read z.1 0 n) ?_
  · refine hP.mono fun z => ?_
    have h1 := (Prod.mk.inj z.2).1
    have h2 := (Prod.mk.inj z.2).2
    have hb := (inflY_host_bounds (A := macroPart a letter read q) (x := z.1) cfg.k).2
    simp only [rootCtx] at h1 h2
    have hhi : (macroPart a letter read q).hi - (macroPart a letter read q).lo = 2 ^ (D + 1) :=
      Nat.sub_zero _
    rw [h1, h2, hhi] at hb
    have hvu : v - u ≤ (2 * cfg.k + 1) * 2 ^ (D + 1) := by omega
    have hL0 : (0 : ℝ) ≤ ((2 ^ (D + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsw : Real.sqrt ((v - u : ℕ) : ℝ) ≤
        (2 * cfg.k + 1) * Real.sqrt ((2 ^ (D + 1) : ℕ) : ℝ) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hL0]
      have e1 : ((v - u : ℕ) : ℝ) ≤ (2 * cfg.k + 1) * ((2 ^ (D + 1) : ℕ) : ℝ) := by
        exact_mod_cast hvu
      have e2 : (2 * (cfg.k : ℝ) + 1) * ((2 ^ (D + 1) : ℕ) : ℝ) ≤
          (2 * cfg.k + 1) ^ 2 * ((2 ^ (D + 1) : ℕ) : ℝ) := by
        gcongr
        nlinarith
      linarith
    have hsn : Real.sqrt ((n - 0 : ℕ) : ℝ) ≤ Real.sqrt ((2 ^ (D + 1) : ℕ) : ℝ) := by
      apply Real.sqrt_le_sqrt
      have : n ≤ 2 ^ (D + 1) := hD.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast (Nat.sub_zero n).le.trans this
    have hlen : (((univ : Finset (ObjIdx cfg)).toList).map fun e => d e z).length =
        Fintype.card (ObjIdx cfg) := by
      rw [List.length_map, length_toList, card_univ]
    unfold blockCoef
    refine rf_arith hA.nonneg hC (utriConst_nonneg _) (Real.sqrt_nonneg _) hsn hsw hlen ?_
    intro t ht
    obtain ⟨e, _, rfl⟩ := List.mem_map.1 ht
    have hnc : (e.2.2.nc : ℕ) + 1 ≤ cfg.k := e.2.2.nc.isLt
    have := rf_utriConst_mono hnc
    simp only [d]
    gcongr
  · intro z₁ z₂ h
    obtain ⟨hd, hl'⟩ := Prod.mk.inj h
    have hp : ∀ e : ObjIdx cfg, G e z₁ = G e z₂ := fun e =>
      (List.map_inj_left.1 hl') e (mem_toList.2 (mem_univ e))
    refine wprod_eq_of_patterns hD (hx _) (hq _) (hx _) (hq _) hd fun s t p => ?_
    have h1 := topEntry_product_inflate huv s t p first last z₁
      (firstLabel_macroZ.trans (hf _)) (lastLabel_macroZ.trans (hl _))
    have h2 := topEntry_product_inflate huv s t p first last z₂
      (firstLabel_macroZ.trans (hf _)) (lastLabel_macroZ.trans (hl _))
    rw [← h1, ← h2]
    exact hp (s, t, p)

end MonoidProduct.BlockTriangular.Hulls
