import MonoidProduct.Tropical.Block.StreamLower

set_option linter.style.header false

/-!
# The finite local stream reduction

`alg:stream-reduction` of `square-root-products-and-optimization.tex`, as an
exact identity on a visible word of macroletters.

Fix a block configuration, a `J`-class (named by a representative `a`) and an
entry `(s, t)`.  For every word `Z₀ ⋯ Z_{m-1}` of block letters whose diagonal
tuples, and the diagonal tuple of their product, lie in the class of `a`:

* `wordMat_eq_sup_patternObjective`: if `blk s < blk t`, the entry is the
  maximum, over the valid patterns, of the ordered objectives
  `max_{j₁ < ⋯ < j_{t_p}} ∑_r g_{p,r}(j_r)` of their streams;
* `wordMat_entry_cases`: below the block diagonal the entry is `-∞`, and on a
  diagonal block it is read off the diagonal tuple of the product (an element
  of `D`, so paths selecting no macroletter are the diagonal-block outputs);
* `exists_stream_reduction`: the same identity with the structure displayed.
  A finite set of patterns, their widths (at least one and at most `k - 1`
  selected clusters) and the stream functions are chosen first, depending
  only on the configuration, the class and the entry.  Each stream is a
  function of a window of radius `k` and of the prepared first and last
  diagonal labels.  Only then are the length and the word quantified.  The
  reduction is exact for arbitrary real or `-∞` entries and does not depend on
  the numerical alphabet.

`card_pattern` counts the pattern type explicitly, and `Pattern.strict_shift`
is `alg:strict-shift`: with `j_r = i_r - σ_r`, a nonempty gap between
consecutive clusters is the same as `j_r < j_{r+1}`.
-/

namespace MonoidProduct.BlockTriangular

open QuantumQueryComplexity Finset

noncomputable section

variable {cfg : BlockConfig}

/-! ## Shifted indices -/

/-- **`alg:strict-shift`**: for clusters `r` and `r + 1` starting at positions
`i` and `i'`, with shifted indices `j_r = i - σ_r` and
`j_{r+1} = i' - σ_{r+1}` (in `ℤ`, so no truncation), a nonempty gap
`i' > i + ℓ_r` is the same as `j_r < j_{r+1}`. -/
theorem Pattern.strict_shift (p : Pattern cfg) (r : ℕ) (i i' : ℤ) :
    i + p.clen r < i' ↔ i - p.cstart r < i' - p.cstart (r + 1) := by
  rw [p.cstart_succ]
  push_cast
  omega

/-- A valid pattern has at least one and fewer than `k` clusters. -/
theorem Pattern.Valid.nc_lt {p : Pattern cfg} {a : cfg.Diag} {s t : Fin cfg.d}
    (hp : p.Valid a s t) : 1 ≤ (p.nc : ℕ) ∧ (p.nc : ℕ) < cfg.k := by
  refine ⟨hp.nc_pos, lt_of_le_of_lt ?_ hp.nsel_lt⟩
  calc (p.nc : ℕ) = ∑ _r ∈ range p.nc, 1 := by simp
    _ ≤ ∑ r ∈ range p.nc, p.clen r := sum_le_sum fun r hr => hp.clen_pos r (mem_range.1 hr)
    _ = p.nsel := rfl

/-! ## Counting patterns -/

/-- The pattern type as a product of finite types. -/
def Pattern.equivProd :
    Pattern cfg ≃ Fin cfg.k × (Fin cfg.k → Fin cfg.k) × (Fin cfg.k → Fin cfg.d) ×
      (Fin cfg.k → Fin cfg.d) × (Fin cfg.k → cfg.Diag) × (Fin cfg.k → cfg.Diag) × Bool × Bool where
  toFun p := (p.nc, p.len, p.src, p.dst, p.gapR, p.gapL, p.pre, p.suf)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The number of patterns depends only on the configuration**:
`k · k^k · d^k · d^k · |D|^k · |D|^k · 4`. -/
theorem card_pattern :
    Fintype.card (Pattern cfg) = cfg.k * cfg.k ^ cfg.k * cfg.d ^ cfg.k * cfg.d ^ cfg.k *
      Fintype.card cfg.Diag ^ cfg.k * Fintype.card cfg.Diag ^ cfg.k * 2 * 2 := by
  rw [Fintype.card_congr Pattern.equivProd]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  ring

/-! ## The identity -/

section Main

variable (a : cfg.Diag) {m : ℕ} (Z : Fin m → BlockLetter cfg)
  (hlet : ∀ i, twoIdeal (BlockLetter.diagHom (Z i)) = twoIdeal a)
  (htot : twoIdeal (BlockLetter.diagHom (blockProd Z)) = twoIdeal a)
include hlet htot

/-- **`alg:stream-reduction`**: for an entry `(s, t)` with `blk s < blk t`, the
entry of the product is the maximum, over the valid patterns, of the ordered
objectives of their streams.  Each stream reads only a window of radius `k`
and the prepared first and last diagonal labels (`stream_window`). -/
theorem wordMat_eq_sup_patternObjective {s t : Fin cfg.d} (hst : cfg.blk s < cfg.blk t) :
    wordMat Z s t = (validPatterns a s t).sup fun p => patternObjective a s t p Z := by
  classical
  refine le_antisymm ?_ (Finset.sup_le fun p hp =>
    patternObjective_le Z hlet htot p (mem_filter.1 hp).2)
  rw [wordMat_eq_sup_bpathMono]
  refine Finset.sup_le fun h hh => ?_
  obtain ⟨-, -, hmono⟩ := mem_bpathMono.1 hh
  have hw := tpathWeight_eq_ite Z hmono
  split_ifs at hw with hfeas
  · have hk := card_bchanges_lt hh
    have hu : 0 < nchg h := by
      rcases Nat.eq_zero_or_pos (nchg h) with h0 | h0
      · exact absurd (blk_eq_of_nchg_eq_zero h Z hh hfeas h0) (ne_of_lt hst)
      · exact h0
    have hv := pathPattern_valid h Z hk hlet htot hh hfeas hu
    refine (tpathWeight_le_patternObjective h Z hk hlet htot hh hfeas hu).trans ?_
    exact Finset.le_sup (f := fun p => patternObjective a s t p Z) (mem_filter.2 ⟨mem_univ _, hv⟩)
  · rw [hw]
    exact bot_le

/-- **Every entry of the product**: `-∞` below the block diagonal, the
diagonal tuple of the product on the diagonal blocks, and the stream reduction
above. -/
theorem wordMat_entry_cases (s t : Fin cfg.d) :
    wordMat Z s t =
      if cfg.blk t < cfg.blk s then ⊥
      else if cfg.blk s = cfg.blk t then diagMat (BlockLetter.diagHom (blockProd Z)) s t
      else (validPatterns a s t).sup fun p => patternObjective a s t p Z := by
  split_ifs with h1 h2
  · exact wordMat_eq_bot_of_blk_lt Z h1
  · rw [← blockProd_mat, mat_eq_diagMat _ h2]
  · exact wordMat_eq_sup_patternObjective a Z hlet htot (lt_of_le_of_ne (not_lt.1 h1) h2)

end Main

/-- **The structure of the stream reduction.**  For a fixed class and entry
with `blk s < blk t`, a finite set of patterns, their widths (between `1` and
`k - 1`) and the stream functions are chosen first; each stream is a function
of one window of radius `k` and of the prepared first and last diagonal
labels.  Then, for every length and every word of block letters whose
diagonal tuples and diagonal product lie in the class, the entry is the
maximum over the patterns of the ordered objectives of their streams. -/
theorem exists_stream_reduction (a : cfg.Diag) {s t : Fin cfg.d} (hst : cfg.blk s < cfg.blk t) :
    ∃ (P : Finset (Pattern cfg)) (width : Pattern cfg → ℕ)
      (g : Pattern cfg → ℕ → cfg.Diag → cfg.Diag →
        (Fin (2 * cfg.k + 1) → Option (BlockLetter cfg)) → Trop),
      (∀ p ∈ P, 1 ≤ width p ∧ width p < cfg.k) ∧
      ∀ (m : ℕ) (Z : Fin m → BlockLetter cfg),
        (∀ i, twoIdeal (BlockLetter.diagHom (Z i)) = twoIdeal a) →
        twoIdeal (BlockLetter.diagHom (blockProd Z)) = twoIdeal a →
        wordMat Z s t = P.sup fun p => orderedObjective (t := width p) (m := m) fun r j =>
          g p r (firstLabel Z) (lastLabel Z) (window Z j) := by
  classical
  refine ⟨validPatterns a s t, fun p => p.nc, stream a s t, fun p hp => ?_, fun m Z hlet htot => ?_⟩
  · exact (mem_filter.1 hp).2.nc_lt
  · exact wordMat_eq_sup_patternObjective a Z hlet htot hst

end

end MonoidProduct.BlockTriangular
