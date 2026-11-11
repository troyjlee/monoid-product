import MonoidProduct.Tropical.Block.StreamPatterns
import MonoidProduct.Tropical.Block.Paths
import MonoidProduct.Tropical.Block.Clusters

set_option linter.style.header false

/-!
# The finite local stream reduction: objective ≤ entry

`alg:stream-reduction` of `square-root-products-and-optimization.tex`, as an
exact identity on a visible word of macroletters.  Let `Z₀ ⋯ Z_{m-1}` be block
letters whose diagonal tuples, and the diagonal tuple of their product, lie in
the `J`-class of `a`.  Then for every entry `(s, t)` with `blk s < blk t`
(`wordMat_eq_sup_patternObjective`)

  `(Z₀ ⋯ Z_{m-1})_{st} = max_{p valid} max_{j₁ < ⋯ < j_{t_p}} ∑_r g_{p,r}(j_r)`,

where the valid patterns form a fixed finite set (`validPatterns a s t`,
depending only on the configuration, the class and the entry) and each stream
`g_{p,r}(j)` is a function of the window of radius `k` around `j` and of the
prepared first and last diagonal labels (`stream`, `stream_window`).  The
remaining entries are `-∞` below the block diagonal and come from `D` on the
diagonal blocks (`wordMat_entry_cases`).

The proof has two directions.

* **Objective ≤ entry** (`patternObjective_le`).  For a valid pattern and
  strictly increasing indices with a finite value, cluster `r` sits at
  `i_r = j_r + σ_r`; consecutive clusters are separated by a nonempty gap
  because `j_{r+1} > j_r` (`alg:strict-shift`).  The product is split at the
  cluster boundaries: the prefix, gaps and suffix contribute `0` by their
  endpoint-table tests (`alg:gap-product`), and each cluster contributes its
  selected entries, chained through the shared states.
* **Entry ≤ objective** (`le_sup_patternObjective`).  An optimal block path
  has at most `k - 1` block changes.  Their positions `c₀ < ⋯ < c_{u-1}` fall
  into clusters, the level sets of `c_q - q` (`Tropical/Block/Clusters.lean`).
  The path's states at the changes, the labels of the letters around each gap
  and the emptiness of the prefix and suffix form a valid pattern, the
  clusters' shifted indices are strictly increasing, and the streams add up
  to the path's weight.
-/

namespace MonoidProduct.BlockTriangular

open QuantumQueryComplexity Finset

noncomputable section

variable {cfg : BlockConfig}

/-! ## Products of intervals of a word -/

section Intervals

variable {m : ℕ} (Z : Fin m → BlockLetter cfg)

/-- The full product is the interval product over `[0, m)`. -/
lemma wordMat_eq_rangeProd : wordMat Z = (rangeProd Z 0 m).mat := by
  rw [← blockProd_mat, blockProd, ← orderedProd_eq_prod_ofFn]
  rfl

/-- **Splitting a product at an intermediate position and state.** -/
lemma rangeProd_mat_add_le {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) (i j l : Fin cfg.d) :
    (rangeProd Z lo mid).mat i j + (rangeProd Z mid hi).mat j l ≤ (rangeProd Z lo hi).mat i l := by
  rw [← rangeProd_split Z h1 h2, BlockLetter.mul_mat]
  exact Finset.le_sup (f := fun v => (rangeProd Z lo mid).mat i v + (rangeProd Z mid hi).mat v l)
    (mem_univ j)

lemma letterAt_natCast {i : ℕ} (hi : i < m) : letterAt Z (i : ℤ) = some (padAt Z i) := by
  rw [letterAt, dite_eq_left ⟨by omega, by omega⟩, padAt_of_lt Z hi]
  rfl

lemma letterAt_eq_some {i : ℤ} {X : BlockLetter cfg} (h : letterAt Z i = some X) :
    0 ≤ i ∧ i < m ∧ X = padAt Z i.toNat := by
  unfold letterAt at h
  split_ifs at h with hi
  · rw [Option.some.injEq] at h
    refine ⟨hi.1, hi.2, ?_⟩
    rw [← h, padAt_of_lt Z (by omega)]

lemma letterAt_eq_none {i : ℤ} (h : letterAt Z i = none) : i < 0 ∨ m ≤ i := by
  unfold letterAt at h
  split_ifs at h with hi
  omega

/-- The diagonal projection commutes with the padding letter. -/
lemma diagHom_padAt (i : ℕ) :
    BlockLetter.diagHom (padAt Z i) = padAt (fun j => BlockLetter.diagHom (Z j)) i := by
  by_cases h : i < m
  · rw [padAt_of_lt _ h, padAt_of_lt _ h]
  · rw [padAt_of_le _ (by omega), padAt_of_le _ (by omega), map_one]

/-- The diagonal projection commutes with interval products. -/
lemma diagHom_rangeProd (lo hi : ℕ) :
    BlockLetter.diagHom (rangeProd Z lo hi)
      = rangeProd (fun j => BlockLetter.diagHom (Z j)) lo hi := by
  rw [rangeProd, rangeProd, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  exact diagHom_padAt Z (lo + e)

/-- **The diagonal product of a sequence of block letters** is the product of
their diagonal tuples. -/
lemma diagHom_blockProd_eq_rangeProd :
    BlockLetter.diagHom (blockProd Z) = rangeProd (fun j => BlockLetter.diagHom (Z j)) 0 m := by
  rw [blockProd, ← orderedProd_eq_prod_ofFn, orderedProd_eq_rangeProd, diagHom_rangeProd]

variable {a : cfg.Diag}
  (hlet : ∀ i, twoIdeal (BlockLetter.diagHom (Z i)) = twoIdeal a)
  (htot : twoIdeal (BlockLetter.diagHom (blockProd Z)) = twoIdeal a)
include hlet htot

/-- **Every nonempty interval product stays in the class**: it lies between
the whole product and one of its letters. -/
lemma twoIdeal_rangeProd {lo hi : ℕ} (h1 : lo < hi) (h2 : hi ≤ m) :
    twoIdeal (rangeProd (fun j => BlockLetter.diagHom (Z j)) lo hi) = twoIdeal a := by
  set x := fun j => BlockLetter.diagHom (Z j)
  have htot' : twoIdeal (rangeProd x 0 m) = twoIdeal a := by
    rw [← diagHom_blockProd_eq_rangeProd]
    exact htot
  have hsplit : rangeProd x 0 m = rangeProd x 0 lo * (rangeProd x lo hi * rangeProd x hi m) := by
    rw [rangeProd_split x h1.le h2, rangeProd_split x (Nat.zero_le lo) (by omega)]
  have hfirst : rangeProd x lo hi = padAt x lo * rangeProd x (lo + 1) hi := by
    rw [← rangeProd_succ_self, rangeProd_split x (by omega) h1]
  refine Finset.Subset.antisymm ?_ ?_
  · rw [hfirst, ← hlet ⟨lo, by omega⟩]
    refine (twoIdeal_mul_subset_left _ _).trans ?_
    rw [padAt_of_lt x (by omega)]
  · rw [← htot', hsplit]
    exact (twoIdeal_mul_subset_right _ _).trans (twoIdeal_mul_subset_left _ _)

/-- **The endpoint table evaluates every nonempty interval of the word.** -/
lemma endpoint_interval {lo hi : ℕ} (h1 : lo < hi) (h2 : hi ≤ m) :
    endpoint a (rightIdeal (BlockLetter.diagHom (padAt Z lo)))
        (leftIdeal (BlockLetter.diagHom (padAt Z (hi - 1))))
      = some (BlockLetter.diagHom (rangeProd Z lo hi)) := by
  rw [diagHom_padAt, diagHom_padAt, diagHom_rangeProd]
  refine endpoint_rangeProd _ h1 ?_ ?_ (twoIdeal_rangeProd Z hlet htot h1 h2)
  · rw [padAt_of_lt _ (by omega)]
    exact hlet _
  · rw [padAt_of_lt _ (by omega)]
    exact hlet _

/-- **A passed table test gives a zero-weight interval**: if the endpoint
table entry at the ends of a nonempty interval is `z` and `z`'s diagonal block
allows `i → j`, then the interval's product has entry `0` at `(i, j)`. -/
lemma rangeProd_mat_eq_zero {lo hi : ℕ} (h1 : lo < hi) (h2 : hi ≤ m) {z : cfg.Diag}
    (hz : endpoint a (rightIdeal (BlockLetter.diagHom (padAt Z lo)))
      (leftIdeal (BlockLetter.diagHom (padAt Z (hi - 1)))) = some z)
    {i j : Fin cfg.d} (hij : diagMat z i j = 0) : (rangeProd Z lo hi).mat i j = 0 := by
  rw [endpoint_interval Z hlet htot h1 h2, Option.some.injEq] at hz
  have hblk : cfg.blk i = cfg.blk j := by
    by_contra hne
    rw [diagMat_eq_bot_of_blk_ne z hne] at hij
    exact WithBot.bot_ne_coe hij
  rw [mat_eq_diagMat _ hblk, hz, hij]

end Intervals

/-- **A cluster's selected entries chain into its product**: states shared by
adjacent selections give a lower bound on the product of the `n ≥ 1` letters. -/
lemma sum_le_rangeProd_mat {m : ℕ} (Z : Fin m → BlockLetter cfg) (src dst : ℕ → Fin cfg.d) (i : ℕ) :
    ∀ n, 1 ≤ n → (∀ e, e + 1 < n → dst e = src (e + 1)) →
      ∑ e ∈ range n, (padAt Z (i + e)).mat (src e) (dst e)
        ≤ (rangeProd Z i (i + n)).mat (src 0) (dst (n - 1))
  | 0, h, _ => absurd h (by norm_num)
  | 1, _, _ => by
      rw [sum_range_one, add_zero, rangeProd_succ_self]
  | n + 2, _, hadj => by
      have ih := sum_le_rangeProd_mat Z src dst i (n + 1) (by omega)
        fun e he => hadj e (by omega)
      rw [sum_range_succ]
      have hstep := rangeProd_mat_add_le Z (lo := i) (mid := i + (n + 1)) (hi := i + (n + 2))
        (by omega) (by omega) (src 0) (dst n) (dst (n + 1))
      rw [show i + (n + 2) = i + (n + 1) + 1 by omega, rangeProd_succ_self] at hstep
      rw [show n + 2 - 1 = n + 1 by omega]
      rw [show n + 1 - 1 = n by omega] at ih
      calc ∑ e ∈ range (n + 1), (padAt Z (i + e)).mat (src e) (dst e)
            + (padAt Z (i + (n + 1))).mat (src (n + 1)) (dst (n + 1))
          ≤ (rangeProd Z i (i + (n + 1))).mat (src 0) (dst n)
            + (padAt Z (i + (n + 1))).mat (dst n) (dst (n + 1)) := by
            rw [← hadj n (by omega)]
            exact add_le_add ih le_rfl
        _ ≤ (rangeProd Z i (i + (n + 1) + 1)).mat (src 0) (dst (n + 1)) := by
            rw [show i + (n + 1) + 1 = i + (n + 2) by omega]
            rw [show i + (n + 1) + 1 = i + (n + 2) by omega] at hstep
            exact hstep

/-- A finite sum in `Trop` is `-∞` as soon as one term is. -/
lemma sum_eq_bot_of_mem {ι : Type*} (S : Finset ι) (f : ι → Trop) {i : ι} (hi : i ∈ S)
    (h : f i = ⊥) : ∑ j ∈ S, f j = ⊥ := by
  classical
  rw [← Finset.add_sum_erase _ _ hi, h, WithBot.bot_add]

/-! ## Objective ≤ entry -/

section Upper

variable {m : ℕ} (Z : Fin m → BlockLetter cfg) {a : cfg.Diag}
  (hlet : ∀ i, twoIdeal (BlockLetter.diagHom (Z i)) = twoIdeal a)
  (htot : twoIdeal (BlockLetter.diagHom (blockProd Z)) = twoIdeal a)
  {s t : Fin cfg.d} (p : Pattern cfg)

/-- What a finite cluster value says: the pattern is valid, the letters around
the cluster pass their requirements, the cluster's letters exist, and the value
is the sum of the selected entries. -/
lemma clusterVal_spec {r : ℕ} (hr : r < (p.nc : ℕ)) {first last : cfg.Diag} {i : ℕ}
    (hval : clusterVal a s t p r first last (letterAt Z) i ≠ ⊥) :
    p.Valid a s t ∧ p.PredOK a s r first (letterAt Z ((i : ℤ) - 1)) ∧
      p.SuccOK a t r last (letterAt Z ((i : ℤ) + p.clen r)) ∧ i + p.clen r ≤ m ∧
      clusterVal a s t p r first last (letterAt Z) i
        = ∑ e ∈ range (p.clen r), (padAt Z (i + e)).mat (p.selSrc (p.cstart r + e))
            (p.selDst (p.cstart r + e)) := by
  unfold clusterVal at hval ⊢
  split_ifs at hval ⊢ with hc
  · refine ⟨hc.1, hc.2.1, hc.2.2, ?_, ?_⟩
    · have hlen := hc.1.clen_pos r hr
      by_contra hlt
      apply hval
      refine sum_eq_bot_of_mem _ _ (mem_range.2 (show m - i < p.clen r by omega)) ?_
      have : letterAt Z ((i : ℤ) + ((m - i : ℕ) : ℤ)) = none := by
        unfold letterAt
        rw [dite_eq_right]
        omega
      rw [this, optEntry_none]
    · refine sum_congr rfl fun e he => ?_
      have hne : optEntry (letterAt Z ((i : ℤ) + e)) (p.selSrc (p.cstart r + e))
          (p.selDst (p.cstart r + e)) ≠ ⊥ := fun h0 => hval (sum_eq_bot_of_mem _ _ he h0)
      have hlt : i + e < m := by
        by_contra hge
        apply hne
        have : letterAt Z ((i : ℤ) + e) = none := by
          unfold letterAt
          rw [dite_eq_right]
          omega
        rw [this, optEntry_none]
      rw [show ((i : ℤ) + e) = ((i + e : ℕ) : ℤ) by push_cast; ring, letterAt_natCast Z hlt,
        optEntry_some]
  · exact absurd rfl hval

include hlet htot

/-- **The prefix contributes `0`**: before the first cluster, at `i₀`, the
product from `s` to the cluster's first state is `0`. -/
lemma prefix_eq_zero (hv : p.Valid a s t) {i : ℕ} (hi : i < m)
    (hpred : p.PredOK a s 0 (firstLabel Z) (letterAt Z ((i : ℤ) - 1))) :
    (rangeProd Z 0 i).mat s (p.selSrc 0) = 0 := by
  unfold Pattern.PredOK at hpred
  rw [ite_eq_left rfl] at hpred
  cases hpre : p.pre
  · rw [hpre] at hpred
    obtain ⟨X, hX, z, hz, hzs⟩ := hpred
    obtain ⟨h0, -, rfl⟩ := letterAt_eq_some Z hX
    have hi1 : 1 ≤ i := by omega
    have htoNat : ((i : ℤ) - 1).toNat = i - 1 := by omega
    rw [htoNat] at hz
    exact rangeProd_mat_eq_zero Z hlet htot (by omega) hi.le hz hzs
  · rw [hpre] at hpred
    have hi0 : i = 0 := by
      rcases letterAt_eq_none Z hpred with h | h <;> omega
    subst hi0
    rw [rangeProd_self, BlockLetter.one_mat, ← hv.pre_eq hpre]
    simp [tone]

/-- **The suffix contributes `0`**: after the last cluster, ending at `e`, the
product from the cluster's last state to `t` is `0`. -/
lemma suffix_eq_zero (hv : p.Valid a s t) {e : ℕ} (he : e ≤ m)
    (hsucc : p.SuccOK a t ((p.nc : ℕ) - 1) (lastLabel Z) (letterAt Z (e : ℤ))) :
    (rangeProd Z e m).mat (p.selDst (p.nsel - 1)) t = 0 := by
  have hnc := hv.nc_pos
  unfold Pattern.SuccOK at hsucc
  rw [ite_eq_left (by omega)] at hsucc
  cases hsuf : p.suf
  · rw [hsuf] at hsucc
    obtain ⟨X, hX, z, hz, hzt⟩ := hsucc
    obtain ⟨-, hlt, rfl⟩ := letterAt_eq_some Z hX
    rw [Int.toNat_natCast] at hz
    exact rangeProd_mat_eq_zero Z hlet htot (by omega) le_rfl hz hzt
  · rw [hsuf] at hsucc
    have hem : e = m := by
      rcases letterAt_eq_none Z hsucc with h | h <;> omega
    subst hem
    rw [rangeProd_self, BlockLetter.one_mat, hv.suf_eq hsuf]
    simp [tone]

/-- **A gap between clusters contributes `0`**: when the letters around it
carry the pattern's gap labels, its product has entry `0` from the state after
the earlier cluster to the state before the later one. -/
lemma gap_eq_zero (hv : p.Valid a s t) {r lo hi : ℕ} (hr : r + 1 < (p.nc : ℕ)) (h1 : lo < hi)
    (h2 : hi ≤ m)
    (hR : rightIdeal (BlockLetter.diagHom (padAt Z lo)) = rightIdeal (p.rlab r))
    (hL : leftIdeal (BlockLetter.diagHom (padAt Z (hi - 1))) = leftIdeal (p.llab r)) :
    (rangeProd Z lo hi).mat (p.selDst (p.cstart (r + 1) - 1)) (p.selSrc (p.cstart (r + 1)))
      = 0 := by
  obtain ⟨z, hz, hzz⟩ := hv.gap r hr
  rw [← hR, ← hL] at hz
  exact rangeProd_mat_eq_zero Z hlet htot h1 h2 hz hzz

/-- **Objective ≤ entry**: the objective of a valid pattern is at most the
entry of the product. -/
theorem patternObjective_le (hp : p.Valid a s t) :
    patternObjective a s t p Z ≤ wordMat Z s t := by
  rw [patternObjective_eq, wordMat_eq_rangeProd]
  refine orderedObjective_le fun J hJ => ?_
  set val : Fin p.nc → Trop := fun r =>
    clusterVal a s t p r (firstLabel Z) (lastLabel Z) (letterAt Z) ((J r : ℕ) + p.cstart r)
  change ∑ r, val r ≤ _
  by_cases hbot : ∑ r, val r = ⊥
  · rw [hbot]
    exact bot_le
  have hfin : ∀ r, val r ≠ ⊥ := fun r h0 => hbot (sum_eq_bot_of_mem _ _ (mem_univ r) h0)
  have hnc := hp.nc_pos
  -- positions of the clusters
  set pos : ℕ → ℕ := fun r =>
    if hr : r < (p.nc : ℕ) then (J ⟨r, hr⟩ : ℕ) + p.cstart r else 0 with hpos
  have spec : ∀ r (hr : r < (p.nc : ℕ)),
      p.PredOK a s r (firstLabel Z) (letterAt Z ((pos r : ℤ) - 1)) ∧
      p.SuccOK a t r (lastLabel Z) (letterAt Z ((pos r : ℤ) + p.clen r)) ∧
      pos r + p.clen r ≤ m ∧
      val ⟨r, hr⟩ = ∑ e ∈ range (p.clen r), (padAt Z (pos r + e)).mat
        (p.selSrc (p.cstart r + e)) (p.selDst (p.cstart r + e)) := by
    intro r hr
    have h := clusterVal_spec Z p hr (hfin ⟨r, hr⟩)
    simp only [hpos, dite_eq_left hr]
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hgap : ∀ r, r + 1 < (p.nc : ℕ) → pos r + p.clen r + 1 ≤ pos (r + 1) := by
    intro r hr
    have hJ' : (J ⟨r, by omega⟩ : ℕ) < J ⟨r + 1, hr⟩ := hJ (Fin.mk_lt_mk.2 (by omega))
    simp only [hpos, dite_eq_left (show r < (p.nc : ℕ) by omega), dite_eq_left hr,
      p.cstart_succ]
    omega
  -- the chain over clusters
  have chain : ∀ r (hr : r < (p.nc : ℕ)),
      ∑ r' ∈ (univ : Finset (Fin p.nc)).filter (fun r' : Fin p.nc => (r' : ℕ) ≤ r), val r'
        ≤ (rangeProd Z 0 (pos r + p.clen r)).mat s (p.selDst (p.cstart r + p.clen r - 1)) := by
    intro r
    induction r with
    | zero =>
        intro hr
        obtain ⟨hpred, -, hend, hval⟩ := spec 0 hr
        have hfilter : (univ : Finset (Fin p.nc)).filter (fun r' : Fin p.nc => (r' : ℕ) ≤ 0)
            = {⟨0, hr⟩} := by
          ext r'
          simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
          omega
        have hlen := hp.clen_pos 0 hr
        have hc0 : p.cstart 0 = 0 := by simp [Pattern.cstart]
        rw [hfilter, sum_singleton, hval]
        simp only [hc0, zero_add]
        have hpre := prefix_eq_zero Z hlet htot p hp (i := pos 0) (by omega) hpred
        have hcl := sum_le_rangeProd_mat Z (fun e => p.selSrc e) (fun e => p.selDst e) (pos 0)
          (p.clen 0) hlen (fun e he => by simpa [hc0] using hp.adj 0 hr e he)
        have hsplit := rangeProd_mat_add_le Z (Nat.zero_le (pos 0))
          (Nat.le_add_right (pos 0) (p.clen 0)) s (p.selSrc 0) (p.selDst (p.clen 0 - 1))
        rw [hpre, zero_add] at hsplit
        exact hcl.trans hsplit
    | succ r ih =>
        intro hr
        have ih' := ih (by omega)
        obtain ⟨-, hsucc, hend, -⟩ := spec r (by omega)
        obtain ⟨hpred', -, hend', hval'⟩ := spec (r + 1) hr
        have hg := hgap r hr
        have hlen := hp.clen_pos (r + 1) hr
        have hfilter : (univ : Finset (Fin p.nc)).filter (fun r' : Fin p.nc => (r' : ℕ) ≤ r + 1)
            = insert ⟨r + 1, hr⟩
                ((univ : Finset (Fin p.nc)).filter (fun r' : Fin p.nc => (r' : ℕ) ≤ r)) := by
          ext r'
          simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
          omega
        have hnotin : (⟨r + 1, hr⟩ : Fin p.nc) ∉
            (univ : Finset (Fin p.nc)).filter (fun r' : Fin p.nc => (r' : ℕ) ≤ r) := by
          simp
        rw [hfilter, sum_insert hnotin, hval']
        -- labels around the gap
        have hrne : ¬ r + 1 = (p.nc : ℕ) := by omega
        unfold Pattern.SuccOK at hsucc
        rw [ite_eq_right hrne] at hsucc
        obtain ⟨X, hX, hXR⟩ := hsucc
        obtain ⟨-, -, rfl⟩ := letterAt_eq_some Z hX
        unfold Pattern.PredOK at hpred'
        rw [ite_eq_right (by omega)] at hpred'
        obtain ⟨Y, hY, hYL⟩ := hpred'
        obtain ⟨-, -, rfl⟩ := letterAt_eq_some Z hY
        have ht1 : ((pos r : ℤ) + p.clen r).toNat = pos r + p.clen r := by omega
        have ht2 : ((pos (r + 1) : ℤ) - 1).toNat = pos (r + 1) - 1 := by omega
        rw [ht1] at hXR
        rw [ht2, Nat.add_sub_cancel] at hYL
        have hgap0 := gap_eq_zero Z hlet htot p hp hr (lo := pos r + p.clen r) (hi := pos (r + 1))
          (by omega) (by omega) hXR hYL
        rw [p.cstart_succ r] at hgap0
        rw [p.cstart_succ r] at hval' ⊢
        have hcl := sum_le_rangeProd_mat Z (fun e => p.selSrc (p.cstart r + p.clen r + e))
          (fun e => p.selDst (p.cstart r + p.clen r + e)) (pos (r + 1)) (p.clen (r + 1)) hlen
          (fun e he => by
            have := hp.adj (r + 1) hr e he
            rw [p.cstart_succ r] at this
            simpa [add_assoc] using this)
        have hidx : p.cstart r + p.clen r + (p.clen (r + 1) - 1)
            = p.cstart r + p.clen r + p.clen (r + 1) - 1 := by omega
        simp only [add_zero, hidx] at hcl
        have s1 := rangeProd_mat_add_le Z (Nat.zero_le (pos r + p.clen r))
          (by omega : pos r + p.clen r ≤ pos (r + 1))
          s (p.selDst (p.cstart r + p.clen r - 1)) (p.selSrc (p.cstart r + p.clen r))
        have s2 := rangeProd_mat_add_le Z (Nat.zero_le (pos (r + 1)))
          (Nat.le_add_right (pos (r + 1)) (p.clen (r + 1))) s (p.selSrc (p.cstart r + p.clen r))
          (p.selDst (p.cstart r + p.clen r + p.clen (r + 1) - 1))
        rw [hgap0, add_zero] at s1
        calc ∑ e ∈ range (p.clen (r + 1)), (padAt Z (pos (r + 1) + e)).mat
                (p.selSrc (p.cstart r + p.clen r + e)) (p.selDst (p.cstart r + p.clen r + e))
              + ∑ r' ∈ (univ : Finset (Fin p.nc)).filter (fun r' : Fin p.nc => (r' : ℕ) ≤ r), val r'
            ≤ (rangeProd Z (pos (r + 1)) (pos (r + 1) + p.clen (r + 1))).mat
                (p.selSrc (p.cstart r + p.clen r))
                (p.selDst (p.cstart r + p.clen r + p.clen (r + 1) - 1))
              + (rangeProd Z 0 (pos r + p.clen r)).mat s (p.selDst (p.cstart r + p.clen r - 1)) :=
              add_le_add hcl ih'
          _ ≤ (rangeProd Z 0 (pos (r + 1) + p.clen (r + 1))).mat s
                (p.selDst (p.cstart r + p.clen r + p.clen (r + 1) - 1)) := by
              rw [add_comm]
              exact (add_le_add s1 le_rfl).trans s2
  -- the suffix
  have hlast : (p.nc : ℕ) - 1 < (p.nc : ℕ) := by omega
  have hc := chain ((p.nc : ℕ) - 1) hlast
  obtain ⟨-, hsucc, hend, -⟩ := spec ((p.nc : ℕ) - 1) hlast
  have hfilter : (univ : Finset (Fin p.nc)).filter
      (fun r' : Fin p.nc => (r' : ℕ) ≤ (p.nc : ℕ) - 1) = univ := by
    ext r'
    simp only [mem_filter, mem_univ, true_and, iff_true]
    omega
  rw [hfilter] at hc
  have hnsel : p.cstart ((p.nc : ℕ) - 1) + p.clen ((p.nc : ℕ) - 1) = p.nsel := by
    rw [← p.cstart_succ, Nat.sub_add_cancel hnc]
    rfl
  rw [hnsel] at hc
  have hsuf := suffix_eq_zero Z hlet htot p hp hend
    (by rw [show ((pos ((p.nc : ℕ) - 1) + p.clen ((p.nc : ℕ) - 1) : ℕ) : ℤ)
      = (pos ((p.nc : ℕ) - 1) : ℤ) + p.clen ((p.nc : ℕ) - 1) by push_cast; ring]; exact hsucc)
  have hfin' := rangeProd_mat_add_le Z (Nat.zero_le _) hend s (p.selDst (p.nsel - 1)) t
  rw [hsuf, add_zero] at hfin'
  exact hc.trans hfin'

end Upper

end

end MonoidProduct.BlockTriangular
