import MonoidProduct.Tropical.Block.StreamUpper

set_option linter.style.header false

/-!
# From an optimal path to a stream pattern

The direction *entry ≤ objective* of `alg:stream-reduction`.  A block path
`h` from `s` to `t` through `Z₀ ⋯ Z_{m-1}` whose stays are all allowed changes
block at `u ≤ k - 1` positions `chgPos h 0 < ⋯ < chgPos h (u-1)`.  These
selections fall into clusters (`Tropical/Block/Clusters.lean`); the pattern
`pathPattern Z h` records the number and lengths of the clusters, the path's
states just before and just after every change, the diagonal labels of the
letters just after and just before every internal gap, and whether the path
changes block at the first letter or at the last.

* `pathPattern_valid`: the pattern is valid.  Its gap tests hold because the
  path stays inside one block across each gap with weight `0`, and the
  endpoint table evaluates the gap's diagonal product (`alg:gap-product`).
* `clusterVal_pathPattern`: placed at its true first position, each cluster's
  value is the sum of the path's entries at its changes; the letters around it
  pass their requirements.
* `tpathWeight_le_patternObjective`: the clusters' shifted indices
  `j_r = i_r - σ_r` are strictly increasing, so the path's weight is at most
  the pattern's objective.
-/

namespace MonoidProduct.BlockTriangular

open QuantumQueryComplexity Finset Clusters

noncomputable section

variable {cfg : BlockConfig}

section FromPath

variable {m : ℕ} (h : Fin (m + 1) → Fin cfg.d)

/-! ## Paths as sequences of states -/

/-- The state of a path after `i` letters (its last state beyond the end). -/
def pathAt (i : ℕ) : Fin cfg.d := h ⟨min i m, by omega⟩

lemma pathAt_of_le {i : ℕ} (hi : i ≤ m) : pathAt h i = h ⟨i, by omega⟩ := by
  simp only [pathAt, min_eq_left hi]

lemma pathAt_zero : pathAt h 0 = h 0 := by
  rw [pathAt_of_le h (Nat.zero_le m)]
  rfl

lemma pathAt_last : pathAt h m = h (Fin.last m) := by
  rw [pathAt_of_le h le_rfl]
  rfl

lemma pathAt_castSucc (i : Fin m) : h i.castSucc = pathAt h i := by
  rw [pathAt_of_le h i.isLt.le]
  rfl

lemma pathAt_succ (i : Fin m) : h i.succ = pathAt h (i + 1) := by
  rw [pathAt_of_le h i.isLt]
  rfl

/-- The number of block changes of the path. -/
abbrev nchg : ℕ := (bchanges cfg h).card

/-- The position of block change `q`, in increasing order. -/
def chgPos (q : ℕ) : ℕ :=
  if hq : q < nchg h then ((bchanges cfg h).orderEmbOfFin rfl ⟨q, hq⟩ : ℕ) else 0

lemma chgPos_of_lt {q : ℕ} (hq : q < nchg h) :
    chgPos h q = ((bchanges cfg h).orderEmbOfFin rfl ⟨q, hq⟩ : ℕ) := by
  rw [chgPos, dite_eq_left hq]

lemma chgPos_lt {q : ℕ} (hq : q < nchg h) : chgPos h q < m := by
  rw [chgPos_of_lt h hq]
  exact Fin.isLt _

lemma isSel_chgPos : IsSel (nchg h) (chgPos h) := fun q hq => by
  rw [chgPos_of_lt h (by omega), chgPos_of_lt h hq]
  exact ((bchanges cfg h).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self q))

lemma chgPos_mem {q : ℕ} (hq : q < nchg h) :
    (⟨chgPos h q, chgPos_lt h hq⟩ : Fin m) ∈ bchanges cfg h := by
  have := orderEmbOfFin_mem (bchanges cfg h) rfl ⟨q, hq⟩
  convert this using 1
  exact Fin.ext (chgPos_of_lt h hq)

lemma exists_chgPos {i : Fin m} (hi : i ∈ bchanges cfg h) : ∃ q < nchg h, chgPos h q = i := by
  have hi' : i ∈ Set.range ((bchanges cfg h).orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]
    exact hi
  obtain ⟨⟨q, hq⟩, hqi⟩ := hi'
  exact ⟨q, hq, by rw [chgPos_of_lt h hq, hqi]⟩

/-- No block change lies strictly between two consecutive changes, before the
first, or after the last. -/
lemma not_mem_bchanges_of_between {lo hi : ℕ} {i : Fin m} (hlo : lo ≤ (i : ℕ)) (hhi : (i : ℕ) < hi)
    (hsep : ∀ q < nchg h, chgPos h q < lo ∨ hi ≤ chgPos h q) : i ∉ bchanges cfg h := by
  intro hi'
  obtain ⟨q, hq, hqi⟩ := exists_chgPos h hi'
  rcases hsep q hq with h1 | h1 <;> omega

/-! ## Stays across a segment -/

variable (Z : Fin m → BlockLetter cfg) {s t : Fin cfg.d}

/-- **A segment without block changes**: across positions `[lo, hi)` with no
change, a block path whose stays are allowed stays in one block, and the
segment's product has entry `0` between its end states. -/
lemma segment_of_no_change (hh : h ∈ bpathMono cfg m s t)
    (hfeas : ∀ i ∉ bchanges cfg h, (Z i).mat (h i.castSucc) (h i.succ) = 0)
    {lo hi : ℕ} (hlh : lo ≤ hi) (hm : hi ≤ m)
    (hno : ∀ i : Fin m, lo ≤ (i : ℕ) → (i : ℕ) < hi → i ∉ bchanges cfg h) :
    cfg.blk (pathAt h lo) = cfg.blk (pathAt h hi) ∧
      (rangeProd Z lo hi).mat (pathAt h lo) (pathAt h hi) = 0 := by
  obtain ⟨-, -, hmono⟩ := mem_bpathMono.1 hh
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlh
  induction d with
  | zero =>
      refine ⟨rfl, ?_⟩
      rw [add_zero, rangeProd_self, BlockLetter.one_mat]
      simp [tone]
  | succ d ih =>
      obtain ⟨ihb, ihz⟩ := ih (by omega) (by omega) fun i h1 h2 => hno i h1 (by omega)
      set i : Fin m := ⟨lo + d, by omega⟩
      have hni := hno i (by simp only [i]; omega) (by simp only [i]; omega)
      have hstay := blk_eq_of_not_mem_bchanges hmono hni
      have hz := hfeas i hni
      rw [pathAt_castSucc h i, pathAt_succ h i] at hstay hz
      have hblk : cfg.blk (pathAt h lo) = cfg.blk (pathAt h (lo + (d + 1))) := by
        rw [ihb]
        exact hstay
      refine ⟨hblk, ?_⟩
      have hge : (0 : Trop) ≤ (rangeProd Z lo (lo + (d + 1))).mat (pathAt h lo)
          (pathAt h (lo + (d + 1))) := by
        rw [show lo + (d + 1) = lo + d + 1 by omega, rangeProd_succ_right Z (by omega),
          BlockLetter.mul_mat]
        refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun v =>
          (rangeProd Z lo (lo + d)).mat (pathAt h lo) v + (padAt Z (lo + d)).mat v
            (pathAt h (lo + d + 1))) (mem_univ (pathAt h (lo + d))))
        rw [ihz, padAt_of_lt Z (by omega)]
        change (0 : Trop) = 0 + (Z i).mat (pathAt h ↑i) (pathAt h (↑i + 1))
        rw [hz, add_zero]
      rcases (rangeProd Z lo (lo + (d + 1))).isBlockLetter.eq_zero_or_bot hblk with h0 | h0
      · exact h0
      · rw [h0] at hge
        exact absurd hge (by simp)

/-- **A block path with no change keeps its block.** -/
lemma blk_eq_of_nchg_eq_zero (hh : h ∈ bpathMono cfg m s t)
    (hfeas : ∀ i ∉ bchanges cfg h, (Z i).mat (h i.castSucc) (h i.succ) = 0) (h0 : nchg h = 0) :
    cfg.blk s = cfg.blk t := by
  obtain ⟨hs, ht, -⟩ := mem_bpathMono.1 hh
  have := (segment_of_no_change h Z hh hfeas (Nat.zero_le m) le_rfl fun i _ _ hi => by
    have : (bchanges cfg h).card = 0 := h0
    rw [card_eq_zero] at this
    rw [this] at hi
    exact absurd hi (Finset.notMem_empty _)).1
  rwa [pathAt_of_le h (Nat.zero_le m), pathAt_of_le h le_rfl, show (⟨0, _⟩ : Fin (m + 1)) = 0 from
    rfl, hs, show (⟨m, _⟩ : Fin (m + 1)) = Fin.last m from rfl, ht] at this

/-! ## The pattern of a path -/

lemma clen_le_nchg (r : ℕ) : Clusters.clen (nchg h) (chgPos h) r ≤ nchg h := by
  unfold Clusters.clen Clusters.fiber
  exact (card_filter_le _ _).trans (card_range _).le

/-- **The pattern of a block path**: its clusters of block changes, its states
just before and after each change, the diagonal labels of the letters just
after and just before each internal gap, and whether the first change is at
the first letter and the last change at the last letter. -/
def pathPattern (hk : nchg h < cfg.k) : Pattern cfg where
  nc := ⟨ncl (nchg h) (chgPos h), lt_of_le_of_lt ncl_le hk⟩
  len r := ⟨if (r : ℕ) < ncl (nchg h) (chgPos h) then Clusters.clen (nchg h) (chgPos h) r else 0,
    by
      split_ifs
      · exact lt_of_le_of_lt (clen_le_nchg h r) hk
      · exact cfg.k_pos⟩
  src q := pathAt h (chgPos h q)
  dst q := pathAt h (chgPos h q + 1)
  gapR r := BlockLetter.diagHom (padAt Z (chgPos h (Clusters.cstart (nchg h) (chgPos h) r +
    Clusters.clen (nchg h) (chgPos h) r - 1) + 1))
  gapL r := BlockLetter.diagHom
    (padAt Z (chgPos h (Clusters.cstart (nchg h) (chgPos h) (r + 1)) - 1))
  pre := decide (chgPos h 0 = 0)
  suf := decide (chgPos h (nchg h - 1) + 1 = m)

variable (hk : nchg h < cfg.k)

lemma ncl_lt_k (hk : nchg h < cfg.k) : ncl (nchg h) (chgPos h) < cfg.k :=
  lt_of_le_of_lt ncl_le hk

lemma pathPattern_nc : ((pathPattern h Z hk).nc : ℕ) = ncl (nchg h) (chgPos h) := rfl

lemma pathPattern_clen {r : ℕ} (hr : r < ncl (nchg h) (chgPos h)) :
    (pathPattern h Z hk).clen r = Clusters.clen (nchg h) (chgPos h) r := by
  have hrk : r < cfg.k := lt_trans hr (ncl_lt_k h hk)
  simp only [Pattern.clen, dite_eq_left hrk, pathPattern, ite_eq_left hr]

lemma pathPattern_cstart (hu : 0 < nchg h) {r : ℕ} (hr : r < ncl (nchg h) (chgPos h)) :
    (pathPattern h Z hk).cstart r = Clusters.cstart (nchg h) (chgPos h) r := by
  rw [Pattern.cstart, cstart_eq_sum (isSel_chgPos h) hu r hr]
  refine sum_congr rfl fun r' hr' => pathPattern_clen h Z hk ?_
  rw [mem_range] at hr'
  omega

lemma pathPattern_nsel (hu : 0 < nchg h) : (pathPattern h Z hk).nsel = nchg h := by
  rw [Pattern.nsel, pathPattern_nc, Pattern.cstart]
  refine (sum_congr rfl fun r' hr' => pathPattern_clen h Z hk ?_).trans
    (sum_clen (isSel_chgPos h) hu)
  rwa [mem_range] at hr'

lemma pathPattern_selSrc {q : ℕ} (hq : q < cfg.k) :
    (pathPattern h Z hk).selSrc q = pathAt h (chgPos h q) := by
  simp only [Pattern.selSrc, dite_eq_left hq, pathPattern]

lemma pathPattern_selDst {q : ℕ} (hq : q < cfg.k) :
    (pathPattern h Z hk).selDst q = pathAt h (chgPos h q + 1) := by
  simp only [Pattern.selDst, dite_eq_left hq, pathPattern]

lemma pathPattern_rlab {r : ℕ} (hr : r < cfg.k) :
    (pathPattern h Z hk).rlab r = BlockLetter.diagHom (padAt Z (chgPos h
      (Clusters.cstart (nchg h) (chgPos h) r + Clusters.clen (nchg h) (chgPos h) r - 1) + 1)) := by
  simp only [Pattern.rlab, dite_eq_left hr, pathPattern]

lemma pathPattern_llab {r : ℕ} (hr : r < cfg.k) :
    (pathPattern h Z hk).llab r = BlockLetter.diagHom (padAt Z
      (chgPos h (Clusters.cstart (nchg h) (chgPos h) (r + 1)) - 1)) := by
  simp only [Pattern.llab, dite_eq_left hr, pathPattern]

/-- Selection positions are monotone. -/
lemma chgPos_le {q q' : ℕ} (hqq : q ≤ q') (hq' : q' < nchg h) : chgPos h q ≤ chgPos h q' := by
  have := (isSel_chgPos h).add_le hqq hq'
  omega

/-! ## Gaps of the path -/

/-- The gap between clusters `r` and `r + 1`: nonempty, inside the word, and
free of block changes. -/
lemma gap_facts {r : ℕ} (hr : r + 1 < ncl (nchg h) (chgPos h)) :
    chgPos h (Clusters.cstart (nchg h) (chgPos h) r + Clusters.clen (nchg h) (chgPos h) r - 1) + 1
        < chgPos h (Clusters.cstart (nchg h) (chgPos h) (r + 1)) ∧
      chgPos h (Clusters.cstart (nchg h) (chgPos h) (r + 1)) < m ∧
      ∀ i : Fin m, chgPos h (Clusters.cstart (nchg h) (chgPos h) r +
          Clusters.clen (nchg h) (chgPos h) r - 1) + 1 ≤ (i : ℕ) →
        (i : ℕ) < chgPos h (Clusters.cstart (nchg h) (chgPos h) (r + 1)) → i ∉ bchanges cfg h := by
  have hsel := isSel_chgPos h
  have hsep := add_two_le_cstart_succ hsel hr
  have hcs := cstart_succ hsel hr
  have hcl := clen_pos (u := nchg h) (c := chgPos h) (r := r) (by omega)
  have hcl' := clen_pos (u := nchg h) (c := chgPos h) hr
  have hend := cstart_add_clen_le hsel (r + 1)
  refine ⟨by omega, chgPos_lt h (by omega), fun i h1 h2 => ?_⟩
  refine not_mem_bchanges_of_between h h1 h2 fun q hq => ?_
  rcases Nat.lt_or_ge q (Clusters.cstart (nchg h) (chgPos h) (r + 1)) with hq' | hq'
  · left
    have := chgPos_le h (q := q) (q' := Clusters.cstart (nchg h) (chgPos h) r +
      Clusters.clen (nchg h) (chgPos h) r - 1) (by omega) (by omega)
    omega
  · right
    exact chgPos_le h hq' hq

/-- Before the first change there is no change. -/
lemma prefix_no_change (i : Fin m) (hi : (i : ℕ) < chgPos h 0) : i ∉ bchanges cfg h :=
  not_mem_bchanges_of_between h (Nat.zero_le _) hi fun q hq =>
    Or.inr (chgPos_le h (Nat.zero_le q) hq)

/-- After the last change there is no change. -/
lemma suffix_no_change (i : Fin m) (hi : chgPos h (nchg h - 1) + 1 ≤ (i : ℕ)) :
    i ∉ bchanges cfg h :=
  not_mem_bchanges_of_between h hi i.isLt fun q hq =>
    Or.inl (Nat.lt_succ_of_le (chgPos_le h (by omega) (by omega)))

/-! ## Validity -/

variable {a : cfg.Diag}
  (hlet : ∀ i, twoIdeal (BlockLetter.diagHom (Z i)) = twoIdeal a)
  (htot : twoIdeal (BlockLetter.diagHom (blockProd Z)) = twoIdeal a)
  (hh : h ∈ bpathMono cfg m s t)
  (hfeas : ∀ i ∉ bchanges cfg h, (Z i).mat (h i.castSucc) (h i.succ) = 0)
  (hu : 0 < nchg h)
include hlet htot hh hfeas hu

/-- **The pattern of a path is valid.** -/
theorem pathPattern_valid : (pathPattern h Z hk).Valid a s t := by
  have hsel := isSel_chgPos h
  obtain ⟨hs, ht, -⟩ := mem_bpathMono.1 hh
  refine ⟨ncl_pos hu, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pathPattern_nsel h Z hk hu]
    exact hk
  · intro r hr
    rw [pathPattern_clen h Z hk hr]
    exact clen_pos hr
  · intro q hq
    rw [pathPattern_nsel h Z hk hu] at hq
    rw [pathPattern_selSrc h Z hk (lt_trans hq hk), pathPattern_selDst h Z hk (lt_trans hq hk)]
    have hmem := mem_bchanges.1 (chgPos_mem h hq)
    simpa only [pathAt_castSucc h, pathAt_succ h] using hmem
  · intro r hr e he
    rw [pathPattern_nc] at hr
    rw [pathPattern_clen h Z hk hr] at he
    rw [pathPattern_cstart h Z hk hu hr]
    have hend := cstart_add_clen_le hsel r
    rw [pathPattern_selDst h Z hk (by omega), pathPattern_selSrc h Z hk (by omega)]
    have h1 : Clusters.cstart (nchg h) (chgPos h) r + e ∈ fiber (nchg h) (chgPos h) r := by
      rw [mem_fiber_iff hsel]
      omega
    have h2 : Clusters.cstart (nchg h) (chgPos h) r + e + 1 ∈ fiber (nchg h) (chgPos h) r := by
      rw [mem_fiber_iff hsel]
      omega
    rw [succ_eq_of_mem_fiber hsel h1 h2]
  · intro r hr
    rw [pathPattern_nc] at hr
    obtain ⟨hlohi, him, hno⟩ := gap_facts h hr
    have hrk : r < cfg.k := lt_trans (by omega) (ncl_lt_k h hk)
    have hcs := cstart_succ hsel hr
    have hcl := clen_pos (u := nchg h) (c := chgPos h) (r := r) (by omega)
    have hend := cstart_add_clen_le hsel (r + 1)
    refine ⟨BlockLetter.diagHom (rangeProd Z (chgPos h (Clusters.cstart (nchg h) (chgPos h) r +
      Clusters.clen (nchg h) (chgPos h) r - 1) + 1)
        (chgPos h (Clusters.cstart (nchg h) (chgPos h) (r + 1)))), ?_, ?_⟩
    · rw [pathPattern_rlab h Z hk hrk, pathPattern_llab h Z hk hrk]
      exact endpoint_interval Z hlet htot hlohi him.le
    · rw [pathPattern_cstart h Z hk hu hr, pathPattern_selDst h Z hk (by omega),
        pathPattern_selSrc h Z hk (by omega)]
      have hidx : Clusters.cstart (nchg h) (chgPos h) (r + 1) - 1
          = Clusters.cstart (nchg h) (chgPos h) r + Clusters.clen (nchg h) (chgPos h) r - 1 := by
        omega
      rw [hidx]
      obtain ⟨hblk, hzero⟩ := segment_of_no_change h Z hh hfeas hlohi.le him.le hno
      rw [← mat_eq_diagMat _ hblk]
      exact hzero
  · intro hpre
    have h0 : chgPos h 0 = 0 := of_decide_eq_true hpre
    rw [pathPattern_selSrc h Z hk cfg.k_pos, h0, pathAt_of_le h (Nat.zero_le m)]
    exact hs.symm
  · intro hsuf
    have hm : chgPos h (nchg h - 1) + 1 = m := of_decide_eq_true hsuf
    rw [pathPattern_nsel h Z hk hu, pathPattern_selDst h Z hk (by omega), hm,
      pathAt_of_le h le_rfl]
    exact ht

/-! ## The clusters' values -/

/-- **Each cluster of the path, at its true position, is worth the path's
entries at its changes**; the letters around it pass their requirements. -/
theorem clusterVal_pathPattern {r : ℕ} (hr : r < ncl (nchg h) (chgPos h)) :
    clusterVal a s t (pathPattern h Z hk) r (firstLabel Z) (lastLabel Z) (letterAt Z)
        (((Clusters.cval (nchg h) (chgPos h) r : ℕ) : ℤ) + ((pathPattern h Z hk).cstart r : ℤ))
      = ∑ e ∈ range (Clusters.clen (nchg h) (chgPos h) r),
          (padAt Z (chgPos h (Clusters.cstart (nchg h) (chgPos h) r + e))).mat
            (pathAt h (chgPos h (Clusters.cstart (nchg h) (chgPos h) r + e)))
            (pathAt h (chgPos h (Clusters.cstart (nchg h) (chgPos h) r + e) + 1)) := by
  have hsel := isSel_chgPos h
  obtain ⟨hs, ht, -⟩ := mem_bpathMono.1 hh
  set cs := Clusters.cstart (nchg h) (chgPos h) r with hcs_def
  set cl := Clusters.clen (nchg h) (chgPos h) r with hcl_def
  set cv := Clusters.cval (nchg h) (chgPos h) r with hcv_def
  have hcs : (pathPattern h Z hk).cstart r = cs := pathPattern_cstart h Z hk hu hr
  have hcl : (pathPattern h Z hk).clen r = cl := pathPattern_clen h Z hk hr
  have hclpos : 0 < cl := clen_pos hr
  have hend : cs + cl ≤ nchg h := cstart_add_clen_le hsel r
  have hposE : ∀ e, e < cl → chgPos h (cs + e) = cv + cs + e := fun e he => by
    rw [eq_cval_add hsel ((mem_fiber_iff hsel (r := r)).2 ⟨by omega, by omega⟩)]
    omega
  have hlast : chgPos h (cs + cl - 1) = cv + cs + cl - 1 := by
    rw [show cs + cl - 1 = cs + (cl - 1) by omega, hposE (cl - 1) (by omega)]
    omega
  have hlastm : chgPos h (cs + cl - 1) < m := chgPos_lt h (by omega)
  have hfirst : chgPos h cs = cv + cs := by simpa using hposE 0 hclpos
  unfold clusterVal
  rw [hcs, hcl]
  rw [ite_eq_left]
  · refine sum_congr rfl fun e he => ?_
    rw [mem_range] at he
    have hpe := hposE e he
    have hpm : chgPos h (cs + e) < m := chgPos_lt h (by omega)
    rw [show ((cv : ℕ) : ℤ) + (cs : ℤ) + (e : ℤ) = ((chgPos h (cs + e) : ℕ) : ℤ) by
      rw [hpe]; push_cast; ring, letterAt_natCast Z hpm, optEntry_some,
      pathPattern_selSrc h Z hk (by omega), pathPattern_selDst h Z hk (by omega)]
  refine ⟨pathPattern_valid h Z hk hlet htot hh hfeas hu, ?_, ?_⟩
  · -- the letter before the cluster
    unfold Pattern.PredOK
    by_cases hr0 : r = 0
    · rw [ite_eq_left hr0]
      subst hr0
      have hcs0 : cs = 0 := cstart_zero
      rw [hcs0, add_zero] at hfirst
      change (if decide (chgPos h 0 = 0) = true then _ else _)
      by_cases hc0 : chgPos h 0 = 0
      · rw [decide_eq_true hc0, ite_eq_left rfl]
        have : ((cv : ℕ) : ℤ) + (cs : ℤ) - 1 = -1 := by rw [hcs0, ← hfirst, hc0]; norm_num
        rw [this]
        unfold letterAt
        rw [dite_eq_right]
        omega
      · rw [decide_eq_false hc0]
        simp only [Bool.false_eq_true, ite_false]
        have hc0m : chgPos h 0 < m := chgPos_lt h hu
        refine ⟨padAt Z (chgPos h 0 - 1), ?_, BlockLetter.diagHom (rangeProd Z 0 (chgPos h 0)),
          ?_, ?_⟩
        · rw [show ((cv : ℕ) : ℤ) + (cs : ℤ) - 1 = ((chgPos h 0 - 1 : ℕ) : ℤ) by
            rw [hcs0, ← hfirst]; push_cast [Nat.one_le_iff_ne_zero.2 hc0]; ring]
          exact letterAt_natCast Z (by omega)
        · exact endpoint_interval Z hlet htot (Nat.pos_of_ne_zero hc0) hc0m.le
        · obtain ⟨hblk, hzero⟩ := segment_of_no_change h Z hh hfeas (Nat.zero_le _) hc0m.le
            fun i _ hi => prefix_no_change h i hi
          rw [pathAt_zero h, hs] at hblk hzero
          rw [pathPattern_selSrc h Z hk cfg.k_pos, ← mat_eq_diagMat _ hblk]
          exact hzero
    · rw [ite_eq_right hr0]
      have hr1 : r - 1 + 1 = r := by omega
      have hcsr : cs = Clusters.cstart (nchg h) (chgPos h) (r - 1) +
          Clusters.clen (nchg h) (chgPos h) (r - 1) := by
        rw [hcs_def, ← cstart_succ hsel (by omega : r - 1 + 1 < _), hr1]
      have hclr := clen_pos (u := nchg h) (c := chgPos h) (r := r - 1) (by omega)
      have hcm : chgPos h cs < m := chgPos_lt h (by omega)
      refine ⟨padAt Z (chgPos h cs - 1), ?_, ?_⟩
      · rw [show ((cv : ℕ) : ℤ) + (cs : ℤ) - 1 = ((chgPos h cs - 1 : ℕ) : ℤ) by
          rw [hfirst]; push_cast [show 1 ≤ cv + cs by omega]; ring]
        exact letterAt_natCast Z (by omega)
      · rw [pathPattern_llab h Z hk (by have := ncl_lt_k h hk; omega), hr1]
  · -- the letter after the cluster
    unfold Pattern.SuccOK
    rw [pathPattern_nc]
    by_cases hrl : r + 1 = ncl (nchg h) (chgPos h)
    · rw [ite_eq_left hrl]
      have hu1 : cs + cl = nchg h := by
        have := cstart_last hsel hu
        rwa [show ncl (nchg h) (chgPos h) - 1 = r by omega] at this
      have hpos' :
          ((cv : ℕ) : ℤ) + (cs : ℤ) + (cl : ℤ) = ((chgPos h (nchg h - 1) + 1 : ℕ) : ℤ) := by
        rw [show nchg h - 1 = cs + cl - 1 by omega, hlast]
        push_cast [show 1 ≤ cv + cs + cl by omega]
        ring
      rw [hpos']
      change (if decide (chgPos h (nchg h - 1) + 1 = m) = true then _ else _)
      have hl := chgPos_lt h (q := nchg h - 1) (by omega)
      by_cases hcm : chgPos h (nchg h - 1) + 1 = m
      · rw [decide_eq_true hcm, ite_eq_left rfl, hcm]
        unfold letterAt
        rw [dite_eq_right]
        omega
      · rw [decide_eq_false hcm]
        simp only [Bool.false_eq_true, ite_false]
        refine ⟨padAt Z (chgPos h (nchg h - 1) + 1), letterAt_natCast Z (by omega),
          BlockLetter.diagHom (rangeProd Z (chgPos h (nchg h - 1) + 1) m), ?_, ?_⟩
        · exact endpoint_interval Z hlet htot (by omega) le_rfl
        · obtain ⟨hblk, hzero⟩ := segment_of_no_change h Z hh hfeas (by omega : _ ≤ m) le_rfl
            fun i hi _ => suffix_no_change h i hi
          rw [pathPattern_nsel h Z hk hu, pathPattern_selDst h Z hk (by omega)]
          rw [pathAt_last h, ht] at hblk hzero
          rw [mat_eq_diagMat _ hblk] at hzero
          exact hzero
    · rw [ite_eq_right hrl]
      have hr' : r + 1 < ncl (nchg h) (chgPos h) := by omega
      obtain ⟨hlohi, him, -⟩ := gap_facts h hr'
      rw [← hcs_def, ← hcl_def] at hlohi
      refine ⟨padAt Z (chgPos h (cs + cl - 1) + 1), ?_, ?_⟩
      · rw [show ((cv : ℕ) : ℤ) + (cs : ℤ) + (cl : ℤ) = ((chgPos h (cs + cl - 1) + 1 : ℕ) : ℤ) by
          rw [hlast]; push_cast [show 1 ≤ cv + cs + cl by omega]; ring]
        exact letterAt_natCast Z (by omega)
      · rw [pathPattern_rlab h Z hk (by have := ncl_lt_k h hk; omega)]

/-! ## The weight of the path -/

/-- **Entry ≤ objective, for one path**: the weight of a block path whose stays
are allowed is at most the objective of its pattern.  The clusters' shifted
indices `j_r = cval r` are strictly increasing and the cluster values add up
to the weight. -/
theorem tpathWeight_le_patternObjective :
    tpathWeight (fun j => (Z j).mat) id h ≤ patternObjective a s t (pathPattern h Z hk) Z := by
  have hsel := isSel_chgPos h
  rw [patternObjective_eq, tpathWeight_eq_sum_bchanges Z hfeas]
  set F : ℕ → Trop := fun i => (padAt Z i).mat (pathAt h i) (pathAt h (i + 1)) with hF
  -- the weight as a sum over the selections
  have h1 : ∑ i ∈ bchanges cfg h, (Z i).mat (h i.castSucc) (h i.succ)
      = ∑ q ∈ range (nchg h), F (chgPos h q) := by
    conv_lhs => rw [← image_orderEmbOfFin_univ (bchanges cfg h) rfl]
    rw [sum_image fun x _ y _ hxy => ((bchanges cfg h).orderEmbOfFin rfl).injective hxy,
      ← Fin.sum_univ_eq_sum_range (fun q => F (chgPos h q))]
    refine sum_congr rfl fun q _ => ?_
    rw [pathAt_castSucc h, pathAt_succ h, chgPos_of_lt h q.2]
    simp only [hF, Fin.eta]
    rw [padAt_of_lt Z (Fin.isLt _)]
  -- regrouped by clusters
  have h2 : ∑ q ∈ range (nchg h), F (chgPos h q)
      = ∑ r ∈ range (ncl (nchg h) (chgPos h)), ∑ e ∈ range (Clusters.clen (nchg h) (chgPos h) r),
          F (chgPos h (Clusters.cstart (nchg h) (chgPos h) r + e)) := by
    conv_lhs => rw [← sum_clen hsel hu]
    rw [sum_range_sum (Clusters.clen (nchg h) (chgPos h)) (fun q => F (chgPos h q))]
    refine sum_congr rfl fun r hr => sum_congr rfl fun e _ => ?_
    rw [cstart_eq_sum hsel hu r (mem_range.1 hr)]
  -- the strictly increasing shifted indices
  set J : Fin (pathPattern h Z hk).nc → Fin m := fun r =>
    ⟨Clusters.cval (nchg h) (chgPos h) r, by
      have hr : (r : ℕ) < ncl (nchg h) (chgPos h) := r.2
      have := eq_cval_add hsel (mem_fiber_first hsel hr)
      have := chgPos_lt h (q := Clusters.cstart (nchg h) (chgPos h) r)
        (by
          have := cstart_add_clen_le hsel r
          have := clen_pos (u := nchg h) (c := chgPos h) hr
          omega)
      omega⟩ with hJ_def
  have hJ : StrictMono J := fun r r' hrr => by
    simp only [hJ_def, Fin.mk_lt_mk]
    exact cval_lt_cval hrr r'.2
  refine le_trans (le_of_eq ?_) (le_orderedObjective _ hJ)
  rw [h1, h2, ← Fin.sum_univ_eq_sum_range (fun r =>
    ∑ e ∈ range (Clusters.clen (nchg h) (chgPos h) r),
    F (chgPos h (Clusters.cstart (nchg h) (chgPos h) r + e)))]
  refine sum_congr rfl fun r _ => ?_
  rw [clusterVal_pathPattern h Z hk hlet htot hh hfeas hu r.2]

end FromPath

end

end MonoidProduct.BlockTriangular
