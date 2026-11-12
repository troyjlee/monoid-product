import MonoidProduct.Tropical.HiddenAtoms.Utri.HullMid

set_option linter.style.header false

/-!
# The paid saturated-block representation: macro-atoms and their sources

`hid:sources` of `square-root-products-and-optimization.tex`, for pure letters of width
`k + 4`: the semantic side.  The paid side is `MacroSearch`, `MacroPayload` and
`MacroLocator`; the final hidden OR is `MacroOr`.

* `IsLastHull A L τ x q`: `q` is the hull with the largest left end.  Every node of the tree
  lies in `[lo, lo + 2^D)`, so `lastHull` on that window finds it (`lastHull_root_eq_some_iff`),
  and reports `none` exactly when there is no hull at all (`lastHull_root_eq_none_iff`).
* `nhi_le_center_iff`, `center_lt_nlo_iff`: for a node with a nonempty word and its
  whole-atom span `[f, e)`, an atom is centered at or after the node's right end exactly when
  it starts at or after `e`, and centered before the node's left end exactly when it stops at
  or before `f`.  These convert center windows between hulls into whole-atom gaps.
* Hull geometry: `two_mul_nmid` (exact midpoints), `nlo_lt_nmid`, `nmid_lt_hi`,
  `nhi_le_nlo_of_nmid_lt` (hulls are ordered by their midpoints).
* `preHulls A L τ q x`: the hulls lying wholly left of `q`; when `q` is the last hull these
  are all other hulls (`mem_preHulls_iff`).  They are the unknown hulls of the manuscript; `q`
  is the excluded last hull `H_s`.
* `mbd`: the macro boundaries, the host ends and the midpoints of the hulls left of `q`;
  `macroBase` is the boundary partition and `macroPart` the macro-atom partition of the same
  host, with the capped source word as payload.
* `srcEnd A L τ q x m`: the right end `nhi H` of the hull `H` left of `q` with midpoint `m`,
  and `m` itself at the host ends.  `source A L τ q x s` (`hid:source-map`) is the
  center-assigned word from the source end of the macro boundary `s` to the source end of the
  next macro boundary.  For a macro-atom `[m_{i-1}, m_i)` between the midpoints of two hulls
  `H_{i-1}`, `H_i` it is the word of the atoms after `H_{i-1}` through `H_i`, i.e. the
  manuscript's `(e_{i-1}, e_i]`; the first source starts at the host's left end, and the last
  source runs to the host's right end and contains `q` and the hull-free tail.
* `product_eq_sources`: on an input whose last hull is `q`, the whole word is the ordered
  product of the source words of the macro-atoms.  `sat_source`: every source word is
  saturated, since it contains the complete word of a hull.
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.HiddenAtoms.NeighborOr
open MonoidProduct.Tropical.CappedProduct

/-! ## The last hull -/

section LastHull

variable {k D : ℕ} {X P : Type} (A : Partition X P) (L : ℕ × ℕ × P → TMat (k + 4)) (τ : ℝ)

/-- **`q` is the last hull** of the input: a hull with the largest left end. -/
def IsLastHull (x : X) (q : DyadicNode D) : Prop :=
  IsHull A L τ x q ∧ ∀ v : DyadicNode D, IsHull A L τ x v → nlo A v ≤ nlo A q

variable {A L τ} {x : X}

/-- The hulls of the window `[lo, lo + 2^D)` are all hulls. -/
private theorem so_mem_hullsIn_root {v : DyadicNode D} :
    v ∈ hullsIn A L τ x A.lo (A.lo + 2 ^ D) ↔ IsHull A L τ x v := by
  rw [mem_hullsIn]
  exact ⟨fun h => h.1, fun h => ⟨h, Nat.le_add_right _ _, nhi_le_of_le v⟩⟩

/-- Every node lies in `[lo, lo + 2^D)`, so the last hull of that window is the last hull. -/
theorem lastHull_root_eq_some_iff {q : DyadicNode D} :
    lastHull A L τ x A.lo (A.lo + 2 ^ D) = some q ↔ IsLastHull A L τ x q := by
  rw [lastHull_eq_some_iff, so_mem_hullsIn_root, IsLastHull]
  simp only [so_mem_hullsIn_root]

/-- The window `[lo, lo + 2^D)` has no hull exactly when the input has no hull. -/
theorem lastHull_root_eq_none_iff :
    lastHull (D := D) A L τ x A.lo (A.lo + 2 ^ D) = none ↔
      ∀ v : DyadicNode D, ¬ IsHull A L τ x v := by
  rw [lastHull_eq_none_iff, eq_empty_iff_forall_notMem]
  simp only [so_mem_hullsIn_root]

end LastHull

/-! ## Words around a node's span -/

section Span

variable {k D : ℕ} {X P : Type} {A : Partition X P} {x : X}

/-- **Atoms after a node's word**: an atom is centered at or after the node's right end
exactly when it starts at or after the end of the node's whole-atom span. -/
theorem nhi_le_center_iff {v : DyadicNode D} (hne : (nStarts A x v).Nonempty) {s : ℕ}
    (hs : s ∈ A.starts x) :
    (nhi A v : ℝ) ≤ A.center x s ↔ A.stop x ((nStarts A x v).max' hne) ≤ s := by
  obtain ⟨htS, htlo, hthi⟩ := mem_cStarts.1 ((nStarts A x v).max'_mem hne)
  constructor
  · intro h
    exact stop_le (mem_starts.1 hs).1 (lt_of_center_lt_center htS hs (hthi.trans_le h))
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have hts := (lt_stop (mem_starts.1 htS).2).trans_le h
    have hc := center_lt_center htS hs hts
    have hsmem : s ∈ nStarts A x v := by
      rw [nStarts, mem_cStarts]
      exact ⟨hs, htlo.trans hc.le, hlt⟩
    exact absurd ((nStarts A x v).le_max' s hsmem) (not_le.2 hts)

/-- **Atoms before a node's word**: an atom is centered before the node's left end exactly
when it stops at or before the start of the node's whole-atom span. -/
theorem center_lt_nlo_iff {v : DyadicNode D} (hne : (nStarts A x v).Nonempty) {s : ℕ}
    (hs : s ∈ A.starts x) :
    A.center x s < (nlo A v : ℝ) ↔ A.stop x s ≤ (nStarts A x v).min' hne := by
  obtain ⟨hfS, hflo, hfhi⟩ := mem_cStarts.1 ((nStarts A x v).min'_mem hne)
  constructor
  · intro h
    exact stop_le (mem_starts.1 hfS).1 (lt_of_center_lt_center hs hfS (h.trans_le hflo))
  · intro h
    by_contra hle
    rw [not_lt] at hle
    have hsf := (lt_stop (mem_starts.1 hs).2).trans_le h
    have hc := center_lt_center hs hfS hsf
    have hsmem : s ∈ nStarts A x v := by
      rw [nStarts, mem_cStarts]
      exact ⟨hs, hle, hc.trans hfhi⟩
    exact absurd ((nStarts A x v).min'_le s hsmem) (not_le.2 hsf)

end Span

/-! ## Hull geometry -/

section Geometry

variable {k D : ℕ} {X P : Type} {A : Partition X P} {L : ℕ × ℕ × P → TMat (k + 4)} {τ : ℝ}
  {x : X}

/-- The midpoint of a node of positive height is exact. -/
theorem two_mul_nmid (u : DyadicNode D) (h : 0 < u.height) :
    2 * nmid A u = 2 * nlo A u + len u := by
  have hc := (len_child u h).1
  rw [nmid, nhi_eq, ← hc]
  omega

/-- A hull's midpoint lies strictly inside it. -/
theorem nlo_lt_nmid (hL : ∀ w, IsPure (L w)) {u : DyadicNode D} (hu : IsHull A L τ x u) :
    nlo A u < nmid A u ∧ nmid A u < nhi A u := by
  have hp := hull_height_pos hL hu
  have h2 := two_mul_nmid (A := A) u hp
  have he := nhi_eq (A := A) u
  have hc := (len_child u hp).1
  have hpos := len_pos (u.left hp)
  omega

/-- A hull's midpoint lies inside the host: its right child has an atom. -/
theorem nmid_lt_hi (hL : ∀ w, IsPure (L w)) {u : DyadicNode D} (hu : IsHull A L τ x u) :
    nmid A u < A.hi := by
  have hp := hull_height_pos hL hu
  obtain ⟨t, ht⟩ := (hull_children_nonempty hL hu hp).2
  rw [nStarts, mem_cStarts] at ht
  obtain ⟨htS, htlo, -⟩ := ht
  rw [← nhi_left, nhi_left_eq_nmid] at htlo
  have h1 := center_lt_stop htS
  have h2 : (A.stop x t : ℝ) ≤ A.hi := by exact_mod_cast (stop_le_hi : A.stop x t ≤ A.hi)
  have h3 : (nmid A u : ℝ) < A.hi := by linarith
  exact_mod_cast h3

/-- **Hulls are ordered by their midpoints**: the earlier one ends before the later one starts. -/
theorem nhi_le_nlo_of_nmid_lt {u v : DyadicNode D} (hu : IsHull A L τ x u)
    (hv : IsHull A L τ x v) (h : nmid A u < nmid A v) : nhi A u ≤ nlo A v := by
  have hne : u ≠ v := by
    rintro rfl
    exact lt_irrefl _ h
  have hu1 := nlo_lt_nhi (A := A) u
  have hv1 := nlo_lt_nhi (A := A) v
  rcases hull_separated hu hv hne with h' | h'
  · exact h'
  · unfold nmid at h
    omega

/-- Distinct hulls have distinct midpoints. -/
private theorem so_eq_of_nmid_eq {u v : DyadicNode D} (hu : IsHull A L τ x u)
    (hv : IsHull A L τ x v) (h : nmid A u = nmid A v) : u = v := by
  by_contra hne
  have hu1 := nlo_lt_nhi (A := A) u
  have hv1 := nlo_lt_nhi (A := A) v
  unfold nmid at h
  rcases hull_separated hu hv hne with h' | h' <;> omega

end Geometry

/-! ## Macro-atoms -/

section Macro

variable {k D : ℕ} {X P : Type} (A : Partition X P) (L : ℕ × ℕ × P → TMat (k + 4)) (τ : ℝ)
  (q : DyadicNode D)

open Classical in
/-- **The hulls left of `q`**: the hulls lying wholly to the left of `q`.  On an input whose
last hull is `q` these are all hulls other than `q` (`mem_preHulls_iff`). -/
noncomputable def preHulls (x : X) : Finset (DyadicNode D) :=
  univ.filter fun v => IsHull A L τ x v ∧ nhi A v ≤ nlo A q

/-- **The macro boundaries**: the host ends and the midpoints of the hulls left of `q` (those
not beyond the host; on actual inputs that is all of them). -/
noncomputable def mbd (x : X) : Finset ℕ :=
  insert A.lo (insert A.hi (((preHulls A L τ q x).image (nmid A)).filter fun t => t ≤ A.hi))

theorem mbd_subset (x : X) : mbd A L τ q x ⊆ Icc A.lo A.hi := by
  intro t ht
  rw [mbd, mem_insert, mem_insert, mem_filter, mem_image] at ht
  rw [mem_Icc]
  rcases ht with rfl | rfl | ⟨⟨v, -, rfl⟩, hle⟩
  · exact ⟨le_rfl, A.lo_le_hi⟩
  · exact ⟨A.lo_le_hi, le_rfl⟩
  · refine ⟨?_, hle⟩
    have := v.lo_lt_hi
    simp only [nmid, nlo, nhi]
    omega

/-- The boundary partition of the macro-atoms (payloads are attached in `macroPart`). -/
noncomputable def macroBase : Partition X Unit where
  lo := A.lo
  hi := A.hi
  lo_le_hi := A.lo_le_hi
  bd := mbd A L τ q
  lo_mem _ := mem_insert_self _ _
  hi_mem _ := mem_insert_of_mem (mem_insert_self _ _)
  bd_subset := mbd_subset A L τ q
  pay _ _ := ()

open Classical in
/-- **The source end** of a macro boundary `m`: the right end `nhi H` of the hull `H` left of
`q` with midpoint `m`, and `m` itself at the host ends. -/
noncomputable def srcEnd (x : X) (m : ℕ) : ℕ :=
  max m (((preHulls A L τ q x).filter fun v => nmid A v = m).sup (nhi A))

/-- **The source word** of the macro-atom starting at the boundary `s` (`hid:source-map`): the
center-assigned word from the source end of `s` to the source end of the next macro
boundary. -/
noncomputable def source (x : X) (s : ℕ) : TMat (k + 4) :=
  cprod A L (srcEnd A L τ q x s) (srcEnd A L τ q x ((macroBase A L τ q).stop x s)) x

/-- **The macro-atom partition**: the host with the macro boundaries; the payload of a
macro-atom is its capped source word. -/
noncomputable def macroPart : Partition X (TMat (k + 4)) where
  lo := A.lo
  hi := A.hi
  lo_le_hi := A.lo_le_hi
  bd := mbd A L τ q
  lo_mem := (macroBase A L τ q).lo_mem
  hi_mem := (macroBase A L τ q).hi_mem
  bd_subset := mbd_subset A L τ q
  pay x s := cap τ (source A L τ q x s)

variable {A L τ q} {x : X}

theorem macroPart_stop (p : ℕ) : (macroPart A L τ q).stop x p = (macroBase A L τ q).stop x p :=
  rfl

theorem macroPart_pay (s : ℕ) : (macroPart A L τ q).pay x s = cap τ (source A L τ q x s) :=
  rfl

theorem mem_preHulls {v : DyadicNode D} :
    v ∈ preHulls A L τ q x ↔ IsHull A L τ x v ∧ nhi A v ≤ nlo A q := by
  simp only [preHulls, mem_filter, mem_univ, true_and]

/-- On an input whose last hull is `q`, the hulls left of `q` are the hulls other than `q`. -/
theorem mem_preHulls_iff (hq : IsLastHull A L τ x q) {v : DyadicNode D} :
    v ∈ preHulls A L τ q x ↔ IsHull A L τ x v ∧ v ≠ q := by
  rw [mem_preHulls]
  have hq1 := nlo_lt_nhi (A := A) q
  constructor
  · rintro ⟨hv, hle⟩
    refine ⟨hv, ?_⟩
    rintro rfl
    omega
  · rintro ⟨hv, hne⟩
    refine ⟨hv, ?_⟩
    have hmax := hq.2 v hv
    rcases hull_separated hv hq.1 hne with h | h
    · exact h
    · omega

theorem mem_mbd {t : ℕ} :
    t ∈ mbd A L τ q x ↔
      t = A.lo ∨ t = A.hi ∨ ((∃ v ∈ preHulls A L τ q x, nmid A v = t) ∧ t ≤ A.hi) := by
  rw [mbd, mem_insert, mem_insert, mem_filter, mem_image]

/-- The last hull starts inside the host. -/
private theorem so_nlo_lt_hi (hL : ∀ w, IsPure (L w)) (hq : IsHull A L τ x q) :
    nlo A q < A.hi :=
  (nlo_lt_nmid hL hq).1.trans (nmid_lt_hi hL hq)

/-- A source end is at least the boundary. -/
private theorem so_le_srcEnd (m : ℕ) : m ≤ srcEnd A L τ q x m :=
  le_max_left _ _

theorem srcEnd_lo (hL : ∀ w, IsPure (L w)) : srcEnd A L τ q x A.lo = A.lo := by
  unfold srcEnd
  refine max_eq_left (Finset.sup_le fun v hv => ?_)
  rw [mem_filter, mem_preHulls] at hv
  have h1 := (nlo_lt_nmid hL hv.1.1).1
  have h2 : A.lo ≤ nlo A v := Nat.le_add_right _ _
  omega

theorem srcEnd_hi (hL : ∀ w, IsPure (L w)) (hq : IsHull A L τ x q) :
    srcEnd A L τ q x A.hi = A.hi := by
  have hqhi := so_nlo_lt_hi hL hq
  unfold srcEnd
  refine max_eq_left (Finset.sup_le fun v hv => ?_)
  rw [mem_filter, mem_preHulls] at hv
  have := (nlo_lt_nmid hL hv.1.1).2
  omega

theorem srcEnd_nmid {v : DyadicNode D} (hv : v ∈ preHulls A L τ q x) :
    srcEnd A L τ q x (nmid A v) = nhi A v := by
  have hv' := mem_preHulls.1 hv
  have hvlt := nlo_lt_nhi (A := A) v
  unfold srcEnd
  apply le_antisymm
  · refine max_le ?_ (Finset.sup_le fun w hw => ?_)
    · unfold nmid
      omega
    · rw [mem_filter, mem_preHulls] at hw
      rw [so_eq_of_nmid_eq hw.1.1 hv'.1 hw.2]
  · exact le_max_of_le_right (Finset.le_sup (f := nhi A) (mem_filter.2 ⟨hv, rfl⟩))

/-- The midpoint of a hull left of `q` lies below `q`'s midpoint. -/
theorem nmid_lt_nmid_of_mem_preHulls {v : DyadicNode D} (hv : v ∈ preHulls A L τ q x) :
    nmid A v < nmid A q := by
  have hv' := (mem_preHulls.1 hv).2
  have h1 := nlo_lt_nhi (A := A) v
  have h2 := nlo_lt_nhi (A := A) q
  unfold nmid
  omega

/-- The midpoint of a hull left of `q` is a macro boundary. -/
theorem nmid_mem_mbd (hL : ∀ w, IsPure (L w)) {v : DyadicNode D}
    (hv : v ∈ preHulls A L τ q x) : nmid A v ∈ mbd A L τ q x := by
  rw [mem_mbd]
  exact Or.inr (Or.inr ⟨⟨v, hv, rfl⟩, (nmid_lt_hi hL (mem_preHulls.1 hv).1).le⟩)

/-- The source ends are monotone on the macro boundaries. -/
private theorem so_srcEnd_mono (hL : ∀ w, IsPure (L w)) (hq : IsHull A L τ x q) {b b' : ℕ}
    (hb : b ∈ mbd A L τ q x) (hb' : b' ∈ mbd A L τ q x) (h : b ≤ b') :
    srcEnd A L τ q x b ≤ srcEnd A L τ q x b' := by
  have hb'hi := (mem_Icc.1 (mbd_subset A L τ q x hb')).2
  rcases mem_mbd.1 hb with rfl | rfl | ⟨⟨v, hv, rfl⟩, -⟩
  · rw [srcEnd_lo hL]
    exact h.trans (so_le_srcEnd b')
  · rw [show b' = A.hi by omega]
  · have hv' := mem_preHulls.1 hv
    rw [srcEnd_nmid hv]
    rcases mem_mbd.1 hb' with rfl | rfl | ⟨⟨w, hw, rfl⟩, -⟩
    · have h1 := (nlo_lt_nmid hL hv'.1).1
      have h2 : A.lo ≤ nlo A v := Nat.le_add_right _ _
      omega
    · rw [srcEnd_hi hL hq]
      exact hv'.2.trans (so_nlo_lt_hi hL hq).le
    · rw [srcEnd_nmid hw]
      have hw' := mem_preHulls.1 hw
      rcases h.lt_or_eq with hlt | heq
      · exact (nhi_le_nlo_of_nmid_lt hv'.1 hw'.1 hlt).trans (nlo_lt_nhi w).le
      · rw [so_eq_of_nmid_eq hv'.1 hw'.1 heq]

/-- **The telescoping of the sources** from a macro boundary `b` to the host's right end. -/
private theorem so_tele (hL : ∀ w, IsPure (L w)) (hq : IsHull A L τ x q) (n : ℕ) :
    ∀ b ∈ mbd A L τ q x, A.hi - b = n →
      lprod ((atomList (macroPart A L τ q) x (b, A.hi)).map (source A L τ q x)) =
        cprod A L (srcEnd A L τ q x b) (srcEnd A L τ q x A.hi) x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro b hb hn
  have hhi : A.hi ∈ mbd A L τ q x := mem_insert_of_mem (mem_insert_self _ _)
  have hbhi : b ≤ A.hi := (mem_Icc.1 (mbd_subset A L τ q x hb)).2
  rcases hbhi.lt_or_eq with hlt | rfl
  · have hbs : b ∈ (macroPart A L τ q).starts x := mem_starts.2 ⟨hb, hlt⟩
    obtain ⟨htB, hbt⟩ := stop_mem (A := macroPart A L τ q) (x := x) (p := b) hlt
    have hthi : (macroPart A L τ q).stop x b ≤ A.hi := stop_le_hi
    have hsplit : atomList (macroPart A L τ q) x (b, A.hi) =
        b :: atomList (macroPart A L τ q) x ((macroPart A L τ q).stop x b, A.hi) := by
      unfold atomList
      rw [Unitriangular.subStarts_split (u := (b, A.hi)) hbt.le hthi, subStarts_atom hbs,
        sort_union_of_lt, sort_singleton]
      · rfl
      · intro a ha c hc
        rw [mem_singleton] at ha
        rw [mem_subStarts] at hc
        omega
    rw [hsplit, List.map_cons, lprod_cons,
      ih (A.hi - (macroPart A L τ q).stop x b) (by omega) _ htB rfl]
    have h1 := so_srcEnd_mono hL hq hb htB hbt.le
    have h2 := so_srcEnd_mono hL hq htB hhi hthi
    rw [source, ← macroPart_stop,
      ← cprod_split L (by exact_mod_cast h1) (by exact_mod_cast h2)]
  · have he : subStarts (macroPart A L τ q) x (A.hi, A.hi) = ∅ := by
      ext s
      simp only [mem_subStarts, notMem_empty, iff_false]
      omega
    rw [atomList, he, sort_empty, List.map_nil, lprod_nil, cprod_of_empty L]
    rw [eq_empty_iff_forall_notMem]
    intro s hs
    rw [mem_cStarts] at hs
    linarith [hs.2.1, hs.2.2]

/-- **The sources tile the word** (`hid:source-map`): on an input whose last hull is `q`, the
whole word is the ordered product of the source words of the macro-atoms. -/
theorem product_eq_sources (hL : ∀ w, IsPure (L w)) (hq : IsLastHull A L τ x q) :
    product A L x =
      lprod ((atomList (macroPart A L τ q) x (A.lo, A.hi)).map (source A L τ q x)) := by
  rw [so_tele hL hq.1 _ A.lo (mem_insert_self _ _) rfl, srcEnd_lo hL, srcEnd_hi hL hq.1,
    product, cprod_eq_hprod L (A.lo_mem x) (A.hi_mem x)]

/-- A source end before a hull `w` ends before `w` starts. -/
private theorem so_srcEnd_le (hL : ∀ w, IsPure (L w)) {s : ℕ} (hs : s ∈ mbd A L τ q x)
    (hshi : s < A.hi) {w : DyadicNode D}
    (h : ∀ v ∈ preHulls A L τ q x, nmid A v = s → nhi A v ≤ nlo A w) :
    srcEnd A L τ q x s ≤ nlo A w := by
  rcases mem_mbd.1 hs with rfl | rfl | ⟨⟨v, hv, rfl⟩, -⟩
  · rw [srcEnd_lo hL]
    exact Nat.le_add_right _ _
  · omega
  · rw [srcEnd_nmid hv]
    exact h v hv rfl

/-- The word of `q` is its word cut at the host's right end. -/
private theorem so_cprod_cut (hL : ∀ w, IsPure (L w)) (hq : IsHull A L τ x q) :
    cprod A L (nlo A q) (nhi A q) x = cprod A L (nlo A q) ((min (nhi A q) A.hi : ℕ) : ℝ) x := by
  have h1 : nlo A q ≤ min (nhi A q) A.hi :=
    le_min (nlo_lt_nhi q).le (so_nlo_lt_hi hL hq).le
  rw [cprod_split L (m := ((min (nhi A q) A.hi : ℕ) : ℝ)) (by exact_mod_cast h1)
    (by exact_mod_cast min_le_left _ _), cprod_of_empty L (a := ((min (nhi A q) A.hi : ℕ) : ℝ)),
    tmul_tone]
  rw [eq_empty_iff_forall_notMem]
  intro s hs
  rw [mem_cStarts] at hs
  obtain ⟨hsS, hs1, hs2⟩ := hs
  have h3 := center_lt_stop hsS
  have h4 : (A.stop x s : ℝ) ≤ A.hi := by exact_mod_cast (stop_le_hi : A.stop x s ≤ A.hi)
  rw [Nat.cast_min] at hs1
  exact absurd hs1 (not_le.2 (lt_min hs2 (h3.trans_le h4)))

/-- **Every source word is saturated**: it contains the complete word of a hull (the hull at
its right boundary, or `q` for the last macro-atom). -/
theorem sat_source (hL : ∀ w, IsPure (L w)) (hq : IsLastHull A L τ x q) {s : ℕ}
    (hs : s ∈ (macroPart A L τ q).starts x) : Sat τ (source A L τ q x s) := by
  have hsB : s ∈ mbd A L τ q x := (mem_starts.1 hs).1
  have hshi : s < A.hi := (mem_starts.1 hs).2
  obtain ⟨htB, hst⟩ := stop_mem (A := macroPart A L τ q) (x := x) (p := s) hshi
  have hslo := (mem_Icc.1 (mbd_subset A L τ q x hsB)).1
  rw [source, ← macroPart_stop]
  rcases mem_mbd.1 htB with ht | ht | ⟨⟨w, hw, hwt⟩, -⟩
  · omega
  · rw [ht, srcEnd_hi hL hq.1]
    have hle := so_srcEnd_le hL hsB hshi (w := q) fun v hv _ => (mem_preHulls.1 hv).2
    have hsat : Sat τ (cprod A L (nlo A q) (nhi A q) x) := hq.1.1
    rw [so_cprod_cut hL hq.1] at hsat
    refine sat_cprod_mono hL τ (by exact_mod_cast hle)
      (by exact_mod_cast le_min (nlo_lt_nhi q).le (so_nlo_lt_hi hL hq.1).le)
      (by exact_mod_cast min_le_right _ _) hsat
  · have hw' := mem_preHulls.1 hw
    rw [← hwt, srcEnd_nmid hw]
    have hle := so_srcEnd_le hL hsB hshi (w := w) fun v hv hvs =>
      nhi_le_nlo_of_nmid_lt (mem_preHulls.1 hv).1 hw'.1 (by omega)
    exact sat_cprod_mono hL τ (by exact_mod_cast hle) (by exact_mod_cast (nlo_lt_nhi w).le)
      le_rfl hw'.1.1

end Macro

end MonoidProduct.HiddenAtoms.Unitriangular
