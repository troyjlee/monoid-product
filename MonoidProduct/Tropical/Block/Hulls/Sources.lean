import MonoidProduct.Tropical.Block.Hulls.Mid

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Canonical macroletters: delimiters, payloads and their class

The semantic side of the macroletter construction of `alg:section` of
[MS1] (the delimiters `alg:source-delimiters` and the
represented words).  The paid side (`alg:atom-access`) is not part of this file.

Everything is on the doubled lattice of `Mid.lean`: the tree of depth `D` covers the positions
`[0, 2^D)`, i.e. the ticks `[0, 2^(D+1))`, and the hull `H = [l, r)` has the tick midpoint
`dmid H = l + r`.  This is the manuscript's fixed factor-two rescaling of the half-integer
delimiters `x_i = (ℓ_i - 1 + r_i)/2` in its one-based right-closed convention.

* `IsLastHull a letter read x q`: `q` is the hull with the largest left end.  Every node lies in
  `[0, 2^D)`, so the paid `lastHull` of that window finds it (`lastHull_root_eq_some_iff`) and
  reports `none` exactly when there is no hull (`lastHull_root_eq_none_iff`); on the promise
  there is one (`exists_lastHull`).
* `preHulls a letter read q x`: the hulls lying wholly left of `q`; when `q` is the last hull
  these are all other hulls (`mem_preHulls_iff`).  `q` is the excluded last hull: its midpoint is
  replaced by the host end, as in the manuscript.
* `mbd`: the delimiters, the host ends `0`, `2^(D+1)` and the tick midpoints of the hulls left of
  `q`; `macroBase` is the boundary partition and `macroPart` the macroletter partition of the
  tick host `[0, 2^(D+1))`.
* `srcEnd a letter read q x m`: the position where the word represented by the delimiter `m`
  ends: the right end of the hull with tick midpoint `m`, `0` at `0`, and `2^D` at `2^(D+1)`.
  `source a letter read q x s`: the weighted product of the positions from `srcEnd` of the
  delimiter `s` to `srcEnd` of the next delimiter.  For an atom between the midpoints of the
  hulls `H_{i-1}`, `H_i` this is the manuscript's `Z_i`, the product of `(r_{i-1}, r_i]`; the first
  macroletter starts at position `0`, and the last one runs to `2^D` and contains `q` and the
  hull-free final tail.
* `macroWord`: the macroletters in order.  `macroWord_prod`: they multiply to the whole padded
  word.  `class_source`: on the promise, every macroletter's diagonal tuple lies in the class
  (it contains a whole hull).  `srcSpan_le_mass`: the represented word of an atom is at most as
  long as the atom's tick mass.
-/

namespace MonoidProduct.BlockTriangular.Hulls

open Finset MonoidProduct.HiddenAtoms MonoidProduct.HiddenAtoms.Partition

/-! ## The last hull -/

section LastHull

variable {V : Type} [Monoid V] [DecidableEq V]
    {W : Type} [Monoid W] [Fintype W] [DecidableEq W] [cfg : HullProjection V W]
    {S X : Type} {n D : ℕ}
variable (a : W) (letter : S → V) (read : X → Fin n → S)

/-- **`q` is the last hull** of the input: a hull with the largest left end. -/
def IsLastHull (x : X) (q : DyadicNode D) : Prop :=
  IsHull a letter read x q ∧ ∀ v : DyadicNode D, IsHull a letter read x v → v.lo ≤ q.lo

variable {a letter read} {x : X}

/-- The hulls of the window `[0, 2^D)` are all hulls. -/
private theorem so_mem_hullsIn_root {v : DyadicNode D} :
    v ∈ hullsIn a letter read x 0 (2 ^ D) ↔ IsHull a letter read x v := by
  rw [mem_hullsIn]
  exact ⟨fun h => h.1, fun h => ⟨h, Nat.zero_le _, v.hi_le_length⟩⟩

theorem lastHull_root_eq_some_iff {q : DyadicNode D} :
    lastHull a letter read x 0 (2 ^ D) = some q ↔ IsLastHull a letter read x q := by
  rw [lastHull_eq_some_iff, so_mem_hullsIn_root, IsLastHull]
  simp only [so_mem_hullsIn_root]

theorem lastHull_root_eq_none_iff :
    lastHull (D := D) a letter read x 0 (2 ^ D) = none ↔
      ∀ v : DyadicNode D, ¬ IsHull a letter read x v := by
  rw [lastHull_eq_none_iff, eq_empty_iff_forall_notMem]
  simp only [so_mem_hullsIn_root]

/-- **There is a last hull**, on the promise. -/
theorem exists_lastHull (hx : InClass a letter read x) (hD : n ≤ 2 ^ D) :
    ∃ q : DyadicNode D, IsLastHull a letter read x q := by
  obtain ⟨u, hu⟩ := exists_hull hx hD
  cases h : lastHull (D := D) a letter read x 0 (2 ^ D) with
  | none => exact absurd hu (lastHull_root_eq_none_iff.1 h u)
  | some q => exact ⟨q, lastHull_root_eq_some_iff.1 h⟩

/-- Distinct hulls are ordered by their tick midpoints. -/
theorem hi_le_lo_of_dmid_lt {u v : DyadicNode D} (hu : IsHull a letter read x u)
    (hv : IsHull a letter read x v) (h : dmid u < dmid v) : u.hi ≤ v.lo := by
  have hne : u ≠ v := by
    rintro rfl
    exact lt_irrefl _ h
  have hu1 := u.lo_lt_hi
  have hv1 := v.lo_lt_hi
  have hdu : dmid u = u.lo + u.hi := rfl
  have hdv : dmid v = v.lo + v.hi := rfl
  rcases hull_separated hu hv hne with h' | h'
  · exact h'
  · omega

end LastHull

/-! ## Delimiters and macroletters -/

section Macro

variable {V : Type} [Monoid V] [DecidableEq V]
    {W : Type} [Monoid W] [Fintype W] [DecidableEq W] [cfg : HullProjection V W]
    {S X : Type} {n D : ℕ}
variable (a : W) (letter : S → V) (read : X → Fin n → S) (q : DyadicNode D)

open Classical in
/-- The hulls lying wholly left of `q`. -/
noncomputable def preHulls (x : X) : Finset (DyadicNode D) :=
  univ.filter fun v => IsHull a letter read x v ∧ v.hi ≤ q.lo

/-- **The delimiters** (`alg:source-delimiters`, doubled): the tick host ends and the tick
midpoints of the hulls left of `q`. -/
noncomputable def mbd (x : X) : Finset ℕ :=
  insert 0 (insert (2 ^ (D + 1)) ((preHulls a letter read q x).image dmid))

theorem mbd_subset (x : X) : mbd a letter read q x ⊆ Icc 0 (2 ^ (D + 1)) := by
  intro t ht
  rw [mbd, mem_insert, mem_insert, mem_image] at ht
  rw [mem_Icc]
  rcases ht with rfl | rfl | ⟨v, -, rfl⟩
  · exact ⟨le_rfl, Nat.zero_le _⟩
  · exact ⟨Nat.zero_le _, le_rfl⟩
  · refine ⟨Nat.zero_le _, ?_⟩
    have h1 := (dmid_mem v).2
    have h2 := v.hi_le_length
    rw [pow_succ]
    omega

/-- **The delimiter partition** of the tick host `[0, 2^(D+1))`. -/
noncomputable def macroBase : Partition X Unit where
  lo := 0
  hi := 2 ^ (D + 1)
  lo_le_hi := Nat.zero_le _
  bd := mbd a letter read q
  lo_mem _ := mem_insert_self _ _
  hi_mem _ := mem_insert_of_mem (mem_insert_self _ _)
  bd_subset := mbd_subset a letter read q
  pay _ _ := ()

open Classical in
/-- **The source end** of a delimiter `m`: the right end of the hull left of `q` with tick
midpoint `m`; `0` at `0` and `2^D` at `2^(D+1)`. -/
noncomputable def srcEnd (x : X) (m : ℕ) : ℕ :=
  max (m / 2) (((preHulls a letter read q x).filter fun v => dmid v = m).sup DyadicNode.hi)

/-- **The macroletter** of the atom starting at the delimiter `s`: the weighted product of the
positions from the source end of `s` to the source end of the next delimiter. -/
noncomputable def source (x : X) (s : ℕ) : V :=
  wprod letter read x (srcEnd a letter read q x s)
    (srcEnd a letter read q x ((macroBase a letter read q).stop x s))

/-- **The macroletter partition**: the tick host with the delimiters; the payload of an atom is
its macroletter. -/
noncomputable def macroPart : Partition X V where
  lo := 0
  hi := 2 ^ (D + 1)
  lo_le_hi := Nat.zero_le _
  bd := mbd a letter read q
  lo_mem := (macroBase a letter read q).lo_mem
  hi_mem := (macroBase a letter read q).hi_mem
  bd_subset := mbd_subset a letter read q
  pay := source a letter read q

/-- **The macroletter word**: the macroletters of the atoms, in order. -/
noncomputable def macroWord (x : X) : List V :=
  (Unitriangular.atomList (macroPart a letter read q) x (0, 2 ^ (D + 1))).map
    (source a letter read q x)

variable {a letter read q} {x : X}

theorem macroPart_stop (p : ℕ) :
    (macroPart a letter read q).stop x p = (macroBase a letter read q).stop x p :=
  rfl

theorem macroPart_pay (s : ℕ) :
    (macroPart a letter read q).pay x s = source a letter read q x s :=
  rfl

theorem mem_preHulls {v : DyadicNode D} :
    v ∈ preHulls a letter read q x ↔ IsHull a letter read x v ∧ v.hi ≤ q.lo := by
  simp only [preHulls, mem_filter, mem_univ, true_and]

/-- On an input whose last hull is `q`, the hulls left of `q` are the hulls other than `q`. -/
theorem mem_preHulls_iff (hq : IsLastHull a letter read x q) {v : DyadicNode D} :
    v ∈ preHulls a letter read q x ↔ IsHull a letter read x v ∧ v ≠ q := by
  rw [mem_preHulls]
  have hq1 := q.lo_lt_hi
  constructor
  · rintro ⟨hv, hle⟩
    refine ⟨hv, ?_⟩
    rintro rfl
    omega
  · rintro ⟨hv, hne⟩
    refine ⟨hv, ?_⟩
    have hmax := hq.2 v hv
    have hv1 := v.lo_lt_hi
    rcases hull_separated hv hq.1 hne with h | h
    · exact h
    · omega

theorem mem_mbd {t : ℕ} :
    t ∈ mbd a letter read q x ↔
      t = 0 ∨ t = 2 ^ (D + 1) ∨ ∃ v ∈ preHulls a letter read q x, dmid v = t := by
  rw [mbd, mem_insert, mem_insert, mem_image]

/-- The midpoints of the hulls left of `q` lie before `q`'s own midpoint. -/
theorem dmid_lt_dmid_of_mem_preHulls {v : DyadicNode D} (hv : v ∈ preHulls a letter read q x) :
    dmid v < dmid q := by
  have hv' := (mem_preHulls.1 hv).2
  have h1 := v.lo_lt_hi
  have h2 := q.lo_lt_hi
  have hdv : dmid v = v.lo + v.hi := rfl
  have hdq : dmid q = q.lo + q.hi := rfl
  omega

/-- Distinct hulls have distinct tick midpoints. -/
private theorem so_eq_of_dmid_eq {u v : DyadicNode D} (hu : IsHull a letter read x u)
    (hv : IsHull a letter read x v) (h : dmid u = dmid v) : u = v := by
  by_contra hne
  have hu1 := u.lo_lt_hi
  have hv1 := v.lo_lt_hi
  have hdu : dmid u = u.lo + u.hi := rfl
  have hdv : dmid v = v.lo + v.hi := rfl
  rcases hull_separated hu hv hne with h' | h' <;> omega

theorem srcEnd_zero : srcEnd a letter read q x 0 = 0 := by
  unfold srcEnd
  rw [Nat.zero_div]
  refine le_antisymm (max_le le_rfl (Finset.sup_le fun v hv => ?_)) (Nat.zero_le _)
  obtain ⟨-, hv⟩ := mem_filter.1 hv
  have := (dmid_mem v).1
  omega

theorem srcEnd_top : srcEnd a letter read q x (2 ^ (D + 1)) = 2 ^ D := by
  unfold srcEnd
  have h2 : 2 ^ (D + 1) / 2 = 2 ^ D := by rw [pow_succ, Nat.mul_div_cancel _ two_pos]
  rw [h2]
  refine max_eq_left (Finset.sup_le fun v hv => ?_)
  obtain ⟨-, hv⟩ := mem_filter.1 hv
  have h3 := (dmid_mem v).2
  have h4 := v.hi_le_length
  rw [pow_succ] at hv
  omega

theorem srcEnd_dmid {v : DyadicNode D} (hv : v ∈ preHulls a letter read q x) :
    srcEnd a letter read q x (dmid v) = v.hi := by
  have hv' := mem_preHulls.1 hv
  have hvlt := (dmid_mem v).2
  unfold srcEnd
  apply le_antisymm
  · refine max_le (by omega) (Finset.sup_le fun w hw => ?_)
    rw [mem_filter, mem_preHulls] at hw
    rw [so_eq_of_dmid_eq hw.1.1 hv'.1 hw.2]
  · exact le_max_of_le_right (Finset.le_sup (f := DyadicNode.hi) (mem_filter.2 ⟨hv, rfl⟩))

/-- The source ends are monotone on the delimiters. -/
private theorem so_srcEnd_mono {b b' : ℕ} (hb : b ∈ mbd a letter read q x)
    (hb' : b' ∈ mbd a letter read q x) (h : b ≤ b') :
    srcEnd a letter read q x b ≤ srcEnd a letter read q x b' := by
  have hb'hi := (mem_Icc.1 (mbd_subset a letter read q x hb')).2
  rcases mem_mbd.1 hb with rfl | rfl | ⟨v, hv, rfl⟩
  · rw [srcEnd_zero]
    exact Nat.zero_le _
  · rw [show b' = 2 ^ (D + 1) by omega]
  · have hv' := mem_preHulls.1 hv
    rw [srcEnd_dmid hv]
    rcases mem_mbd.1 hb' with rfl | rfl | ⟨w, hw, rfl⟩
    · have := (dmid_mem v).1
      omega
    · rw [srcEnd_top]
      exact v.hi_le_length
    · rw [srcEnd_dmid hw]
      have hw' := mem_preHulls.1 hw
      rcases h.lt_or_eq with hlt | heq
      · exact (hi_le_lo_of_dmid_lt hv'.1 hw'.1 hlt).trans w.lo_lt_hi.le
      · rw [so_eq_of_dmid_eq hv'.1 hw'.1 heq]

/-- **The telescoping of the macroletters** from a delimiter `b` to the host's right end. -/
private theorem so_tele (N : ℕ) :
    ∀ b ∈ mbd a letter read q x, 2 ^ (D + 1) - b = N →
      ((Unitriangular.atomList (macroPart a letter read q) x (b, 2 ^ (D + 1))).map
          (source a letter read q x)).prod =
        wprod letter read x (srcEnd a letter read q x b)
          (srcEnd a letter read q x (2 ^ (D + 1))) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro b hb hN
  have hhi : 2 ^ (D + 1) ∈ mbd a letter read q x := mem_insert_of_mem (mem_insert_self _ _)
  have hbhi : b ≤ 2 ^ (D + 1) := (mem_Icc.1 (mbd_subset a letter read q x hb)).2
  rcases hbhi.lt_or_eq with hlt | rfl
  · have hbs : b ∈ (macroPart a letter read q).starts x := mem_starts.2 ⟨hb, hlt⟩
    obtain ⟨htB, hbt⟩ := stop_mem (A := macroPart a letter read q) (x := x) (p := b) hlt
    have hthi : (macroPart a letter read q).stop x b ≤ 2 ^ (D + 1) := stop_le_hi
    have hsplit : Unitriangular.atomList (macroPart a letter read q) x (b, 2 ^ (D + 1)) =
        b :: Unitriangular.atomList (macroPart a letter read q) x
          ((macroPart a letter read q).stop x b, 2 ^ (D + 1)) := by
      unfold Unitriangular.atomList
      rw [Unitriangular.subStarts_split (u := (b, 2 ^ (D + 1))) hbt.le hthi,
        Unitriangular.subStarts_atom hbs, Unitriangular.sort_union_of_lt, sort_singleton]
      · rfl
      · intro c hc d hd
        rw [mem_singleton] at hc
        rw [Unitriangular.mem_subStarts] at hd
        omega
    rw [hsplit, List.map_cons, List.prod_cons,
      ih (2 ^ (D + 1) - (macroPart a letter read q).stop x b) (by omega) _ htB rfl]
    have h1 := so_srcEnd_mono hb htB hbt.le
    have h2 := so_srcEnd_mono htB hhi hthi
    rw [source, ← macroPart_stop, wprod_split h1 h2]
  · have he : NeighborOr.subStarts (macroPart a letter read q) x
        (2 ^ (D + 1), 2 ^ (D + 1)) = ∅ := by
      ext s
      simp only [Unitriangular.mem_subStarts, notMem_empty, iff_false]
      omega
    rw [Unitriangular.atomList, he, sort_empty, List.map_nil, List.prod_nil]
    exact (rangeProd_self _ _).symm

/-- **The macroletters tile the padded word**: their ordered product is the weighted product
of the positions `[0, 2^D)`. -/
theorem macroWord_prod :
    (macroWord a letter read q x).prod = wprod letter read x 0 (2 ^ D) := by
  rw [macroWord, so_tele _ 0 (mem_insert_self _ _) rfl, srcEnd_zero, srcEnd_top]

/-- A source end before a hull `w` ends before `w` starts. -/
private theorem so_srcEnd_le {s : ℕ} (hs : s ∈ mbd a letter read q x) (hshi : s < 2 ^ (D + 1))
    {w : DyadicNode D} (h : ∀ v ∈ preHulls a letter read q x, dmid v = s → v.hi ≤ w.lo) :
    srcEnd a letter read q x s ≤ w.lo := by
  rcases mem_mbd.1 hs with rfl | rfl | ⟨v, hv, rfl⟩
  · rw [srcEnd_zero]
    exact Nat.zero_le _
  · omega
  · rw [srcEnd_dmid hv]
    exact h v hv rfl

/-- **Every macroletter lies in the class**, on the promise: it contains a whole hull (the hull
at its right delimiter, or `q` for the last atom). -/
theorem class_source (hx : InClass a letter read x) (hq : IsLastHull a letter read x q) {s : ℕ}
    (hs : s ∈ (macroPart a letter read q).starts x) :
    twoIdeal (HullProjection.project (source a letter read q x s)) = twoIdeal a := by
  have hsB : s ∈ mbd a letter read q x := (mem_starts.1 hs).1
  have hshi : s < 2 ^ (D + 1) := (mem_starts.1 hs).2
  obtain ⟨htB, hst⟩ := stop_mem (A := macroPart a letter read q) (x := x) (p := s) hshi
  rw [source, ← macroPart_stop, project_wprod]
  rcases mem_mbd.1 htB with ht | ht | ⟨w, hw, hwt⟩
  · omega
  · rw [ht, srcEnd_top]
    have hle := so_srcEnd_le hsB hshi (w := q) fun v hv _ => (mem_preHulls.1 hv).2
    exact class_of_contains_hull hx hq.1 hle q.hi_le_length
  · have hw' := mem_preHulls.1 hw
    rw [← hwt, srcEnd_dmid hw]
    have hle := so_srcEnd_le hsB hshi (w := w) fun v hv hvs =>
      hi_le_lo_of_dmid_lt (mem_preHulls.1 hv).1 hw'.1 (by omega)
    exact class_of_contains_hull hx hw'.1 hle le_rfl

/-- **The represented word is no longer than the atom**: the number of positions of a
macroletter is at most the tick mass of its atom. -/
theorem srcSpan_le_mass {s : ℕ} (hs : s ∈ (macroPart a letter read q).starts x) :
    srcEnd a letter read q x ((macroPart a letter read q).stop x s) -
        srcEnd a letter read q x s ≤ (macroPart a letter read q).mass x s := by
  have hsB : s ∈ mbd a letter read q x := (mem_starts.1 hs).1
  have hshi : s < 2 ^ (D + 1) := (mem_starts.1 hs).2
  obtain ⟨htB, hst⟩ := stop_mem (A := macroPart a letter read q) (x := x) (p := s) hshi
  rw [mass_of_mem (A := macroPart a letter read q) hsB]
  have hpow : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [pow_succ, mul_comm]
  generalize (macroPart a letter read q).stop x s = t at htB hst ⊢
  rcases mem_mbd.1 htB with rfl | rfl | ⟨w, hw, rfl⟩
  · omega
  · rw [srcEnd_top]
    rcases mem_mbd.1 hsB with rfl | rfl | ⟨v, hv, rfl⟩
    · rw [srcEnd_zero]
      omega
    · omega
    · rw [srcEnd_dmid hv]
      have h1 := v.hi_le_length
      have h2 := v.lo_lt_hi
      have hdv : dmid v = v.lo + v.hi := rfl
      omega
  · rw [srcEnd_dmid hw]
    have hdw : dmid w = w.lo + w.hi := rfl
    rcases mem_mbd.1 hsB with rfl | rfl | ⟨v, hv, rfl⟩
    · rw [srcEnd_zero]
      omega
    · omega
    · rw [srcEnd_dmid hv]
      have h1 := hi_le_lo_of_dmid_lt (mem_preHulls.1 hv).1 (mem_preHulls.1 hw).1 hst
      have h2 := v.lo_lt_hi
      have hdv : dmid v = v.lo + v.hi := rfl
      omega

end Macro

end MonoidProduct.BlockTriangular.Hulls
