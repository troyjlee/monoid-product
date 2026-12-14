import MonoidProduct.Tropical.Block.Hulls.Scan

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Capped hull-midpoint searches

The last assertion of `alg:hull-gap` of [MS1]: in a window
of length `O(R)`, the first or last intrinsic-hull midpoint among hulls of length `O(R)`.

Hull midpoints are half-integers when a hull is a single position.  They are made integral by
the fixed factor-two rescaling of the manuscript: on the doubled lattice the position `i`
occupies the ticks `[2i, 2i + 2)`, the node `u` the ticks `[2 u.lo, 2 u.hi)`, and its midpoint is
the tick `dmid u = u.lo + u.hi`, which lies strictly inside it for every node, leaves included.

* `coverHulls a letter read x p h`: the hulls of height at most `h` containing the position
  `p`; there is at most one (`card_coverHulls_le_one`), and `coverHull` returns it.
* `hasProfile_coverHull`: the nodes containing `p` form one ancestor chain; test the chain nodes
  of height at most `h` (a geometric sum), then the children of the lowest saturated one.
  Profile `40 A √(2^h)`.
* `midHulls a letter read x s t h`: the hulls of height at most `h` whose tick midpoint lies in
  the tick window `[s, t)`; `firstMid`, `lastMid` select the one with the least or greatest left
  end.
* `hasProfile_firstMid`, `hasProfile_lastMid`: for a tick window of length at most `2^(h+1)`, a
  hull with midpoint in the window lies in the position window `[⌈s/2⌉, ⌊t/2⌋)` (and then has
  height at most `h` automatically), or contains the position `(s-1)/2`, or contains the
  position `(t-1)/2`.  The first (last) hull of the position window and the two containing hulls
  determine the answer; a longer hull is never selected.  Profile `400 A √(2^h)`.
-/

namespace MonoidProduct.BlockTriangular.Hulls

open Finset MonoidProduct.Tropical.ExactHistory

/-- **The tick midpoint of a node** on the doubled lattice. -/
def dmid {D : ℕ} (u : DyadicNode D) : ℕ := u.lo + u.hi

section Semantics

variable {V : Type} [Monoid V] [DecidableEq V]
    {W : Type} [Monoid W] [Fintype W] [DecidableEq W] [cfg : HullProjection V W]
    {S X : Type} {n D : ℕ}
variable (a : W) (letter : S → V) (read : X → Fin n → S)

open Classical in
/-- The hulls of height at most `h` containing the position `p`. -/
noncomputable def coverHulls (x : X) (p h : ℕ) : Finset (DyadicNode D) :=
  univ.filter fun u => IsHull a letter read x u ∧ u.lo ≤ p ∧ p < u.hi ∧ u.height ≤ h

open Classical in
/-- **The hull of height at most `h` containing the position `p`**, or `none`. -/
noncomputable def coverHull (x : X) (p h : ℕ) : Option (DyadicNode D) :=
  if hne : (coverHulls a letter read x p h).Nonempty then some hne.choose else none

open Classical in
/-- The hulls of height at most `h` whose tick midpoint lies in `[s, t)`. -/
noncomputable def midHulls (x : X) (s t h : ℕ) : Finset (DyadicNode D) :=
  univ.filter fun u => IsHull a letter read x u ∧ s ≤ dmid u ∧ dmid u < t ∧ u.height ≤ h

open Classical in
/-- **The first hull with tick midpoint in `[s, t)`** among those of height at most `h`. -/
noncomputable def firstMid (x : X) (s t h : ℕ) : Option (DyadicNode D) :=
  if hne : (midHulls a letter read x s t h).Nonempty then
    some (Classical.choose ((midHulls a letter read x s t h).exists_min_image DyadicNode.lo hne))
  else none

open Classical in
/-- **The last hull with tick midpoint in `[s, t)`** among those of height at most `h`. -/
noncomputable def lastMid (x : X) (s t h : ℕ) : Option (DyadicNode D) :=
  if hne : (midHulls a letter read x s t h).Nonempty then
    some (Classical.choose ((midHulls a letter read x s t h).exists_max_image DyadicNode.lo hne))
  else none

variable {a letter read} {x : X}

/-- The tick midpoint lies strictly inside the node's ticks. -/
theorem dmid_mem (u : DyadicNode D) : 2 * u.lo < dmid u ∧ dmid u < 2 * u.hi := by
  have := u.lo_lt_hi
  unfold dmid
  omega

theorem mem_coverHulls {p h : ℕ} {u : DyadicNode D} :
    u ∈ coverHulls a letter read x p h ↔
      IsHull a letter read x u ∧ u.lo ≤ p ∧ p < u.hi ∧ u.height ≤ h := by
  classical
  simp [coverHulls]

/-- **At most one hull contains a position.** -/
theorem card_coverHulls_le_one (p h : ℕ) :
    (coverHulls (D := D) a letter read x p h).card ≤ 1 := by
  refine Finset.card_le_one.2 fun u hu v hv => ?_
  rw [mem_coverHulls] at hu hv
  by_contra hne
  rcases hull_separated hu.1 hv.1 hne with h' | h' <;> omega

theorem coverHull_eq_some_iff {p h : ℕ} {u : DyadicNode D} :
    coverHull a letter read x p h = some u ↔ u ∈ coverHulls a letter read x p h := by
  unfold coverHull
  split_ifs with hne
  · constructor
    · intro hu
      rw [Option.some.injEq] at hu
      exact hu ▸ hne.choose_spec
    · intro hu
      exact congrArg some
        (Finset.card_le_one.1 (card_coverHulls_le_one p h) _ hne.choose_spec _ hu)
  · exact ⟨fun hu => hu.elim, fun hu => (hne ⟨u, hu⟩).elim⟩

theorem coverHull_eq_none_iff {p h : ℕ} :
    coverHull (D := D) a letter read x p h = none ↔
      coverHulls (D := D) a letter read x p h = ∅ := by
  unfold coverHull
  split_ifs with hne
  · exact ⟨fun hu => hu.elim, fun he => (hne.ne_empty he).elim⟩
  · exact ⟨fun _ => Finset.not_nonempty_iff_eq_empty.1 hne, fun _ => rfl⟩

theorem mem_midHulls {s t h : ℕ} {u : DyadicNode D} :
    u ∈ midHulls a letter read x s t h ↔
      IsHull a letter read x u ∧ s ≤ dmid u ∧ dmid u < t ∧ u.height ≤ h := by
  classical
  simp [midHulls]

theorem firstMid_eq_some_iff {s t h : ℕ} {u : DyadicNode D} :
    firstMid a letter read x s t h = some u ↔
      u ∈ midHulls a letter read x s t h ∧
        ∀ v ∈ midHulls (D := D) a letter read x s t h, u.lo ≤ v.lo := by
  unfold firstMid
  split_ifs with hne
  · obtain ⟨hm, hmin⟩ :=
      Classical.choose_spec ((midHulls a letter read x s t h).exists_min_image DyadicNode.lo hne)
    constructor
    · intro hu
      rw [Option.some.injEq] at hu
      exact hu ▸ ⟨hm, hmin⟩
    · rintro ⟨hu, humin⟩
      exact congrArg some (hull_eq_of_lo_eq (mem_midHulls.1 hm).1 (mem_midHulls.1 hu).1
        (le_antisymm (hmin u hu) (humin _ hm)))
  · exact ⟨fun hu => hu.elim, fun hu => (hne ⟨u, hu.1⟩).elim⟩

theorem firstMid_eq_none_iff {s t h : ℕ} :
    firstMid (D := D) a letter read x s t h = none ↔
      midHulls (D := D) a letter read x s t h = ∅ := by
  unfold firstMid
  split_ifs with hne
  · exact ⟨fun hu => hu.elim, fun he => (hne.ne_empty he).elim⟩
  · exact ⟨fun _ => Finset.not_nonempty_iff_eq_empty.1 hne, fun _ => rfl⟩

theorem lastMid_eq_some_iff {s t h : ℕ} {u : DyadicNode D} :
    lastMid a letter read x s t h = some u ↔
      u ∈ midHulls a letter read x s t h ∧
        ∀ v ∈ midHulls (D := D) a letter read x s t h, v.lo ≤ u.lo := by
  unfold lastMid
  split_ifs with hne
  · obtain ⟨hm, hmax⟩ :=
      Classical.choose_spec ((midHulls a letter read x s t h).exists_max_image DyadicNode.lo hne)
    constructor
    · intro hu
      rw [Option.some.injEq] at hu
      exact hu ▸ ⟨hm, hmax⟩
    · rintro ⟨hu, humax⟩
      exact congrArg some (hull_eq_of_lo_eq (mem_midHulls.1 hm).1 (mem_midHulls.1 hu).1
        (le_antisymm (humax _ hm) (hmax u hu)))
  · exact ⟨fun hu => hu.elim, fun hu => (hne ⟨u, hu.1⟩).elim⟩

theorem lastMid_eq_none_iff {s t h : ℕ} :
    lastMid (D := D) a letter read x s t h = none ↔
      midHulls (D := D) a letter read x s t h = ∅ := by
  unfold lastMid
  split_ifs with hne
  · exact ⟨fun hu => hu.elim, fun he => (hne.ne_empty he).elim⟩
  · exact ⟨fun _ => Finset.not_nonempty_iff_eq_empty.1 hne, fun _ => rfl⟩

/-! ### The containing chain -/

/-- The public chain of nodes of height at most `h` containing the position `p`. -/
private noncomputable def md_chain (D p h : ℕ) : Finset (DyadicNode D) :=
  univ.filter fun u => u.lo ≤ p ∧ p < u.hi ∧ u.height ≤ h

open Classical in
/-- A node of least height in a finite set of nodes, or `none`. -/
private noncomputable def md_pick (s : Finset (DyadicNode D)) : Option (DyadicNode D) :=
  if hs : s.Nonempty then some (Classical.choose (s.exists_min_image DyadicNode.height hs))
  else none

/-- The lowest saturated node of the containing chain, or `none`. -/
private noncomputable def md_low (a : W) (letter : S → V)
    (read : X → Fin n → S) (x : X) (p h : ℕ) : Option (DyadicNode D) :=
  md_pick ((md_chain D p h).filter (NodeSat a letter read x))

/-- The saturation tests of the two children of a node (none for a leaf). -/
private noncomputable def md_kids (a : W) (letter : S → V)
    (read : X → Fin n → S) : Option (DyadicNode D) → X → Bool × Bool
  | some v, x => if hv : 0 < v.height then
      (decide (NodeSat a letter read x (v.left hv)), decide (NodeSat a letter read x (v.right hv)))
    else (false, false)
  | none, _ => (false, false)

private theorem md_mem_chain {p h : ℕ} {u : DyadicNode D} :
    u ∈ md_chain D p h ↔ u.lo ≤ p ∧ p < u.hi ∧ u.height ≤ h := by
  simp [md_chain]

private theorem md_pick_some {s : Finset (DyadicNode D)} {v : DyadicNode D}
    (h : md_pick s = some v) : v ∈ s ∧ ∀ w ∈ s, v.height ≤ w.height := by
  unfold md_pick at h
  split_ifs at h with hs
  rw [Option.some.injEq] at h
  exact h ▸ Classical.choose_spec (s.exists_min_image DyadicNode.height hs)

private theorem md_pick_none {s : Finset (DyadicNode D)} (h : md_pick s = none) : s = ∅ := by
  unfold md_pick at h
  split_ifs at h with hs
  exact Finset.not_nonempty_iff_eq_empty.1 hs

/-- Two nodes containing the same position are nested. -/
private theorem md_below {p : ℕ} {u v : DyadicNode D} (hu : u.lo ≤ p ∧ p < u.hi)
    (hv : v.lo ≤ p ∧ p < v.hi) (hh : u.height ≤ v.height) : u.Below v := by
  have hlen := u.hi_le_length
  have hi : p < 2 ^ D := by omega
  refine DyadicNode.below_of_common (i := ⟨p, hi⟩) hh ?_ ?_
  · rw [DyadicNode.mem_positions_iff]
    exact hu
  · rw [DyadicNode.mem_positions_iff]
    exact hv

/-- **The containing hull from the lowest saturated chain node**: it is that node exactly when
both of its children (if any) are unsaturated. -/
private theorem md_coverHull_eq (p h : ℕ) :
    coverHull (D := D) a letter read x p h =
      match md_low a letter read x p h with
      | none => none
      | some v => if md_kids a letter read (some v) x = (false, false) then some v else none := by
  rcases hlow : md_low (D := D) a letter read x p h with _ | v
  · dsimp only
    rw [coverHull_eq_none_iff]
    have he := md_pick_none hlow
    refine Finset.eq_empty_of_forall_notMem fun u hu => ?_
    rw [mem_coverHulls] at hu
    have hmem : u ∈ (md_chain D p h).filter (NodeSat a letter read x) :=
      Finset.mem_filter.2 ⟨md_mem_chain.2 hu.2, hu.1.1⟩
    rw [he] at hmem
    exact Finset.notMem_empty u hmem
  · dsimp only
    obtain ⟨hv, hvmin⟩ := md_pick_some hlow
    rw [Finset.mem_filter, md_mem_chain] at hv
    obtain ⟨⟨hvp1, hvp2, hvh⟩, hvs⟩ := hv
    split_ifs with hk
    · rw [coverHull_eq_some_iff, mem_coverHulls]
      refine ⟨(isHull_iff_children v).2 ⟨hvs, fun hpos => ?_⟩, hvp1, hvp2, hvh⟩
      simpa [md_kids, hpos] using hk
    · have hpos : 0 < v.height := by
        by_contra h0
        exact hk (by simp [md_kids, h0])
      simp only [md_kids, hpos, ↓reduceDIte, Prod.mk.injEq, decide_eq_false_iff_not] at hk
      rw [coverHull_eq_none_iff]
      refine Finset.eq_empty_of_forall_notMem fun u hu => ?_
      rw [mem_coverHulls] at hu
      obtain ⟨hu, hup1, hup2, huh⟩ := hu
      have hvu : v.height ≤ u.height :=
        hvmin u (Finset.mem_filter.2 ⟨md_mem_chain.2 ⟨hup1, hup2, huh⟩, hu.1⟩)
      have hb : v.Below u := md_below ⟨hvp1, hvp2⟩ ⟨hup1, hup2⟩ hvu
      have hk' :
          NodeSat a letter read x (v.left hpos) ∨ NodeSat a letter read x (v.right hpos) := by
        by_contra hn
        exact hk (not_or.1 hn)
      rcases hk' with hw | hw
      · have he := hu.2 _ ((v.left_below hpos).trans hb) hw
        have hh := congrArg DyadicNode.height he
        simp only [DyadicNode.left] at hh
        omega
      · have he := hu.2 _ ((v.right_below hpos).trans hb) hw
        have hh := congrArg DyadicNode.height he
        simp only [DyadicNode.right] at hh
        omega

/-- **The chain tests**: one node per height, a geometric sum. -/
private theorem md_chain_sum (p h : ℕ) :
    (∑ u ∈ md_chain D p h, Real.sqrt (len u : ℝ)) ≤ 4 * Real.sqrt ((2 : ℝ) ^ h) := by
  have hinj : Set.InjOn DyadicNode.height (md_chain D p h : Set (DyadicNode D)) := by
    intro u hu v hv he
    rw [Finset.mem_coe, md_mem_chain] at hu hv
    exact DyadicNode.eq_of_below_of_height_eq
      (md_below ⟨hu.1, hu.2.1⟩ ⟨hv.1, hv.2.1⟩ he.le) he
  calc (∑ u ∈ md_chain D p h, Real.sqrt (len u : ℝ))
      = ∑ ℓ ∈ (md_chain D p h).image DyadicNode.height, Real.sqrt ((2 : ℝ) ^ ℓ) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [len, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ ∑ ℓ ∈ range (h + 1), Real.sqrt ((2 : ℝ) ^ ℓ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Real.sqrt_nonneg _
        intro ℓ hℓ
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hℓ
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (md_mem_chain.1 hu).2.2)
    _ ≤ 4 * Real.sqrt ((2 : ℝ) ^ h) := sum_sqrt_two_pow_le h

/-- The lowest saturated chain node is a function of the saturation tests of the chain. -/
private theorem md_low_congr {x y : X} {p h : ℕ}
    (hxy : ((md_chain D p h).toList.map fun u => decide (NodeSat a letter read x u)) =
      (md_chain D p h).toList.map fun u => decide (NodeSat a letter read y u)) :
    md_low (D := D) a letter read x p h = md_low a letter read y p h := by
  unfold md_low
  refine congrArg md_pick (Finset.filter_congr fun u hu => ?_)
  exact decide_eq_decide.1 (List.map_inj_left.1 hxy u (Finset.mem_toList.2 hu))

/-! ### Hulls with tick midpoint in a window -/

/-- A hull in the position window `[min ⌈s/2⌉ ⌊t/2⌋, ⌊t/2⌋)` has its tick midpoint in `[s, t)`
and height at most `h`, when `t - s ≤ 2^(h+1)`. -/
private theorem md_win_filter {s t h : ℕ} (hlen : t - s ≤ 2 ^ (h + 1)) {u : DyadicNode D}
    (hu : u ∈ hullsIn a letter read x (min ((s + 1) / 2) (t / 2)) (t / 2)) :
    s ≤ dmid u ∧ dmid u < t ∧ u.height ≤ h := by
  obtain ⟨-, hu1, hu2⟩ := mem_hullsIn.1 hu
  obtain ⟨hm1, hm2⟩ := dmid_mem u
  have hl := hi_eq u
  have hlt := u.lo_lt_hi
  have hp : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  refine ⟨by omega, by omega, ?_⟩
  have : 2 ^ u.height ≤ 2 ^ h := by
    change len u ≤ 2 ^ h
    omega
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

/-- A candidate hull with tick midpoint in `[s, t)`: one of three answers (a hull of the
position window, the hulls containing the positions `(s-1)/2` and `(t-1)/2`) passing the
public midpoint and height filter. -/
private def md_cand
    (o : Option (DyadicNode D) × Option (DyadicNode D) × Option (DyadicNode D)) (s t h : ℕ)
    (u : DyadicNode D) : Prop :=
  (o.1 = some u ∨ o.2.1 = some u ∨ o.2.2 = some u) ∧ s ≤ dmid u ∧ dmid u < t ∧ u.height ≤ h

/-- **The candidates determine the extreme midpoint hulls**: every candidate is a hull with
tick midpoint in the window, and every such hull is dominated (for `R`) by a candidate. -/
private theorem md_mid_char {s t h : ℕ} (hlen : t - s ≤ 2 ^ (h + 1))
    (p : Option (DyadicNode D)) (R : DyadicNode D → DyadicNode D → Prop)
    (hrefl : ∀ u, R u u) (htrans : ∀ u v w, R u v → R v w → R u w)
    (hanti : ∀ u v, IsHull a letter read x u → IsHull a letter read x v → R u v → R v u → u = v)
    (hp : ∀ u, p = some u → u ∈ hullsIn a letter read x (min ((s + 1) / 2) (t / 2)) (t / 2))
    (hp' : ∀ w ∈ hullsIn a letter read x (min ((s + 1) / 2) (t / 2)) (t / 2),
      ∃ u, p = some u ∧ R u w) :
    (∀ u, (u ∈ midHulls a letter read x s t h ∧ ∀ v ∈ midHulls a letter read x s t h, R u v) ↔
      (md_cand (p, coverHull a letter read x ((s - 1) / 2) h,
          coverHull a letter read x ((t - 1) / 2) h) s t h u ∧
        ∀ v, md_cand (p, coverHull a letter read x ((s - 1) / 2) h,
          coverHull a letter read x ((t - 1) / 2) h) s t h v → R u v)) ∧
    (midHulls (D := D) a letter read x s t h = ∅ ↔
      ∀ v, ¬ md_cand (p, coverHull a letter read x ((s - 1) / 2) h,
        coverHull a letter read x ((t - 1) / 2) h) s t h v) := by
  have hSM : ∀ u, md_cand (p, coverHull a letter read x ((s - 1) / 2) h,
      coverHull a letter read x ((t - 1) / 2) h) s t h u →
      u ∈ midHulls a letter read x s t h := by
    rintro u ⟨ho, hm1, hm2, hm3⟩
    refine mem_midHulls.2 ⟨?_, hm1, hm2, hm3⟩
    rcases ho with ho | ho | ho
    · exact (mem_hullsIn.1 (hp u ho)).1
    · exact (mem_coverHulls.1 (coverHull_eq_some_iff.1 ho)).1
    · exact (mem_coverHulls.1 (coverHull_eq_some_iff.1 ho)).1
  have hMS : ∀ w ∈ midHulls a letter read x s t h, ∃ u,
      md_cand (p, coverHull a letter read x ((s - 1) / 2) h,
        coverHull a letter read x ((t - 1) / 2) h) s t h u ∧ R u w := by
    intro w hw
    obtain ⟨hwH, hw1, hw2, hw3⟩ := mem_midHulls.1 hw
    obtain ⟨hm1, hm2⟩ := dmid_mem w
    by_cases h1 : 2 * w.lo < s
    · refine ⟨w, ⟨Or.inr (Or.inl ?_), hw1, hw2, hw3⟩, hrefl w⟩
      exact coverHull_eq_some_iff.2 (mem_coverHulls.2 ⟨hwH, by omega, by omega, hw3⟩)
    by_cases h2 : 2 * w.hi ≤ t
    · obtain ⟨u, hpu, hRu⟩ := hp' w (mem_hullsIn.2 ⟨hwH, by omega, by omega⟩)
      exact ⟨u, ⟨Or.inl hpu, md_win_filter hlen (hp u hpu)⟩, hRu⟩
    · refine ⟨w, ⟨Or.inr (Or.inr ?_), hw1, hw2, hw3⟩, hrefl w⟩
      exact coverHull_eq_some_iff.2 (mem_coverHulls.2 ⟨hwH, by omega, by omega, hw3⟩)
  refine ⟨fun u => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨hu, humin⟩
    obtain ⟨u', hu', hR⟩ := hMS u hu
    obtain rfl : u' = u := hanti u' u (mem_midHulls.1 (hSM u' hu')).1 (mem_midHulls.1 hu).1 hR
      (humin u' (hSM u' hu'))
    exact ⟨hu', fun v hv => humin v (hSM v hv)⟩
  · rintro ⟨hu, humin⟩
    refine ⟨hSM u hu, fun v hv => ?_⟩
    obtain ⟨v', hv', hR⟩ := hMS v hv
    exact htrans u v' v (humin v' hv') hR
  · intro he v hv
    have hmem := hSM v hv
    rw [he] at hmem
    exact Finset.notMem_empty v hmem
  · intro hn
    refine Finset.eq_empty_of_forall_notMem fun w hw => ?_
    obtain ⟨u, hu, _⟩ := hMS w hw
    exact hn u hu

private theorem md_firstHull_le {lo hi : ℕ} {w : DyadicNode D}
    (hw : w ∈ hullsIn a letter read x lo hi) :
    ∃ u : DyadicNode D, firstHull a letter read x lo hi = some u ∧ u.lo ≤ w.lo := by
  rcases hf : firstHull (D := D) a letter read x lo hi with _ | u
  · rw [firstHull_eq_none_iff] at hf
    rw [hf] at hw
    exact absurd hw (Finset.notMem_empty w)
  · exact ⟨u, rfl, (firstHull_eq_some_iff.1 hf).2 w hw⟩

private theorem md_lastHull_le {lo hi : ℕ} {w : DyadicNode D}
    (hw : w ∈ hullsIn a letter read x lo hi) :
    ∃ u : DyadicNode D, lastHull a letter read x lo hi = some u ∧ w.lo ≤ u.lo := by
  rcases hf : lastHull (D := D) a letter read x lo hi with _ | u
  · rw [lastHull_eq_none_iff] at hf
    rw [hf] at hw
    exact absurd hw (Finset.notMem_empty w)
  · exact ⟨u, rfl, (lastHull_eq_some_iff.1 hf).2 w hw⟩

/-- `firstMid` is a function of the first hull of the position window and the two containing
hulls. -/
private theorem md_firstMid_congr {s t h : ℕ} (hlen : t - s ≤ 2 ^ (h + 1)) {x y : X}
    (hxy : (firstHull (D := D) a letter read x (min ((s + 1) / 2) (t / 2)) (t / 2),
      coverHull (D := D) a letter read x ((s - 1) / 2) h,
      coverHull (D := D) a letter read x ((t - 1) / 2) h) =
      (firstHull a letter read y (min ((s + 1) / 2) (t / 2)) (t / 2),
        coverHull a letter read y ((s - 1) / 2) h, coverHull a letter read y ((t - 1) / 2) h)) :
    firstMid (D := D) a letter read x s t h = firstMid a letter read y s t h := by
  have char := fun z : X => md_mid_char (D := D) (x := z) hlen
    (firstHull a letter read z (min ((s + 1) / 2) (t / 2)) (t / 2))
    (fun u v => u.lo ≤ v.lo) (fun _ => le_rfl) (fun _ _ _ => le_trans)
    (fun _ _ hu hv h1 h2 => hull_eq_of_lo_eq hu hv (le_antisymm h1 h2))
    (fun _ hu => (firstHull_eq_some_iff.1 hu).1) (fun _ hw => md_firstHull_le hw)
  rcases hx : firstMid (D := D) a letter read x s t h with _ | u
  · rw [firstMid_eq_none_iff, (char x).2] at hx
    symm
    rw [firstMid_eq_none_iff, (char y).2, ← hxy]
    exact hx
  · rw [firstMid_eq_some_iff, (char x).1] at hx
    symm
    rw [firstMid_eq_some_iff, (char y).1, ← hxy]
    exact hx

/-- `lastMid` is a function of the last hull of the position window and the two containing
hulls. -/
private theorem md_lastMid_congr {s t h : ℕ} (hlen : t - s ≤ 2 ^ (h + 1)) {x y : X}
    (hxy : (lastHull (D := D) a letter read x (min ((s + 1) / 2) (t / 2)) (t / 2),
      coverHull (D := D) a letter read x ((s - 1) / 2) h,
      coverHull (D := D) a letter read x ((t - 1) / 2) h) =
      (lastHull a letter read y (min ((s + 1) / 2) (t / 2)) (t / 2),
        coverHull a letter read y ((s - 1) / 2) h, coverHull a letter read y ((t - 1) / 2) h)) :
    lastMid (D := D) a letter read x s t h = lastMid a letter read y s t h := by
  have char := fun z : X => md_mid_char (D := D) (x := z) hlen
    (lastHull a letter read z (min ((s + 1) / 2) (t / 2)) (t / 2))
    (fun u v => v.lo ≤ u.lo) (fun _ => le_rfl) (fun _ _ _ h1 h2 => le_trans h2 h1)
    (fun _ _ hu hv h1 h2 => hull_eq_of_lo_eq hu hv (le_antisymm h2 h1))
    (fun _ hu => (lastHull_eq_some_iff.1 hu).1) (fun _ hw => md_lastHull_le hw)
  rcases hx : lastMid (D := D) a letter read x s t h with _ | u
  · rw [lastMid_eq_none_iff, (char x).2] at hx
    symm
    rw [lastMid_eq_none_iff, (char y).2, ← hxy]
    exact hx
  · rw [lastMid_eq_some_iff, (char x).1] at hx
    symm
    rw [lastMid_eq_some_iff, (char y).1, ← hxy]
    exact hx

end Semantics

section Cost

variable {V : Type} [Monoid V] [DecidableEq V]
    {W : Type} [Monoid W] [Fintype W] [DecidableEq W] [cfg : HullProjection V W]
    {S X : Type} {n D : ℕ} [Finite S] [DecidableEq S] [Fintype X]
  {a : W} {letter : S → V} {read : X → Fin n → S} {A : ℝ}

/-- **The hull containing a position**, among those of height at most `h`. -/
theorem hasProfile_coverHull (hA : DiagonalRootFamily W A) (p h : ℕ) :
    HasProfile read (fun x => coverHull (D := D) a letter read x p h)
      (fun _ => 40 * A * Real.sqrt ((2 ^ h : ℕ) : ℝ)) := by
  classical
  have hA0 := hA.nonneg
  have hcast : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; rfl
  rw [hcast]
  have has : 0 ≤ A * Real.sqrt ((2 : ℝ) ^ h) := mul_nonneg hA0 (Real.sqrt_nonneg _)
  let f : X → List Bool := fun x =>
    (md_chain D p h).toList.map fun u => decide (NodeSat a letter read x u)
  have hf : HasProfile read f (fun _ => 8 * A * Real.sqrt ((2 : ℝ) ^ h)) := by
    refine (HiddenAtoms.Unitriangular.hasProfile_mapList (read := read) (md_chain D p h).toList
      (fun u x => decide (NodeSat a letter read x u))
      (fun u _ => 2 * A * Real.sqrt (len u))
      fun u _ => hasProfile_nodeSat hA u).mono fun _ => ?_
    rw [Finset.sum_map_toList, ← Finset.mul_sum]
    calc 2 * A * ∑ u ∈ md_chain D p h, Real.sqrt (len u : ℝ)
        ≤ 2 * A * (4 * Real.sqrt ((2 : ℝ) ^ h)) :=
          mul_le_mul_of_nonneg_left (md_chain_sum p h) (by linarith)
      _ = 8 * A * Real.sqrt ((2 : ℝ) ^ h) := by ring
  let g : X → Bool × Bool := fun x => md_kids a letter read (md_low (D := D) a letter read x p h) x
  have hg : ∀ r, HasProfile (fun z : {x // f x = r} => read z.1) (fun z => g z.1)
      (fun _ => 4 * A * Real.sqrt ((2 : ℝ) ^ h)) := by
    intro r
    rcases isEmpty_or_nonempty {x // f x = r} with hE | ⟨⟨z₀, hz₀⟩⟩
    · exact HiddenAtoms.Partition.hasProfile_of_isEmpty _ _ _
    have hlow : ∀ z : {x // f x = r},
        md_low (D := D) a letter read z.1 p h = md_low a letter read z₀ p h :=
      fun z => md_low_congr (z.2.trans hz₀.symm)
    have hfun : (fun z : {x // f x = r} => g z.1) =
        fun z => md_kids a letter read (md_low (D := D) a letter read z₀ p h) z.1 := by
      funext z
      simp only [g, hlow z]
    rw [hfun]
    rcases hv : md_low (D := D) a letter read z₀ p h with _ | v
    · exact (HasProfile.const _ _ fun _ _ => rfl).mono fun _ => by linarith
    have hvh : v.height ≤ h :=
      (md_mem_chain.1 (Finset.mem_filter.1 (md_pick_some hv).1).1).2.2
    by_cases hpos : 0 < v.height
    · simp only [md_kids, hpos, ↓reduceDIte]
      refine (((hasProfile_nodeSat hA (v.left hpos)).comap
        (fun z : {x // f x = r} => z.1)).pair
        ((hasProfile_nodeSat hA (v.right hpos)).comap (fun z : {x // f x = r} => z.1))).mono
        fun _ => ?_
      have hl : ((len (v.left hpos) : ℕ) : ℝ) ≤ (2 : ℝ) ^ h := by
        have : len (v.left hpos) ≤ 2 ^ h :=
          Nat.pow_le_pow_right (by norm_num) (by simp only [DyadicNode.left]; omega)
        exact_mod_cast this
      have hr : ((len (v.right hpos) : ℕ) : ℝ) ≤ (2 : ℝ) ^ h := by
        have : len (v.right hpos) ≤ 2 ^ h :=
          Nat.pow_le_pow_right (by norm_num) (by simp only [DyadicNode.right]; omega)
        exact_mod_cast this
      have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl) hA0
      have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) hA0
      linarith
    · simp only [md_kids, hpos, ↓reduceDIte]
      exact (HasProfile.const _ _ fun _ _ => rfl).mono fun _ => by linarith
  refine ((hf.seq (d := fun _ => 4 * A * Real.sqrt ((2 : ℝ) ^ h)) hg).output
    (fun x => coverHull (D := D) a letter read x p h) ?_).mono fun _ => ?_
  · intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨hfxy, hgxy⟩ := hxy
    have hlow : md_low (D := D) a letter read x p h = md_low a letter read y p h :=
      md_low_congr hfxy
    rw [md_coverHull_eq, md_coverHull_eq, ← hlow]
    simp only [g, ← hlow] at hgxy
    revert hgxy
    rcases md_low (D := D) a letter read x p h with _ | v
    · exact fun _ => rfl
    · intro hgxy
      simp only [hgxy]
  · linarith

/-- **The first capped hull midpoint in a tick window** (`alg:hull-gap`). -/
theorem hasProfile_firstMid (hA : DiagonalRootFamily W A) {s t h : ℕ}
    (hlen : t - s ≤ 2 ^ (h + 1)) (ht : t ≤ 2 ^ (D + 1)) :
    HasProfile read (fun x => firstMid (D := D) a letter read x s t h)
      (fun _ => 400 * A * Real.sqrt ((2 ^ h : ℕ) : ℝ)) := by
  classical
  have hA0 := hA.nonneg
  have hp1 : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  have hp2 : 2 ^ (D + 1) = 2 * 2 ^ D := by ring
  have hwin : t / 2 - min ((s + 1) / 2) (t / 2) ≤ 2 ^ h := by omega
  have hsq : Real.sqrt ((t / 2 - min ((s + 1) / 2) (t / 2) : ℕ) : ℝ) ≤
      Real.sqrt ((2 ^ h : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hwin)
  refine ((((hasProfile_firstHull (D := D) (a := a) (letter := letter) (read := read)
    (lo := min ((s + 1) / 2) (t / 2)) (hi := t / 2) hA (by omega)).pair
    ((hasProfile_coverHull hA ((s - 1) / 2) h).pair
      (hasProfile_coverHull hA ((t - 1) / 2) h))).output
    (fun x => firstMid (D := D) a letter read x s t h)
    fun _ _ hxy => md_firstMid_congr hlen hxy).mono fun _ => ?_)
  have h1 := mul_le_mul_of_nonneg_left hsq hA0
  have h2 := mul_nonneg hA0 (Real.sqrt_nonneg ((2 ^ h : ℕ) : ℝ))
  linarith

/-- **The last capped hull midpoint in a tick window** (`alg:hull-gap`). -/
theorem hasProfile_lastMid (hA : DiagonalRootFamily W A) {s t h : ℕ}
    (hlen : t - s ≤ 2 ^ (h + 1)) (ht : t ≤ 2 ^ (D + 1)) :
    HasProfile read (fun x => lastMid (D := D) a letter read x s t h)
      (fun _ => 400 * A * Real.sqrt ((2 ^ h : ℕ) : ℝ)) := by
  classical
  have hA0 := hA.nonneg
  have hp1 : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  have hp2 : 2 ^ (D + 1) = 2 * 2 ^ D := by ring
  have hwin : t / 2 - min ((s + 1) / 2) (t / 2) ≤ 2 ^ h := by omega
  have hsq : Real.sqrt ((t / 2 - min ((s + 1) / 2) (t / 2) : ℕ) : ℝ) ≤
      Real.sqrt ((2 ^ h : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hwin)
  refine ((((hasProfile_lastHull (D := D) (a := a) (letter := letter) (read := read)
    (lo := min ((s + 1) / 2) (t / 2)) (hi := t / 2) hA (by omega)).pair
    ((hasProfile_coverHull hA ((s - 1) / 2) h).pair
      (hasProfile_coverHull hA ((t - 1) / 2) h))).output
    (fun x => lastMid (D := D) a letter read x s t h) fun _ _ hxy => md_lastMid_congr hlen hxy).mono
    fun _ => ?_)
  have h1 := mul_le_mul_of_nonneg_left hsq hA0
  have h2 := mul_nonneg hA0 (Real.sqrt_nonneg ((2 ^ h : ℕ) : ℝ))
  linarith

end Cost

end MonoidProduct.BlockTriangular.Hulls
