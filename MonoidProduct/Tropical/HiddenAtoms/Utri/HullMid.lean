import MonoidProduct.Tropical.HiddenAtoms.Utri.HullScan

set_option linter.style.header false

/-!
# Size-capped hull scans: crossing hulls and midpoints

The second part of `hid:hull-scan` of `square-root-products-and-optimization.tex`, for pure
letters of width `k + 4`, assuming the full products of pure width `k + 3`.

* `crossHulls A L τ x t h`: the hulls of height at most `h` crossing the tick `t`, i.e.
  containing both ticks `t - 1` and `t`.  The nodes crossing a fixed tick form one ancestor
  chain and hulls form an antichain, so there is at most one (`card_crossHulls_le_one`);
  `crossHull` returns it.
* `hasProfile_crossHull`: test every chain node of height at most `h` (one per height, a
  geometric sum `8 accConst C (1 + K) c √(2^h)`), then the two children of the lowest
  saturated one: it is the crossing hull exactly when both are unsaturated.  If a child is
  saturated, no chain node is minimal.  Profile `40 accConst C (1 + K) c √(2^h)`.
* `midHulls A L τ x a b h`: the hulls of height at most `h` whose midpoint lies in `[a, b)`;
  `firstMid` and `lastMid` select the one with the smallest or largest left end.
* `hasProfile_firstMid`, `hasProfile_lastMid`: for a window of length at most `2^h`, a hull
  with midpoint in the window lies in the window, or crosses `a`, or crosses `b`; the first
  hull in the window (`firstHull`) and the two crossing hulls determine the answer.  Profile
  `400 accConst C (1 + K) c √(2^h)`.
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.HiddenAtoms.NeighborOr
open MonoidProduct.Tropical.ExactHistory

section Semantics

variable {k D : ℕ} {X P : Type} (A : Partition X P) (L : ℕ × ℕ × P → TMat (k + 4)) (τ : ℝ)

open Classical in
/-- The hulls of height at most `h` crossing the tick `t` (containing `t - 1` and `t`). -/
noncomputable def crossHulls (x : X) (t h : ℕ) : Finset (DyadicNode D) :=
  univ.filter fun u => IsHull A L τ x u ∧ nlo A u < t ∧ t < nhi A u ∧ u.height ≤ h

open Classical in
/-- **The crossing hull** of height at most `h` at the tick `t`, or `none`. -/
noncomputable def crossHull (x : X) (t h : ℕ) : Option (DyadicNode D) :=
  if hne : (crossHulls A L τ x t h).Nonempty then some hne.choose else none

open Classical in
/-- The hulls of height at most `h` whose midpoint lies in `[a, b)`. -/
noncomputable def midHulls (x : X) (a b h : ℕ) : Finset (DyadicNode D) :=
  univ.filter fun u => IsHull A L τ x u ∧ a ≤ nmid A u ∧ nmid A u < b ∧ u.height ≤ h

open Classical in
/-- **The first hull with midpoint in `[a, b)`** among those of height at most `h`. -/
noncomputable def firstMid (x : X) (a b h : ℕ) : Option (DyadicNode D) :=
  if hne : (midHulls A L τ x a b h).Nonempty then
    some (Classical.choose ((midHulls A L τ x a b h).exists_min_image (nlo A) hne))
  else none

open Classical in
/-- **The last hull with midpoint in `[a, b)`** among those of height at most `h`. -/
noncomputable def lastMid (x : X) (a b h : ℕ) : Option (DyadicNode D) :=
  if hne : (midHulls A L τ x a b h).Nonempty then
    some (Classical.choose ((midHulls A L τ x a b h).exists_max_image (nlo A) hne))
  else none

variable {A L τ} {x : X}

theorem mem_crossHulls {t h : ℕ} {u : DyadicNode D} :
    u ∈ crossHulls A L τ x t h ↔
      IsHull A L τ x u ∧ nlo A u < t ∧ t < nhi A u ∧ u.height ≤ h := by
  classical
  simp [crossHulls]

theorem mem_midHulls {a b h : ℕ} {u : DyadicNode D} :
    u ∈ midHulls A L τ x a b h ↔
      IsHull A L τ x u ∧ a ≤ nmid A u ∧ nmid A u < b ∧ u.height ≤ h := by
  classical
  simp [midHulls]

/-- **At most one hull crosses a tick.** -/
theorem card_crossHulls_le_one (t h : ℕ) :
    (crossHulls (D := D) A L τ x t h).card ≤ 1 := by
  refine Finset.card_le_one.2 fun u hu v hv => ?_
  rw [mem_crossHulls] at hu hv
  by_contra hne
  rcases hull_separated hu.1 hv.1 hne with h' | h' <;> omega

theorem crossHull_eq_some_iff {t h : ℕ} {u : DyadicNode D} :
    crossHull A L τ x t h = some u ↔ u ∈ crossHulls A L τ x t h := by
  unfold crossHull
  split_ifs with hne
  · constructor
    · intro hu
      rw [Option.some.injEq] at hu
      exact hu ▸ hne.choose_spec
    · intro hu
      exact congrArg some
        (Finset.card_le_one.1 (card_crossHulls_le_one t h) _ hne.choose_spec _ hu)
  · exact ⟨fun hu => hu.elim, fun hu => (hne ⟨u, hu⟩).elim⟩

theorem crossHull_eq_none_iff {t h : ℕ} :
    crossHull (D := D) A L τ x t h = none ↔ crossHulls (D := D) A L τ x t h = ∅ := by
  unfold crossHull
  split_ifs with hne
  · exact ⟨fun hu => hu.elim, fun he => (hne.ne_empty he).elim⟩
  · exact ⟨fun _ => Finset.not_nonempty_iff_eq_empty.1 hne, fun _ => rfl⟩

theorem firstMid_eq_some_iff {a b h : ℕ} {u : DyadicNode D} :
    firstMid A L τ x a b h = some u ↔
      u ∈ midHulls A L τ x a b h ∧ ∀ v ∈ midHulls (D := D) A L τ x a b h, nlo A u ≤ nlo A v := by
  unfold firstMid
  split_ifs with hne
  · obtain ⟨hm, hmin⟩ :=
      Classical.choose_spec ((midHulls A L τ x a b h).exists_min_image (nlo A) hne)
    constructor
    · intro hu
      rw [Option.some.injEq] at hu
      exact hu ▸ ⟨hm, hmin⟩
    · rintro ⟨hu, humin⟩
      exact congrArg some (hull_eq_of_nlo_eq (mem_midHulls.1 hm).1 (mem_midHulls.1 hu).1
        (le_antisymm (hmin u hu) (humin _ hm)))
  · exact ⟨fun hu => hu.elim, fun hu => (hne ⟨u, hu.1⟩).elim⟩

theorem firstMid_eq_none_iff {a b h : ℕ} :
    firstMid (D := D) A L τ x a b h = none ↔ midHulls (D := D) A L τ x a b h = ∅ := by
  unfold firstMid
  split_ifs with hne
  · exact ⟨fun hu => hu.elim, fun he => (hne.ne_empty he).elim⟩
  · exact ⟨fun _ => Finset.not_nonempty_iff_eq_empty.1 hne, fun _ => rfl⟩

theorem lastMid_eq_some_iff {a b h : ℕ} {u : DyadicNode D} :
    lastMid A L τ x a b h = some u ↔
      u ∈ midHulls A L τ x a b h ∧ ∀ v ∈ midHulls (D := D) A L τ x a b h, nlo A v ≤ nlo A u := by
  unfold lastMid
  split_ifs with hne
  · obtain ⟨hm, hmax⟩ :=
      Classical.choose_spec ((midHulls A L τ x a b h).exists_max_image (nlo A) hne)
    constructor
    · intro hu
      rw [Option.some.injEq] at hu
      exact hu ▸ ⟨hm, hmax⟩
    · rintro ⟨hu, humax⟩
      exact congrArg some (hull_eq_of_nlo_eq (mem_midHulls.1 hm).1 (mem_midHulls.1 hu).1
        (le_antisymm (humax _ hm) (hmax u hu)))
  · exact ⟨fun hu => hu.elim, fun hu => (hne ⟨u, hu.1⟩).elim⟩

theorem lastMid_eq_none_iff {a b h : ℕ} :
    lastMid (D := D) A L τ x a b h = none ↔ midHulls (D := D) A L τ x a b h = ∅ := by
  unfold lastMid
  split_ifs with hne
  · exact ⟨fun hu => hu.elim, fun he => (hne.ne_empty he).elim⟩
  · exact ⟨fun _ => Finset.not_nonempty_iff_eq_empty.1 hne, fun _ => rfl⟩

/-! ### The crossing chain -/

open Classical in
/-- The public chain of nodes of height at most `h` crossing the tick `t`. -/
private noncomputable def hmChain (A : Partition X P) (t h : ℕ) : Finset (DyadicNode D) :=
  univ.filter fun u => nlo A u < t ∧ t < nhi A u ∧ u.height ≤ h

open Classical in
/-- A node of least height in a finite set of nodes, or `none`. -/
private noncomputable def hmPick (s : Finset (DyadicNode D)) : Option (DyadicNode D) :=
  if hs : s.Nonempty then some (Classical.choose (s.exists_min_image DyadicNode.height hs))
  else none

open Classical in
/-- The lowest saturated node of the crossing chain, or `none`. -/
private noncomputable def hmLow (A : Partition X P) (L : ℕ × ℕ × P → TMat (k + 4)) (τ : ℝ)
    (x : X) (t h : ℕ) : Option (DyadicNode D) :=
  hmPick ((hmChain A t h).filter (NodeSat A L τ x))

open Classical in
/-- The saturation tests of the two children of a node. -/
private noncomputable def hmKids (A : Partition X P) (L : ℕ × ℕ × P → TMat (k + 4)) (τ : ℝ) :
    Option (DyadicNode D) → X → Bool × Bool
  | some v, x => if hv : 0 < v.height then
      (decide (NodeSat A L τ x (v.left hv)), decide (NodeSat A L τ x (v.right hv)))
    else (false, false)
  | none, _ => (false, false)

private theorem hm_mem_chain {t h : ℕ} {u : DyadicNode D} :
    u ∈ hmChain A t h ↔ nlo A u < t ∧ t < nhi A u ∧ u.height ≤ h := by
  classical
  simp [hmChain]

private theorem hm_pick_some {s : Finset (DyadicNode D)} {v : DyadicNode D}
    (h : hmPick s = some v) : v ∈ s ∧ ∀ w ∈ s, v.height ≤ w.height := by
  unfold hmPick at h
  split_ifs at h with hs
  rw [Option.some.injEq] at h
  exact h ▸ Classical.choose_spec (s.exists_min_image DyadicNode.height hs)

private theorem hm_pick_none {s : Finset (DyadicNode D)} (h : hmPick s = none) : s = ∅ := by
  unfold hmPick at h
  split_ifs at h with hs
  exact Finset.not_nonempty_iff_eq_empty.1 hs

/-- Two nodes crossing the same tick are nested. -/
private theorem hm_below_of_cross {t : ℕ} {u v : DyadicNode D}
    (hu : nlo A u < t ∧ t < nhi A u) (hv : nlo A v < t ∧ t < nhi A v)
    (hh : u.height ≤ v.height) : u.Below v := by
  have hlen := u.hi_le_length
  unfold nlo nhi at hu hv
  have hi : t - 1 - A.lo < 2 ^ D := by omega
  refine DyadicNode.below_of_common (i := ⟨t - 1 - A.lo, hi⟩) hh ?_ ?_
  · rw [DyadicNode.mem_positions_iff]
    constructor <;> dsimp only <;> omega
  · rw [DyadicNode.mem_positions_iff]
    constructor <;> dsimp only <;> omega

/-- **The crossing hull from the lowest saturated chain node**: it is that node exactly when
both of its children are unsaturated. -/
private theorem hm_crossHull_eq (hL : ∀ w, IsPure (L w)) (t h : ℕ) :
    crossHull (D := D) A L τ x t h =
      match hmLow A L τ x t h with
      | none => none
      | some v => if hmKids A L τ (some v) x = (false, false) then some v else none := by
  classical
  rcases hlow : hmLow (D := D) A L τ x t h with _ | v
  · dsimp only
    rw [crossHull_eq_none_iff]
    have he := hm_pick_none hlow
    refine Finset.eq_empty_of_forall_notMem fun u hu => ?_
    rw [mem_crossHulls] at hu
    have hmem : u ∈ (hmChain A t h).filter (NodeSat A L τ x) :=
      Finset.mem_filter.2 ⟨hm_mem_chain.2 hu.2, hu.1.1⟩
    rw [he] at hmem
    exact Finset.notMem_empty u hmem
  · dsimp only
    obtain ⟨hv, hvmin⟩ := hm_pick_some hlow
    rw [Finset.mem_filter, hm_mem_chain] at hv
    obtain ⟨⟨hvt1, hvt2, hvh⟩, hvs⟩ := hv
    have hpos : 0 < v.height := by
      by_contra h0
      exact not_nodeSat_leaf hL v (by omega) hvs
    simp only [hmKids, hpos, ↓reduceDIte, Prod.mk.injEq, decide_eq_false_iff_not]
    split_ifs with hk
    · rw [crossHull_eq_some_iff, mem_crossHulls]
      exact ⟨(isHull_iff_children hL v).2 ⟨hvs, hpos, hk⟩, hvt1, hvt2, hvh⟩
    · rw [crossHull_eq_none_iff]
      refine Finset.eq_empty_of_forall_notMem fun u hu => ?_
      rw [mem_crossHulls] at hu
      obtain ⟨hu, hut1, hut2, huh⟩ := hu
      have hvu : v.height ≤ u.height :=
        hvmin u (Finset.mem_filter.2 ⟨hm_mem_chain.2 ⟨hut1, hut2, huh⟩, hu.1⟩)
      have hb : v.Below u := hm_below_of_cross ⟨hvt1, hvt2⟩ ⟨hut1, hut2⟩ hvu
      have hk' : NodeSat A L τ x (v.left hpos) ∨ NodeSat A L τ x (v.right hpos) := by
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
private theorem hm_chain_sum (t h : ℕ) :
    (∑ u ∈ hmChain (D := D) A t h, Real.sqrt (len u : ℝ)) ≤ 4 * Real.sqrt ((2 : ℝ) ^ h) := by
  have hinj : Set.InjOn DyadicNode.height (hmChain (D := D) A t h : Set (DyadicNode D)) := by
    intro u hu v hv he
    rw [Finset.mem_coe, hm_mem_chain] at hu hv
    exact DyadicNode.eq_of_below_of_height_eq
      (hm_below_of_cross ⟨hu.1, hu.2.1⟩ ⟨hv.1, hv.2.1⟩ he.le) he
  calc (∑ u ∈ hmChain (D := D) A t h, Real.sqrt (len u : ℝ))
      = ∑ ℓ ∈ (hmChain (D := D) A t h).image DyadicNode.height, Real.sqrt ((2 : ℝ) ^ ℓ) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [len, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ ∑ ℓ ∈ range (h + 1), Real.sqrt ((2 : ℝ) ^ ℓ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Real.sqrt_nonneg _
        intro ℓ hℓ
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hℓ
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (hm_mem_chain.1 hu).2.2)
    _ ≤ 4 * Real.sqrt ((2 : ℝ) ^ h) := sum_sqrt_two_pow_le h

open Classical in
/-- The lowest saturated chain node is a function of the saturation tests of the chain. -/
private theorem hm_low_congr {x y : X} {t h : ℕ}
    (hxy : ((hmChain (D := D) A t h).toList.map fun u => decide (NodeSat A L τ x u)) =
      (hmChain (D := D) A t h).toList.map fun u => decide (NodeSat A L τ y u)) :
    hmLow (D := D) A L τ x t h = hmLow A L τ y t h := by
  unfold hmLow
  refine congrArg hmPick (Finset.filter_congr fun u hu => ?_)
  exact decide_eq_decide.1 (List.map_inj_left.1 hxy u (Finset.mem_toList.2 hu))

/-! ### Hulls with midpoint in a window -/

/-- The midpoint of a node of positive height is interior. -/
private theorem hm_nmid_bounds {u : DyadicNode D} (hu : 0 < u.height) :
    nlo A u < nmid A u ∧ nmid A u < nhi A u := by
  have h1 := nhi_eq (A := A) u
  have h2 : 2 ≤ len u := by
    unfold len
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ u.height := Nat.pow_le_pow_right (by norm_num) hu
  unfold nmid
  omega

/-- A hull in a window of length at most `2^h` has its midpoint in the window and height at
most `h`. -/
private theorem hm_hullsIn_filter (hL : ∀ w, IsPure (L w)) {a b h : ℕ} (hh : b - a ≤ 2 ^ h)
    {u : DyadicNode D} (hu : u ∈ hullsIn A L τ x a b) :
    a ≤ nmid A u ∧ nmid A u < b ∧ u.height ≤ h := by
  obtain ⟨huH, hu1, hu2⟩ := mem_hullsIn.1 hu
  obtain ⟨hlm, hmh⟩ := hm_nmid_bounds (A := A) (hull_height_pos hL huH)
  have hlen := nhi_eq (A := A) u
  refine ⟨by omega, by omega, ?_⟩
  have : 2 ^ u.height ≤ 2 ^ h := by
    change len u ≤ 2 ^ h
    omega
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

/-- A candidate hull with midpoint in `[a, b)`: one of three answers (a hull of the window,
the hulls crossing `a` and `b`) passing the public midpoint and height filter. -/
private def hmCand (A : Partition X P)
    (o : Option (DyadicNode D) × Option (DyadicNode D) × Option (DyadicNode D)) (a b h : ℕ)
    (u : DyadicNode D) : Prop :=
  (o.1 = some u ∨ o.2.1 = some u ∨ o.2.2 = some u) ∧ a ≤ nmid A u ∧ nmid A u < b ∧
    u.height ≤ h

/-- **The candidates determine the extreme midpoint hulls**: every candidate is a hull with
midpoint in the window, and every such hull is dominated (for `R`) by a candidate, so the
`R`-least hulls with midpoint in the window are the `R`-least candidates. -/
private theorem hm_mid_char (hL : ∀ w, IsPure (L w)) {a b h : ℕ} (hh : b - a ≤ 2 ^ h)
    (p : Option (DyadicNode D)) (R : DyadicNode D → DyadicNode D → Prop)
    (hrefl : ∀ u, R u u) (htrans : ∀ u v w, R u v → R v w → R u w)
    (hanti : ∀ u v, IsHull A L τ x u → IsHull A L τ x v → R u v → R v u → u = v)
    (hp : ∀ u, p = some u → u ∈ hullsIn A L τ x a b)
    (hp' : ∀ w ∈ hullsIn A L τ x a b, ∃ u, p = some u ∧ R u w) :
    (∀ u, (u ∈ midHulls A L τ x a b h ∧ ∀ v ∈ midHulls A L τ x a b h, R u v) ↔
      (hmCand A (p, crossHull A L τ x a h, crossHull A L τ x b h) a b h u ∧
        ∀ v, hmCand A (p, crossHull A L τ x a h, crossHull A L τ x b h) a b h v → R u v)) ∧
    (midHulls (D := D) A L τ x a b h = ∅ ↔
      ∀ v, ¬ hmCand A (p, crossHull A L τ x a h, crossHull A L τ x b h) a b h v) := by
  have hSM : ∀ u, hmCand A (p, crossHull A L τ x a h, crossHull A L τ x b h) a b h u →
      u ∈ midHulls A L τ x a b h := by
    rintro u ⟨ho, hm1, hm2, hm3⟩
    refine mem_midHulls.2 ⟨?_, hm1, hm2, hm3⟩
    rcases ho with ho | ho | ho
    · exact (mem_hullsIn.1 (hp u ho)).1
    · exact (mem_crossHulls.1 ((crossHull_eq_some_iff).1 ho)).1
    · exact (mem_crossHulls.1 ((crossHull_eq_some_iff).1 ho)).1
  have hMS : ∀ w ∈ midHulls A L τ x a b h, ∃ u,
      hmCand A (p, crossHull A L τ x a h, crossHull A L τ x b h) a b h u ∧ R u w := by
    intro w hw
    obtain ⟨hwH, hw1, hw2, hw3⟩ := mem_midHulls.1 hw
    obtain ⟨hlm, hmh⟩ := hm_nmid_bounds (A := A) (hull_height_pos hL hwH)
    by_cases h1 : nlo A w < a
    · refine ⟨w, ⟨Or.inr (Or.inl ?_), hw1, hw2, hw3⟩, hrefl w⟩
      exact (crossHull_eq_some_iff).2 (mem_crossHulls.2 ⟨hwH, h1, by omega, hw3⟩)
    by_cases h2 : nhi A w ≤ b
    · obtain ⟨u, hpu, hRu⟩ := hp' w (mem_hullsIn.2 ⟨hwH, by omega, h2⟩)
      exact ⟨u, ⟨Or.inl hpu, hm_hullsIn_filter hL hh (hp u hpu)⟩, hRu⟩
    · refine ⟨w, ⟨Or.inr (Or.inr ?_), hw1, hw2, hw3⟩, hrefl w⟩
      exact (crossHull_eq_some_iff).2 (mem_crossHulls.2 ⟨hwH, by omega, by omega, hw3⟩)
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

private theorem hm_firstHull_le {a b : ℕ} {w : DyadicNode D}
    (hw : w ∈ hullsIn A L τ x a b) :
    ∃ u : DyadicNode D, firstHull A L τ x a b = some u ∧ nlo A u ≤ nlo A w := by
  rcases hf : firstHull (D := D) A L τ x a b with _ | u
  · rw [firstHull_eq_none_iff] at hf
    rw [hf] at hw
    exact absurd hw (Finset.notMem_empty w)
  · exact ⟨u, rfl, ((firstHull_eq_some_iff).1 hf).2 w hw⟩

private theorem hm_lastHull_le {a b : ℕ} {w : DyadicNode D}
    (hw : w ∈ hullsIn A L τ x a b) :
    ∃ u : DyadicNode D, lastHull A L τ x a b = some u ∧ nlo A w ≤ nlo A u := by
  rcases hf : lastHull (D := D) A L τ x a b with _ | u
  · rw [lastHull_eq_none_iff] at hf
    rw [hf] at hw
    exact absurd hw (Finset.notMem_empty w)
  · exact ⟨u, rfl, ((lastHull_eq_some_iff).1 hf).2 w hw⟩

/-- `firstMid` is a function of the first hull in the window and the two crossing hulls. -/
private theorem hm_firstMid_congr (hL : ∀ w, IsPure (L w)) {a b h : ℕ} (hh : b - a ≤ 2 ^ h)
    {x y : X}
    (hxy : (firstHull (D := D) A L τ x a b, crossHull (D := D) A L τ x a h,
      crossHull (D := D) A L τ x b h) =
      (firstHull A L τ y a b, crossHull A L τ y a h, crossHull A L τ y b h)) :
    firstMid (D := D) A L τ x a b h = firstMid A L τ y a b h := by
  have char := fun z : X => hm_mid_char (D := D) (x := z) hL hh (firstHull A L τ z a b)
    (fun u v => nlo A u ≤ nlo A v) (fun _ => le_rfl) (fun _ _ _ => le_trans)
    (fun _ _ hu hv h1 h2 => hull_eq_of_nlo_eq hu hv (le_antisymm h1 h2))
    (fun _ hu => ((firstHull_eq_some_iff).1 hu).1) (fun _ hw => hm_firstHull_le hw)
  rcases hx : firstMid (D := D) A L τ x a b h with _ | u
  · rw [firstMid_eq_none_iff, (char x).2] at hx
    symm
    rw [firstMid_eq_none_iff, (char y).2, ← hxy]
    exact hx
  · rw [firstMid_eq_some_iff, (char x).1] at hx
    symm
    rw [firstMid_eq_some_iff, (char y).1, ← hxy]
    exact hx

/-- `lastMid` is a function of the last hull in the window and the two crossing hulls. -/
private theorem hm_lastMid_congr (hL : ∀ w, IsPure (L w)) {a b h : ℕ} (hh : b - a ≤ 2 ^ h)
    {x y : X}
    (hxy : (lastHull (D := D) A L τ x a b, crossHull (D := D) A L τ x a h,
      crossHull (D := D) A L τ x b h) =
      (lastHull A L τ y a b, crossHull A L τ y a h, crossHull A L τ y b h)) :
    lastMid (D := D) A L τ x a b h = lastMid A L τ y a b h := by
  have char := fun z : X => hm_mid_char (D := D) (x := z) hL hh (lastHull A L τ z a b)
    (fun u v => nlo A v ≤ nlo A u) (fun _ => le_rfl) (fun _ _ _ h1 h2 => le_trans h2 h1)
    (fun _ _ hu hv h1 h2 => hull_eq_of_nlo_eq hu hv (le_antisymm h2 h1))
    (fun _ hu => ((lastHull_eq_some_iff).1 hu).1) (fun _ hw => hm_lastHull_le hw)
  rcases hx : lastMid (D := D) A L τ x a b h with _ | u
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

variable {k D : ℕ} {X P I S : Type} [Fintype X] [DecidableEq P] [Fintype I] [DecidableEq S]
  {A : Partition X P} {read : X → I → S} {c K C : ℝ} {L : ℕ × ℕ × P → TMat (k + 4)}

/-- **The paid crossing hull** at a public tick (`hid:hull-scan`). -/
theorem hasProfile_crossHull (hP : PureBound (k + 3) C) (hC : 0 ≤ C) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hS : A.HasStrongInterface read c K) (hL : ∀ w, IsPure (L w)) (τ : ℝ) (t h : ℕ) :
    HasProfile read (fun x => crossHull (D := D) A L τ x t h)
      (fun _ => 40 * accConst C * (1 + K) * c * Real.sqrt ((2 : ℝ) ^ h)) := by
  classical
  have ha : 0 ≤ accConst C * (1 + K) * c := by
    have := accConst_nonneg hC
    have : 0 ≤ 1 + K := by linarith
    positivity
  have has : 0 ≤ accConst C * (1 + K) * c * Real.sqrt ((2 : ℝ) ^ h) :=
    mul_nonneg ha (Real.sqrt_nonneg _)
  let f : X → List Bool := fun x =>
    (hmChain (D := D) A t h).toList.map fun u => decide (NodeSat A L τ x u)
  have hf : HasProfile read f
      (fun _ => 8 * accConst C * (1 + K) * c * Real.sqrt ((2 : ℝ) ^ h)) := by
    refine (hasProfile_mapList (read := read) (hmChain (D := D) A t h).toList
      (fun u x => decide (NodeSat A L τ x u))
      (fun u _ => 2 * accConst C * (1 + K) * c * Real.sqrt (len u))
      fun u _ => hasProfile_nodeSat hP hC hc hK hS hL τ u).mono fun _ => ?_
    rw [Finset.sum_map_toList, ← Finset.mul_sum]
    have h2 : 0 ≤ 2 * accConst C * (1 + K) * c := by linarith
    calc 2 * accConst C * (1 + K) * c * ∑ u ∈ hmChain (D := D) A t h, Real.sqrt (len u : ℝ)
        ≤ 2 * accConst C * (1 + K) * c * (4 * Real.sqrt ((2 : ℝ) ^ h)) :=
          mul_le_mul_of_nonneg_left (hm_chain_sum t h) h2
      _ = 8 * accConst C * (1 + K) * c * Real.sqrt ((2 : ℝ) ^ h) := by ring
  let g : X → Bool × Bool := fun x => hmKids A L τ (hmLow (D := D) A L τ x t h) x
  have hg : ∀ r, HasProfile (fun z : {x // f x = r} => read z.1) (fun z => g z.1)
      (fun _ => 4 * accConst C * (1 + K) * c * Real.sqrt ((2 : ℝ) ^ h)) := by
    intro r
    rcases isEmpty_or_nonempty {x // f x = r} with hE | ⟨⟨z₀, hz₀⟩⟩
    · exact Partition.hasProfile_of_isEmpty _ _ _
    have hlow : ∀ z : {x // f x = r}, hmLow (D := D) A L τ z.1 t h = hmLow A L τ z₀ t h :=
      fun z => hm_low_congr (z.2.trans hz₀.symm)
    have hfun : (fun z : {x // f x = r} => g z.1) =
        fun z => hmKids A L τ (hmLow (D := D) A L τ z₀ t h) z.1 := by
      funext z
      simp only [g, hlow z]
    rw [hfun]
    rcases hv : hmLow (D := D) A L τ z₀ t h with _ | v
    · exact (HasProfile.const _ _ fun _ _ => rfl).mono fun _ => by linarith
    have hvh : v.height ≤ h :=
      (hm_mem_chain.1 (Finset.mem_filter.1 (hm_pick_some hv).1).1).2.2
    by_cases hpos : 0 < v.height
    · simp only [hmKids, hpos, ↓reduceDIte]
      refine (((hasProfile_nodeSat hP hC hc hK hS hL τ (v.left hpos)).comap Subtype.val).pair
        ((hasProfile_nodeSat hP hC hc hK hS hL τ (v.right hpos)).comap Subtype.val)).mono
        fun _ => ?_
      have hl : ((len (v.left hpos) : ℕ) : ℝ) ≤ (2 : ℝ) ^ h := by
        have : len (v.left hpos) ≤ 2 ^ h :=
          Nat.pow_le_pow_right (by norm_num) (by simp only [DyadicNode.left]; omega)
        exact_mod_cast this
      have hr : ((len (v.right hpos) : ℕ) : ℝ) ≤ (2 : ℝ) ^ h := by
        have : len (v.right hpos) ≤ 2 ^ h :=
          Nat.pow_le_pow_right (by norm_num) (by simp only [DyadicNode.right]; omega)
        exact_mod_cast this
      have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl) ha
      have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) ha
      linarith
    · simp only [hmKids, hpos, ↓reduceDIte]
      exact (HasProfile.const _ _ fun _ _ => rfl).mono fun _ => by linarith
  refine ((hf.seq (d := fun _ => 4 * accConst C * (1 + K) * c * Real.sqrt ((2 : ℝ) ^ h))
    hg).output (fun x => crossHull (D := D) A L τ x t h) ?_).mono fun _ => ?_
  · intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨hfxy, hgxy⟩ := hxy
    have hlow : hmLow (D := D) A L τ x t h = hmLow A L τ y t h := hm_low_congr hfxy
    rw [hm_crossHull_eq hL, hm_crossHull_eq hL, ← hlow]
    simp only [g, ← hlow] at hgxy
    revert hgxy
    rcases hmLow (D := D) A L τ x t h with _ | v
    · exact fun _ => rfl
    · intro hgxy
      simp only [hgxy]
  · linarith

/-- **The first hull midpoint in a public window**, among hulls of height at most `h`
(`hid:hull-scan`). -/
theorem hasProfile_firstMid (hP : PureBound (k + 3) C) (hC : 0 ≤ C) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hS : A.HasStrongInterface read c K) (hL : ∀ w, IsPure (L w)) (τ : ℝ) {a b h : ℕ}
    (ha : A.lo ≤ a) (hab : a ≤ b) (hb : b ≤ A.lo + 2 ^ D) (hh : b - a ≤ 2 ^ h) :
    HasProfile read (fun x => firstMid (D := D) A L τ x a b h)
      (fun _ => 400 * accConst C * (1 + K) * c * Real.sqrt ((2 : ℝ) ^ h)) := by
  classical
  have hA : 0 ≤ accConst C * (1 + K) * c := by
    have := accConst_nonneg hC
    have : 0 ≤ 1 + K := by linarith
    positivity
  have hsq : Real.sqrt ((b - a : ℕ) : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ h) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hh)
  refine (((hasProfile_firstHull hP hC hc hK hS hL τ ha hab hb).pair
    ((hasProfile_crossHull hP hC hc hK hS hL τ a h).pair
      (hasProfile_crossHull hP hC hc hK hS hL τ b h))).output
    (fun x => firstMid (D := D) A L τ x a b h) fun _ _ hxy => hm_firstMid_congr hL hh hxy).mono
    fun _ => ?_
  have h1 := mul_le_mul_of_nonneg_left hsq hA
  have h2 := mul_nonneg hA (Real.sqrt_nonneg ((2 : ℝ) ^ h))
  linarith

/-- **The last hull midpoint in a public window**, among hulls of height at most `h`
(`hid:hull-scan`). -/
theorem hasProfile_lastMid (hP : PureBound (k + 3) C) (hC : 0 ≤ C) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hS : A.HasStrongInterface read c K) (hL : ∀ w, IsPure (L w)) (τ : ℝ) {a b h : ℕ}
    (ha : A.lo ≤ a) (hab : a ≤ b) (hb : b ≤ A.lo + 2 ^ D) (hh : b - a ≤ 2 ^ h) :
    HasProfile read (fun x => lastMid (D := D) A L τ x a b h)
      (fun _ => 400 * accConst C * (1 + K) * c * Real.sqrt ((2 : ℝ) ^ h)) := by
  classical
  have hA : 0 ≤ accConst C * (1 + K) * c := by
    have := accConst_nonneg hC
    have : 0 ≤ 1 + K := by linarith
    positivity
  have hsq : Real.sqrt ((b - a : ℕ) : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ h) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hh)
  refine (((hasProfile_lastHull hP hC hc hK hS hL τ ha hab hb).pair
    ((hasProfile_crossHull hP hC hc hK hS hL τ a h).pair
      (hasProfile_crossHull hP hC hc hK hS hL τ b h))).output
    (fun x => lastMid (D := D) A L τ x a b h) fun _ _ hxy => hm_lastMid_congr hL hh hxy).mono
    fun _ => ?_
  have h1 := mul_le_mul_of_nonneg_left hsq hA
  have h2 := mul_nonneg hA (Real.sqrt_nonneg ((2 : ℝ) ^ h))
  linarith

end Cost

end MonoidProduct.HiddenAtoms.Unitriangular
