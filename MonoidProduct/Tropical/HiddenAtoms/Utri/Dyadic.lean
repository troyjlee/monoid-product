import MonoidProduct.Tropical.HiddenAtoms.Utri.Saturation
import MonoidProduct.Tropical.OrderedGapCover

set_option linter.style.header false

/-!
# The physical dyadic tree and its saturated hulls

`hid:dyadic` and the semantic part of `hid:node-geometry` and `hid:gap` of
`square-root-products-and-optimization.tex`, for pure letters of width `k + 4`.

The tree is the fixed dyadic tree `DyadicNode D` of the array development, placed on the
host: the node `u` is the tick interval `[nlo u, nhi u) = [lo + u.lo, lo + u.hi)` of length
`len u = 2^height`.  Nodes past the host end are allowed; they are assigned no atom.  A node
is assigned exactly the atoms whose **center** lies in its interval (`nStarts`), with the
half-open convention, and its word is their ordered product (`nprod`).  The assignment and
the tree depend only on the original input, never on a later restriction.

* `nprod_split`: a node's word is the product of its children's words.
* `nodeSat_hereditary`: saturation (`NodeSat`) passes to ancestors; `IsHull` is minimal
  saturation in the fixed tree (`DyadicNode.Minimal`), and the generic tree lemmas give
  `isHull_iff_children` and `nodeSat_iff_exists_hull`.
* `mass_lt_of_two_le_card`: a node with at least two atoms assigns only atoms of mass below
  `2 |Q|`; in particular every atom assigned to a saturated node does
  (`mass_lt_of_nodeSat`).
* `hull_children_nonempty`, `hull_span` (`hid:hull-span`): both children of a hull have
  atoms, and the whole-atom span `[f, e)` of the hull's word satisfies
  `m - 3h/2 ≤ f < m < e ≤ m + 3h/2` for its midpoint `m` and length `h`.
* `hull_separated`, `hull_disjoint`: distinct hulls have disjoint intervals and words.
* `hull_cap_eq` (`hid:hull-cross`): the capped word of a hull is its proper word with the
  capped interior cross of its two children as top entry.
* `tile_mass_le` (`hid:gap`): a maximal dyadic tile of a whole-atom window assigns only atoms
  of mass at most `4 |Q|`.
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.HiddenAtoms.NeighborOr
open MonoidProduct.Tropical.PureOptimizationSplit MonoidProduct.Tropical.CappedProduct

variable {k D : ℕ} {X P : Type} (A : Partition X P)

/-! ## Nodes on the host -/

/-- The left end tick of a node. -/
def nlo (u : DyadicNode D) : ℕ := A.lo + u.lo

/-- The right end tick (excluded) of a node. -/
def nhi (u : DyadicNode D) : ℕ := A.lo + u.hi

/-- The length `2^height` of a node. -/
def len (u : DyadicNode D) : ℕ := 2 ^ u.height

/-- The midpoint tick of a node (exact for positive height). -/
def nmid (u : DyadicNode D) : ℕ := (nlo A u + nhi A u) / 2

/-- **The atoms assigned to a node**: those whose center lies in its interval. -/
noncomputable def nStarts (x : X) (u : DyadicNode D) : Finset ℕ :=
  cStarts A x (nlo A u) (nhi A u)

/-- **The word of a node**: the ordered product of the letters of its assigned atoms. -/
noncomputable def nprod (L : ℕ × ℕ × P → TMat k) (u : DyadicNode D) (x : X) : TMat k :=
  cprod A L (nlo A u) (nhi A u) x

/-- A saturated node. -/
def NodeSat (L : ℕ × ℕ × P → TMat (k + 4)) (τ : ℝ) (x : X) (u : DyadicNode D) : Prop :=
  Sat τ (nprod A L u x)

/-- **A hull**: a minimal saturated node of the fixed tree. -/
def IsHull (L : ℕ × ℕ × P → TMat (k + 4)) (τ : ℝ) (x : X) (u : DyadicNode D) : Prop :=
  DyadicNode.Minimal (NodeSat A L τ x) u

variable {A}

theorem len_pos (u : DyadicNode D) : 0 < len u := Nat.two_pow_pos _

theorem nlo_lt_nhi (u : DyadicNode D) : nlo A u < nhi A u := by
  have := u.lo_lt_hi
  unfold nlo nhi
  omega

private theorem dy_pow (u : DyadicNode D) (h : 0 < u.height) :
    2 ^ u.height = 2 * 2 ^ (u.height - 1) := by
  rw [← pow_succ']
  congr 1
  omega

theorem nhi_eq (u : DyadicNode D) : nhi A u = nlo A u + len u := by
  simp only [nhi, nlo, len, DyadicNode.hi, DyadicNode.lo]
  ring

theorem nlo_left (u : DyadicNode D) (h : 0 < u.height) : nlo A (u.left h) = nlo A u := by
  simp only [nlo, DyadicNode.lo, DyadicNode.left]
  rw [dy_pow u h]
  ring

theorem nhi_right (u : DyadicNode D) (h : 0 < u.height) : nhi A (u.right h) = nhi A u := by
  simp only [nhi, DyadicNode.hi, DyadicNode.right]
  rw [dy_pow u h]
  ring

theorem nhi_left (u : DyadicNode D) (h : 0 < u.height) :
    nhi A (u.left h) = nlo A (u.right h) := by
  simp only [nhi, nlo, DyadicNode.hi, DyadicNode.lo, DyadicNode.left, DyadicNode.right]

theorem nhi_left_eq_nmid (u : DyadicNode D) (h : 0 < u.height) :
    nhi A (u.left h) = nmid A u := by
  simp only [nmid, nhi, nlo, DyadicNode.hi, DyadicNode.lo, DyadicNode.left]
  rw [dy_pow u h]
  have he : A.lo + u.prefix * (2 * 2 ^ (u.height - 1)) +
      (A.lo + (u.prefix + 1) * (2 * 2 ^ (u.height - 1))) =
      2 * (A.lo + (2 * u.prefix + 1) * 2 ^ (u.height - 1)) := by ring
  rw [he, Nat.mul_div_cancel_left _ two_pos]

theorem len_child (u : DyadicNode D) (h : 0 < u.height) :
    2 * len (u.left h) = len u ∧ 2 * len (u.right h) = len u := by
  simp only [len, DyadicNode.left, DyadicNode.right]
  rw [dy_pow u h]
  exact ⟨rfl, rfl⟩

/-- Descendants lie inside their ancestors. -/
theorem nlo_le_of_below {u v : DyadicNode D} (h : u.Below v) :
    nlo A v ≤ nlo A u ∧ nhi A u ≤ nhi A v := by
  have hw : u.positions ⊆ DyadicNode.window D v.lo v.hi := fun i hi =>
    DyadicNode.mem_window.2 (DyadicNode.mem_positions_iff.1 (h.2 hi))
  have := (DyadicNode.positions_subset_window_iff u v.lo v.hi).1 hw
  unfold nlo nhi
  omega

theorem nhi_le_of_le (u : DyadicNode D) : nhi A u ≤ A.lo + 2 ^ D := by
  have := u.hi_le_length
  unfold nhi
  omega

variable {x : X}

theorem nStarts_subset_of_below {u v : DyadicNode D} (h : u.Below v) :
    nStarts A x u ⊆ nStarts A x v := by
  intro s hs
  obtain ⟨h1, h2⟩ := nlo_le_of_below (A := A) h
  rw [nStarts, mem_cStarts] at hs ⊢
  exact ⟨hs.1, le_trans (by exact_mod_cast h1) hs.2.1,
    lt_of_lt_of_le hs.2.2 (by exact_mod_cast h2)⟩

/-- **A node's word is the product of its children's words.** -/
theorem nprod_split {k : ℕ} (L : ℕ × ℕ × P → TMat k) (u : DyadicNode D) (h : 0 < u.height)
    (x : X) : nprod A L u x = tmul (nprod A L (u.left h) x) (nprod A L (u.right h) x) := by
  have h1 : (nlo A u : ℝ) ≤ nhi A (u.left h) := by
    rw [← nlo_left (A := A) u h]
    exact_mod_cast (nlo_lt_nhi _).le
  have h2 : (nhi A (u.left h) : ℝ) ≤ nhi A u := by
    rw [nhi_left, ← nhi_right (A := A) u h]
    exact_mod_cast (nlo_lt_nhi _).le
  unfold nprod
  rw [cprod_split L h1 h2, nlo_left, nhi_left, nhi_right]

theorem nStarts_split (u : DyadicNode D) (h : 0 < u.height) :
    nStarts A x u = nStarts A x (u.left h) ∪ nStarts A x (u.right h) := by
  have h1 : (nlo A u : ℝ) ≤ nhi A (u.left h) := by
    rw [← nlo_left (A := A) u h]
    exact_mod_cast (nlo_lt_nhi _).le
  have h2 : (nhi A (u.left h) : ℝ) ≤ nhi A u := by
    rw [nhi_left, ← nhi_right (A := A) u h]
    exact_mod_cast (nlo_lt_nhi _).le
  unfold nStarts
  rw [cStarts_split h1 h2, nlo_left, nhi_left, nhi_right]

/-! ## Saturation and hulls -/

variable {L : ℕ × ℕ × P → TMat (k + 4)} {τ : ℝ}

private theorem dy_sat_of_below (hL : ∀ w, IsPure (L w)) {u v : DyadicNode D}
    (h : u.Below v) (hs : NodeSat A L τ x u) : NodeSat A L τ x v := by
  obtain ⟨h1, h2⟩ := nlo_le_of_below (A := A) h
  exact sat_cprod_mono hL τ (by exact_mod_cast h1) (by exact_mod_cast (nlo_lt_nhi u).le)
    (by exact_mod_cast h2) hs

private theorem dy_center_add_one_le {s t : ℕ} (ht : t ∈ A.starts x)
    (hst : s < t) : A.center x s + 1 ≤ A.center x t := by
  have h1 : A.stop x s ≤ t := stop_le (mem_starts.1 ht).1 hst
  have h2 : t < A.stop x t := lt_stop (mem_starts.1 ht).2
  have h1' : (A.stop x s : ℝ) ≤ t := by exact_mod_cast h1
  have h2' : (t : ℝ) + 1 ≤ A.stop x t := by exact_mod_cast h2
  have h3 : (s : ℝ) + 1 ≤ t := by exact_mod_cast hst
  simp only [Partition.center]
  linarith

/-- **Saturation passes to ancestors.** -/
theorem nodeSat_hereditary (hL : ∀ w, IsPure (L w)) (τ : ℝ) (x : X) :
    DyadicNode.Hereditary (NodeSat (D := D) A L τ x) := by
  intro u v h hs
  exact dy_sat_of_below hL h hs

/-- A node of height zero is unsaturated. -/
theorem not_nodeSat_leaf (hL : ∀ w, IsPure (L w)) (u : DyadicNode D) (hu : u.height = 0) :
    ¬ NodeSat A L τ x u := by
  intro hsat
  refine not_sat_cprod_of_card_le_one hL τ ?_ hsat
  rw [Finset.card_le_one]
  have hlen : (nhi A u : ℝ) = nlo A u + 1 := by
    rw [nhi_eq, len, hu]
    push_cast
    ring
  have key : ∀ s ∈ nStarts A x u, ∀ t ∈ nStarts A x u, ¬ s < t := by
    intro s hs t ht hst
    rw [nStarts, mem_cStarts] at hs ht
    have := dy_center_add_one_le ht.1 hst
    linarith [hs.2.1, ht.2.2]
  intro s hs t ht
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key s hs t ht h
  · exact key t ht s hs h

theorem two_le_card_of_nodeSat (hL : ∀ w, IsPure (L w)) {u : DyadicNode D}
    (hu : NodeSat A L τ x u) : 2 ≤ (nStarts A x u).card :=
  two_le_card_of_sat hL hu

theorem isHull_iff_children (hL : ∀ w, IsPure (L w)) (u : DyadicNode D) :
    IsHull A L τ x u ↔ NodeSat A L τ x u ∧
      ∃ h : 0 < u.height, ¬ NodeSat A L τ x (u.left h) ∧ ¬ NodeSat A L τ x (u.right h) := by
  exact DyadicNode.minimal_iff_children (nodeSat_hereditary hL τ x)
    (fun v hv => not_nodeSat_leaf hL v hv) u

/-- **A node is saturated exactly when it contains a hull.** -/
theorem nodeSat_iff_exists_hull (hL : ∀ w, IsPure (L w)) (u : DyadicNode D) :
    NodeSat A L τ x u ↔ ∃ v, v.Below u ∧ IsHull A L τ x v := by
  exact DyadicNode.marked_iff_contains_minimal (nodeSat_hereditary hL τ x) u

theorem hull_height_pos (hL : ∀ w, IsPure (L w)) {u : DyadicNode D}
    (hu : IsHull A L τ x u) : 0 < u.height :=
  ((isHull_iff_children hL u).1 hu).2.1

/-- **Mass cap of a node with two atoms.** -/
theorem mass_lt_of_two_le_card {u : DyadicNode D} (h : 2 ≤ (nStarts A x u).card) {s : ℕ}
    (hs : s ∈ nStarts A x u) : A.mass x s < 2 * len u := by
  obtain ⟨t, ht, hts⟩ := Finset.exists_mem_ne (by omega : 1 < (nStarts A x u).card) s
  have hm := mass_lt_of_two hs ht hts.symm
  have hl : (nhi A u : ℝ) - nlo A u = len u := by
    rw [nhi_eq]
    push_cast
    ring
  rw [hl] at hm
  exact_mod_cast hm

theorem mass_lt_of_nodeSat (hL : ∀ w, IsPure (L w)) {u : DyadicNode D}
    (hu : NodeSat A L τ x u) {s : ℕ} (hs : s ∈ nStarts A x u) : A.mass x s < 2 * len u :=
  mass_lt_of_two_le_card (two_le_card_of_nodeSat hL hu) hs

/-- Both children of a hull have atoms. -/
theorem hull_children_nonempty (hL : ∀ w, IsPure (L w)) {u : DyadicNode D}
    (hu : IsHull A L τ x u) (h : 0 < u.height) :
    (nStarts A x (u.left h)).Nonempty ∧ (nStarts A x (u.right h)).Nonempty := by
  obtain ⟨hs, _, hl, hr⟩ := (isHull_iff_children hL u).1 hu
  have hsplit := nprod_split (A := A) L u h x
  constructor
  · rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hle : nprod A L (u.left h) x = tone (k + 4) := cprod_of_empty L he
    rw [hle, tone_tmul] at hsplit
    have : NodeSat A L τ x (u.right h) := by
      unfold NodeSat
      rw [← hsplit]
      exact hs
    exact hr this
  · rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hre : nprod A L (u.right h) x = tone (k + 4) := cprod_of_empty L he
    rw [hre, tmul_tone] at hsplit
    have : NodeSat A L τ x (u.left h) := by
      unfold NodeSat
      rw [← hsplit]
      exact hs
    exact hl this

theorem hull_nonempty (hL : ∀ w, IsPure (L w)) {u : DyadicNode D} (hu : IsHull A L τ x u) :
    (nStarts A x u).Nonempty := by
  have := two_le_card_of_nodeSat hL hu.1
  exact Finset.card_pos.1 (by omega)

private theorem dy_center_le_center {s t : ℕ} (hs : s ∈ A.starts x) (ht : t ∈ A.starts x)
    (hst : s ≤ t) : A.center x s ≤ A.center x t := by
  rcases hst.lt_or_eq with h | rfl
  · exact (center_lt_center hs ht h).le
  · exact le_rfl

/-- **The span of a hull** (`hid:hull-span`): its first atom starts in
`[m - 3h/2, m)` and its last atom ends in `(m, m + 3h/2]`. -/
theorem hull_span (hL : ∀ w, IsPure (L w)) {u : DyadicNode D} (hu : IsHull A L τ x u)
    (hne : (nStarts A x u).Nonempty) :
    2 * nmid A u ≤ 2 * (nStarts A x u).min' hne + 3 * len u ∧
      (nStarts A x u).min' hne < nmid A u ∧
      nmid A u < A.stop x ((nStarts A x u).max' hne) ∧
      2 * A.stop x ((nStarts A x u).max' hne) ≤ 2 * nmid A u + 3 * len u := by
  have hp := hull_height_pos hL hu
  obtain ⟨⟨s₀, hs₀⟩, ⟨t₀, ht₀⟩⟩ := hull_children_nonempty hL hu hp
  have hs₀u : s₀ ∈ nStarts A x u := nStarts_subset_of_below (u.left_below hp) hs₀
  have ht₀u : t₀ ∈ nStarts A x u := nStarts_subset_of_below (u.right_below hp) ht₀
  have hmS := Finset.min'_mem _ hne
  have hms₀ : (nStarts A x u).min' hne ≤ s₀ := Finset.min'_le _ _ hs₀u
  have hMS := Finset.max'_mem _ hne
  have hMt₀ : t₀ ≤ (nStarts A x u).max' hne := Finset.le_max' _ _ ht₀u
  have hmm := mass_lt_of_nodeSat hL hu.1 hmS
  have hMm := mass_lt_of_nodeSat hL hu.1 hMS
  generalize (nStarts A x u).min' hne = m at hmS hms₀ hmm ⊢
  generalize (nStarts A x u).max' hne = M at hMS hMt₀ hMm ⊢
  -- coordinates
  have e1 := nhi_left_eq_nmid (A := A) u hp
  have e2 := nhi_eq (A := A) (u.left hp)
  have e3 := nlo_left (A := A) u hp
  have e4 := (len_child u hp).1
  have e5 := nhi_eq (A := A) u
  have e6 := nhi_left (A := A) u hp
  have hmid : (nmid A u : ℝ) = nlo A u + len (u.left hp) := by
    exact_mod_cast (by omega : nmid A u = nlo A u + len (u.left hp))
  have hlen : (len u : ℝ) = 2 * len (u.left hp) := by exact_mod_cast e4.symm
  have hhi : (nhi A u : ℝ) = nlo A u + len u := by exact_mod_cast e5
  have hlhi : (nhi A (u.left hp) : ℝ) = nmid A u := by exact_mod_cast e1
  have hrlo : (nlo A (u.right hp) : ℝ) = nmid A u := by exact_mod_cast (e6.symm.trans e1)
  have hmm' : (A.mass x m : ℝ) < 2 * len u := by exact_mod_cast hmm
  have hMm' : (A.mass x M : ℝ) < 2 * len u := by exact_mod_cast hMm
  rw [nStarts, mem_cStarts] at hs₀ ht₀ hmS hMS
  have c1 := dy_center_le_center hmS.1 hs₀.1 hms₀
  have c2 := dy_center_le_center ht₀.1 hMS.1 hMt₀
  have c3 := center_sub_start hmS.1
  have c4 := stop_sub_center hMS.1
  have c5 := start_lt_center hmS.1
  have c6 := center_lt_stop hMS.1
  have hs₀c := hs₀.2.2
  have ht₀c := ht₀.2.1
  rw [hlhi] at hs₀c
  rw [hrlo] at ht₀c
  have hm1 := hmS.2.1
  have hM2 := hMS.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (2 * nmid A u : ℝ) ≤ 2 * m + 3 * len u := by linarith
    exact_mod_cast this
  · have : (m : ℝ) < nmid A u := by linarith
    exact_mod_cast this
  · have : (nmid A u : ℝ) < A.stop x M := by linarith
    exact_mod_cast this
  · have : (2 * A.stop x M : ℝ) ≤ 2 * nmid A u + 3 * len u := by linarith
    exact_mod_cast this

/-- **Distinct hulls have disjoint intervals.** -/
theorem hull_separated {u v : DyadicNode D} (hu : IsHull A L τ x u)
    (hv : IsHull A L τ x v) (hne : u ≠ v) : nhi A u ≤ nlo A v ∨ nhi A v ≤ nlo A u := by
  have hd := DyadicNode.Minimal.disjoint hu hv hne
  unfold nlo nhi
  rcases le_total u.lo v.lo with h | h
  · have := DyadicNode.WindowHullSearch.hi_le_lo_of_disjoint_of_lo_le hd h
    omega
  · have := DyadicNode.WindowHullSearch.hi_le_lo_of_disjoint_of_lo_le hd.symm h
    omega

/-- **Distinct hulls have disjoint words.** -/
theorem hull_disjoint {u v : DyadicNode D} (hu : IsHull A L τ x u)
    (hv : IsHull A L τ x v) (hne : u ≠ v) : Disjoint (nStarts A x u) (nStarts A x v) := by
  rw [Finset.disjoint_left]
  intro s hsu hsv
  rw [nStarts, mem_cStarts] at hsu hsv
  rcases hull_separated hu hv hne with h | h
  · have : (nhi A u : ℝ) ≤ nlo A v := by exact_mod_cast h
    linarith [hsu.2.2, hsv.2.1]
  · have : (nhi A v : ℝ) ≤ nlo A u := by exact_mod_cast h
    linarith [hsv.2.2, hsu.2.1]

/-- Distinct hulls are ordered by their left ends. -/
theorem hull_eq_of_nlo_eq {u v : DyadicNode D}
    (hu : IsHull A L τ x u) (hv : IsHull A L τ x v) (h : nlo A u = nlo A v) : u = v := by
  by_contra hne
  have := nlo_lt_nhi (A := A) u
  have := nlo_lt_nhi (A := A) v
  rcases hull_separated hu hv hne with h' | h' <;> omega

/-- **The capped word of a hull** (`hid:hull-cross`): the proper word, with the capped
interior cross of the two children's words as top entry. -/
theorem hull_cap_eq (hL : ∀ w, IsPure (L w)) {u : DyadicNode D} (hu : IsHull A L τ x u)
    (h : 0 < u.height) :
    cap τ (nprod A L u x) = fun i j =>
      if i = 0 ∧ j = Fin.last (k + 3) then
        capValue τ ((Finset.Ioo 0 (Fin.last (k + 3))).sup fun t =>
          nprod A L (u.left h) x 0 t + nprod A L (u.right h) x t (Fin.last (k + 3)))
      else nprod A L u x i j := by
  obtain ⟨_, _, hl, hr⟩ := (isHull_iff_children hL u).1 hu
  funext i j
  by_cases hij : i = 0 ∧ j = Fin.last (k + 3)
  · rw [ite_eq_left hij]
    obtain ⟨rfl, rfl⟩ := hij
    rw [cap_top, nprod_split (A := A) L u h x]
    exact capValue_top_tmul_eq_cross (isUtri_cprod (fun w => (hL w).toIsUtri) _ _ x)
      (isUtri_cprod (fun w => (hL w).toIsUtri) _ _ x) (top_le_of_not_sat hL hl)
      (top_le_of_not_sat hL hr)
  · rw [ite_eq_right hij, cap_proper τ _ i j hij]

/-! ## Whole-atom windows -/

/-- A node inside a whole-atom window assigns only atoms of that window. -/
theorem mem_subStarts_of_nStarts {g₁ g₂ : ℕ} (h₁ : g₁ ∈ A.bd x) (h₂ : g₂ ∈ A.bd x)
    {u : DyadicNode D} (hu : g₁ ≤ nlo A u ∧ nhi A u ≤ g₂) {s : ℕ} (hs : s ∈ nStarts A x u) :
    s ∈ subStarts A x (g₁, g₂) ∧ A.stop x s ≤ g₂ := by
  rw [nStarts, mem_cStarts] at hs
  obtain ⟨hs, hc1, hc2⟩ := hs
  have h1 : (g₁ : ℝ) ≤ A.center x s := le_trans (by exact_mod_cast hu.1) hc1
  have h2 : A.center x s < g₂ := lt_of_lt_of_le hc2 (by exact_mod_cast hu.2)
  have hg1 := le_of_le_center h₁ hs h1
  have hg2 := lt_of_center_lt hs h2
  refine ⟨?_, stop_le h₂ hg2⟩
  simp only [subStarts, Finset.mem_filter]
  exact ⟨hs, hg1, hg2⟩

/-- **Tile mass cap** (`hid:gap`): a maximal dyadic tile of a whole-atom window assigns only
atoms of mass at most four times its length. -/
theorem tile_mass_le {g₁ g₂ : ℕ} (h₁ : g₁ ∈ A.bd x) (h₂ : g₂ ∈ A.bd x) (hlo : A.lo ≤ g₁)
    (hD : g₂ ≤ A.lo + 2 ^ D) {u : DyadicNode D}
    (hu : u ∈ DyadicNode.maximalCover (DyadicNode.window D (g₁ - A.lo) (g₂ - A.lo))) {s : ℕ}
    (hs : s ∈ nStarts A x u) : A.mass x s ≤ 4 * len u := by
  rw [DyadicNode.mem_maximalCover] at hu
  obtain ⟨hW, hmax⟩ := hu
  have hb := (DyadicNode.positions_subset_window_iff u _ _).1 hW
  have hlohi := u.lo_lt_hi
  have hin : g₁ ≤ nlo A u ∧ nhi A u ≤ g₂ := by
    unfold nlo nhi
    omega
  obtain ⟨hsub, hstop⟩ := mem_subStarts_of_nStarts h₁ h₂ hin hs
  simp only [subStarts, Finset.mem_filter] at hsub
  obtain ⟨hst, hg1, -⟩ := hsub
  have hmass : A.mass x s = A.stop x s - s := mass_of_mem (mem_starts.1 hst).1
  rcases lt_or_eq_of_le u.height_le with hD' | hD'
  · have hup := u.below_parent hD'
    have hnp : ¬ (u.parent hD').positions ⊆
        DyadicNode.window D (g₁ - A.lo) (g₂ - A.lo) := by
      intro hp
      have hh := congrArg DyadicNode.height (hmax _ hup hp)
      change u.height + 1 = u.height at hh
      omega
    rw [DyadicNode.positions_subset_window_iff] at hnp
    obtain ⟨hp1, hp2⟩ := nlo_le_of_below (A := A) hup
    have hpe := nhi_eq (A := A) (u.parent hD')
    have hlp : len (u.parent hD') = 2 * len u := by
      change 2 ^ (u.height + 1) = 2 * 2 ^ u.height
      rw [pow_succ']
    rw [nStarts, mem_cStarts] at hs
    have hc1 := hs.2.1
    have hc2 := hs.2.2
    have hp1' : (nlo A (u.parent hD') : ℝ) ≤ nlo A u := by exact_mod_cast hp1
    have hp2' : (nhi A u : ℝ) ≤ nhi A (u.parent hD') := by exact_mod_cast hp2
    have hpe' : (nhi A (u.parent hD') : ℝ) = nlo A (u.parent hD') + 2 * len u := by
      exact_mod_cast (hpe.trans (by rw [hlp]))
    by_cases hcase : nlo A (u.parent hD') < g₁
    · have hm := mass_le_of_le_start hst hg1
      have hcase' : (nlo A (u.parent hD') : ℝ) < g₁ := by exact_mod_cast hcase
      have : (A.mass x s : ℝ) < 4 * len u := by linarith
      exact_mod_cast this.le
    · have hcase2 : g₂ < nhi A (u.parent hD') := by
        unfold nlo nhi at *
        omega
      have hm := mass_le_of_stop_le hst hstop
      have hcase' : (g₂ : ℝ) < nhi A (u.parent hD') := by exact_mod_cast hcase2
      have : (A.mass x s : ℝ) < 4 * len u := by linarith
      exact_mod_cast this.le
  · have hl : len u = 2 ^ D := by rw [len, hD']
    have := len_pos u
    omega

/-- **A whole-atom window without a hull has unsaturated tiles.** -/
theorem tile_not_nodeSat (hL : ∀ w, IsPure (L w)) {g₁ g₂ : ℕ} (hlo : A.lo ≤ g₁)
    (hfree : ∀ v : DyadicNode D, IsHull A L τ x v → ¬ (g₁ ≤ nlo A v ∧ nhi A v ≤ g₂))
    {u : DyadicNode D}
    (hu : u ∈ DyadicNode.maximalCover (DyadicNode.window D (g₁ - A.lo) (g₂ - A.lo))) :
    ¬ NodeSat A L τ x u := by
  intro hsat
  obtain ⟨v, hvu, hv⟩ := (nodeSat_iff_exists_hull hL u).1 hsat
  rw [DyadicNode.mem_maximalCover] at hu
  have hb := (DyadicNode.positions_subset_window_iff u _ _).1 hu.1
  have hlohi := u.lo_lt_hi
  have hin : g₁ ≤ nlo A u ∧ nhi A u ≤ g₂ := by
    unfold nlo nhi
    omega
  obtain ⟨h1, h2⟩ := nlo_le_of_below (A := A) hvu
  exact hfree v hv ⟨hin.1.trans h1, h2.trans hin.2⟩

private theorem dy_cprod_tiles {k : ℕ} (L : ℕ × ℕ × P → TMat k) (x : X) {a b : ℕ}
    {us : List (DyadicNode D)} (h : DyadicNode.Tiles a b us) :
    cprod A L ((A.lo + a : ℕ) : ℝ) ((A.lo + b : ℕ) : ℝ) x =
      lprod (us.map fun u => nprod A L u x) := by
  induction us generalizing a with
  | nil =>
    change a = b at h
    subst h
    rw [List.map_nil, lprod_nil]
    apply cprod_of_empty
    rw [Finset.eq_empty_iff_forall_notMem]
    intro s hs
    rw [mem_cStarts] at hs
    linarith [hs.2.1, hs.2.2]
  | cons u us ih =>
    change u.lo = a ∧ DyadicNode.Tiles u.hi b us at h
    obtain ⟨hua, ht⟩ := h
    have hle := ht.le
    have hlt := u.lo_lt_hi
    subst hua
    rw [List.map_cons, lprod_cons, ← ih ht,
      cprod_split L (m := ((A.lo + u.hi : ℕ) : ℝ))
        (by exact_mod_cast (by omega : A.lo + u.lo ≤ A.lo + u.hi))
        (by exact_mod_cast (by omega : A.lo + u.hi ≤ A.lo + b))]
    rfl

/-- **The word of a whole-atom window is the product of its ordered maximal tiles.** -/
theorem hprod_eq_tiles {k : ℕ} (L : ℕ × ℕ × P → TMat k) {g₁ g₂ : ℕ} (h₁ : g₁ ∈ A.bd x)
    (h₂ : g₂ ∈ A.bd x) (hlo : A.lo ≤ g₁) (hg : g₁ ≤ g₂) (hD : g₂ ≤ A.lo + 2 ^ D) :
    hprod A L (g₁, g₂) x =
      lprod ((DyadicNode.orderedCover D (g₁ - A.lo) (g₂ - A.lo)).map fun u => nprod A L u x) := by
  have ht := DyadicNode.orderedCover_tiles (L := D) (g₁ - A.lo) (g₂ - A.lo) (by omega)
    (by omega)
  rw [← cprod_eq_hprod L h₁ h₂, ← dy_cprod_tiles L x ht,
    show A.lo + (g₁ - A.lo) = g₁ by omega, show A.lo + (g₂ - A.lo) = g₂ by omega]

end MonoidProduct.HiddenAtoms.Unitriangular
