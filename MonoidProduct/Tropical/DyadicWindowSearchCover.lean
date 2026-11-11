import MonoidProduct.Tropical.DyadicWindowSearch
import MonoidProduct.Tropical.DyadicDescent

set_option linter.style.header false

/-!
# Exact maximal-cover search followed by original-tree descent

The public cover is computed by a finite enumeration with endpoint tests only.
No saturation information is needed to construct it. Exact saturation is then
queried once on each cover node, and a selected true cover node is descended.
Thus exhaustive public computation does not entail exhaustive saturation calls.
The trace bound charges actual cover nodes and child tests with multiplicity;
it is a geometric bound, not a construction of quantum saturation access.
-/

namespace MonoidProduct.DyadicNode.WindowHullSearch

variable {L : ℕ}

/-- A fully computable public test for maximal containment in a window. The
finite ancestor checks use only original node heights and endpoints. -/
def publicMaximalTest (a b : ℕ) (u : DyadicNode L) : Bool :=
  decide (a ≤ u.lo ∧ u.hi ≤ b) && (enumerate L).all fun v =>
    decide (u.height ≤ v.height ∧ v.lo ≤ u.lo ∧ u.hi ≤ v.hi ∧
      a ≤ v.lo ∧ v.hi ≤ b → v = u)

/-- The public Boolean maximality test is exact for the original-tree cover. -/
theorem publicMaximalTest_eq_true_iff (a b : ℕ) (u : DyadicNode L) :
    publicMaximalTest a b u = true ↔ MaximalIn (window L a b) u := by
  simp only [publicMaximalTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hW, hmax⟩
    refine ⟨(positions_subset_window_iff u a b).mpr hW, ?_⟩
    intro v huv hv
    have he := huv.endpoint_bounds
    have hw := (positions_subset_window_iff v a b).mp hv
    exact hmax v (mem_enumerate v) ⟨huv.1, he.1, he.2, hw⟩
  · rintro ⟨huW, hmax⟩
    refine ⟨(positions_subset_window_iff u a b).mp huW, ?_⟩
    intro v _
    rintro ⟨hh, hl, hr, ha, hb⟩
    apply hmax v ⟨hh, ?_⟩ ((positions_subset_window_iff v a b).mpr ⟨ha, hb⟩)
    intro i hi
    have hm := mem_positions_iff.mp hi
    exact mem_positions_iff.mpr ⟨hl.trans hm.1, hm.2.trans_le hr⟩

/-- An executable duplicate-free list of precisely the maximal original
nodes in the public window. This computation makes no saturation tests. -/
def publicCover (L a b : ℕ) : List (DyadicNode L) :=
  ((enumerate L).filter (publicMaximalTest a b)).dedup

/-- The executable public cover is exactly the genuine original maximal cover. -/
@[simp] theorem mem_publicCover (a b : ℕ) (u : DyadicNode L) :
    u ∈ publicCover L a b ↔ u ∈ maximalCover (window L a b) := by
  simp [publicCover, mem_enumerate, publicMaximalTest_eq_true_iff]

/-- No cover test is repeated by the public cover scan. -/
theorem publicCover_nodup (L a b : ℕ) : (publicCover L a b).Nodup :=
  List.nodup_dedup _

/-- Forgetting the list order gives the already-verified maximal-cover finset. -/
theorem publicCover_toFinset (L a b : ℕ) :
    (publicCover L a b).toFinset = maximalCover (window L a b) := by
  ext u
  simp

/-- The exact cover scan selects the true tile with least original left
endpoint. All cover tests may be evaluated eagerly once each. -/
def firstCover (test : DyadicNode L → Bool) (a b : ℕ) : Option (DyadicNode L) :=
  selectMin test lo (publicCover L a b)

/-- Find the first hull by selecting the first true original cover tile and
following the left-preferred true-child descent in that tile. -/
def firstViaCover (test : DyadicNode L → Bool) (a b : ℕ) : Option (DyadicNode L) :=
  (firstCover test a b).map fun u => descendLeft test u.height u

/-- Disjoint original nodes ordered by left endpoint are ordered as whole
half-open intervals, with no overlap in original positions. -/
theorem hi_le_lo_of_disjoint_of_lo_le {u v : DyadicNode L}
    (hd : Disjoint u.positions v.positions) (hl : u.lo ≤ v.lo) : u.hi ≤ v.lo := by
  by_contra hn
  let i : Fin (2 ^ L) := ⟨v.lo, v.lo_lt_hi.trans_le v.hi_le_length⟩
  have hiu : i ∈ u.positions := mem_positions_iff.mpr ⟨hl, Nat.lt_of_not_ge hn⟩
  have hiv : i ∈ v.positions := mem_positions_iff.mpr ⟨le_rfl, v.lo_lt_hi⟩
  exact Finset.disjoint_left.mp hd hiu hiv

/-- Maximal-cover selection followed by descent returns a whole intrinsic
minimal hull that is first by original left endpoint. -/
theorem firstViaCover_sound {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (test_exact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (a b : ℕ) {m : DyadicNode L} (hm : firstViaCover test a b = some m) :
    First S a b m := by
  unfold firstViaCover at hm
  cases hs : firstCover test a b with
  | none => simp [hs] at hm
  | some u =>
    simp only [hs, Option.map_some, Option.some.injEq] at hm
    subst m
    have hsel := selectMin_some test lo (publicCover L a b) hs
    have hcover := (mem_publicCover a b u).mp hsel.1
    have huW := (mem_maximalCover.mp hcover).1
    have hu : S u := (test_exact u).mp hsel.2.1
    have hmin := descendLeft_minimal test test_exact hmono hleaf u.height u le_rfl hu
    have hbelow := descendLeft_below test u.height u
    refine ⟨hmin, hbelow.2.trans huW, ?_⟩
    intro v hv hvW
    obtain ⟨w, hw, hvw⟩ := exists_maximal_above (window L a b) v hvW
    have hsw : test w = true := (test_exact w).mpr (hmono hvw hv.1)
    have hkey := hsel.2.2 w ((mem_publicCover a b w).mpr hw) hsw
    by_cases he : w = u
    · subst w
      exact descendLeft_leftmost test test_exact hmono hleaf u.height u le_rfl hu hv hvw
    · have hd := maximalCover_pairwise_disjoint (window L a b) hcover hw (Ne.symm he)
      have hsep := hi_le_lo_of_disjoint_of_lo_le hd hkey
      exact (lo_lt_hi _).le.trans
        (hbelow.endpoint_bounds.2.trans (hsep.trans hvw.endpoint_bounds.1))

/-- Failure of the cover-and-descent algorithm is exactly absence of a whole
intrinsic minimal hull in the public original-coordinate window. -/
theorem firstViaCover_none_iff {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (test_exact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (a b : ℕ) :
    firstViaCover test a b = none ↔ ¬ ∃ u, Minimal S u ∧ u.positions ⊆ window L a b := by
  rw [firstViaCover, Option.map_eq_none_iff, firstCover, selectMin_none_iff,
    window_contains_minimal_iff_cover hmono]
  constructor
  · intro hn ⟨u, hu, hs⟩
    exact hn u ((mem_publicCover a b u).mpr hu) ((test_exact u).mpr hs)
  · intro hn u hu hs
    exact hn ⟨u, (mem_publicCover a b u).mp hu, (test_exact u).mp hs⟩

/-- Exact canonical output of the cover-and-descent first-hull algorithm. -/
theorem firstViaCover_eq_some_iff {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (test_exact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (a b : ℕ) (u : DyadicNode L) : firstViaCover test a b = some u ↔ First S a b u := by
  constructor
  · exact firstViaCover_sound test test_exact hmono hleaf a b
  · intro hu
    cases he : firstViaCover test a b with
    | none =>
      exact ((firstViaCover_none_iff test test_exact hmono a b).mp he
        ⟨u, hu.1, hu.2.1⟩).elim
    | some v =>
      have hv := firstViaCover_sound test test_exact hmono hleaf a b he
      rw [hv.unique hu]

/-- Eager exact test trace: every public cover tile once, followed by the
child-test trace of the selected original tile. Duplicates across these two
phases, if any, would be retained and charged rather than collapsed. -/
def firstCoverTrace (test : DyadicNode L → Bool) (a b : ℕ) : List (DyadicNode L) :=
  publicCover L a b ++ match firstCover test a b with
    | none => []
    | some u => descentTrace test u.height u

/-- The public cover scan alone has square-root charge at most eight times
the square root of the window cardinality. -/
theorem publicCover_sqrt_bound (L a b : ℕ) :
    ((publicCover L a b).map (fun u => Real.sqrt (u.positions.card : ℝ))).sum ≤
      8 * Real.sqrt ((window L a b).card : ℝ) := by
  rw [← List.sum_toFinset _ (publicCover_nodup L a b), publicCover_toFinset]
  exact maximalCover_sum_sqrt_le a b

/-- The complete first-hull cover-and-descent test trace has square-root
node-size charge at most sixteen times the window square root. This is not
an implementation or cost theorem for quantum saturation calls. -/
theorem firstCoverTrace_sqrt_bound (test : DyadicNode L → Bool) (a b : ℕ) :
    ((firstCoverTrace test a b).map (fun u => Real.sqrt (u.positions.card : ℝ))).sum ≤
      16 * Real.sqrt ((window L a b).card : ℝ) := by
  have hcover := publicCover_sqrt_bound L a b
  unfold firstCoverTrace
  rw [List.map_append, List.sum_append]
  cases hs : firstCover test a b with
  | none =>
    simp only [List.map_nil, List.sum_nil, add_zero]
    have hn := Real.sqrt_nonneg ((window L a b).card : ℝ)
    nlinarith
  | some u =>
    have hsel := selectMin_some test lo (publicCover L a b) hs
    have huW := (mem_maximalCover.mp ((mem_publicCover a b u).mp hsel.1)).1
    have hcard : (u.positions.card : ℝ) ≤ (window L a b).card :=
      Nat.cast_le.mpr (Finset.card_le_card huW)
    have hsqrt := Real.sqrt_le_sqrt hcard
    have he : ((descentTrace test u.height u).map
        (fun v => Real.sqrt (v.positions.card : ℝ))).sum =
        ((descentTrace test u.height u).map
        (fun v => Real.sqrt ((2 : ℝ) ^ v.height))).sum := by
      simp only [card_positions, Nat.cast_pow, Nat.cast_ofNat]
    rw [he]
    have huEq : Real.sqrt ((2 : ℝ) ^ u.height) = Real.sqrt (u.positions.card : ℝ) := by
      simp [card_positions]
    have hd' := descentTrace_sqrt_bound test u.height u
    rw [huEq] at hd'
    nlinarith


/-- The exact cover scan selects the true tile with greatest original right
endpoint, by minimizing its distance from the original word end. -/
def lastCover (test : DyadicNode L → Bool) (a b : ℕ) : Option (DyadicNode L) :=
  selectMin test (fun u => 2 ^ L - u.hi) (publicCover L a b)

/-- Find the last hull by selecting the last true original cover tile and
following right-preferred true-child descent in that tile. -/
def lastViaCover (test : DyadicNode L → Bool) (a b : ℕ) : Option (DyadicNode L) :=
  (lastCover test a b).map fun u => descendRight test u.height u

/-- Disjoint original nodes ordered by right endpoint are ordered as whole
half-open intervals. -/
theorem hi_le_lo_of_disjoint_of_hi_le {u v : DyadicNode L}
    (hd : Disjoint u.positions v.positions) (hh : u.hi ≤ v.hi) : u.hi ≤ v.lo := by
  by_cases hl : u.lo ≤ v.lo
  · exact hi_le_lo_of_disjoint_of_lo_le hd hl
  · have hsep := hi_le_lo_of_disjoint_of_lo_le hd.symm (Nat.le_of_not_ge hl)
    have hp := u.lo_lt_hi
    omega

/-- Maximal-cover selection followed by right-first descent returns a whole
intrinsic minimal hull that is last by original right endpoint. -/
theorem lastViaCover_sound {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (test_exact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (a b : ℕ) {m : DyadicNode L} (hm : lastViaCover test a b = some m) :
    Last S a b m := by
  unfold lastViaCover at hm
  cases hs : lastCover test a b with
  | none => simp [hs] at hm
  | some u =>
    simp only [hs, Option.map_some, Option.some.injEq] at hm
    subst m
    have hsel := selectMin_some test (fun u => 2 ^ L - u.hi) (publicCover L a b) hs
    have hcover := (mem_publicCover a b u).mp hsel.1
    have huW := (mem_maximalCover.mp hcover).1
    have hu : S u := (test_exact u).mp hsel.2.1
    have hmin := descendRight_minimal test test_exact hmono hleaf u.height u le_rfl hu
    have hbelow := descendRight_below test u.height u
    refine ⟨hmin, hbelow.2.trans huW, ?_⟩
    intro v hv hvW
    obtain ⟨w, hw, hvw⟩ := exists_maximal_above (window L a b) v hvW
    have hsw : test w = true := (test_exact w).mpr (hmono hvw hv.1)
    have hkey := hsel.2.2 w ((mem_publicCover a b w).mpr hw) hsw
    have hhi : w.hi ≤ u.hi := by
      have hub := u.hi_le_length
      have hwb := w.hi_le_length
      omega
    by_cases he : w = u
    · subst w
      exact descendRight_rightmost test test_exact hmono hleaf u.height u le_rfl hu hv hvw
    · have hd := maximalCover_pairwise_disjoint (window L a b) hw hcover he
      have hsep := hi_le_lo_of_disjoint_of_hi_le hd hhi
      exact hvw.endpoint_bounds.2.trans
        (hsep.trans (hbelow.endpoint_bounds.1.trans (lo_lt_hi _).le))

/-- The last-hull cover-and-descent algorithm reports none exactly when the
public original-coordinate window contains no whole minimal hull. -/
theorem lastViaCover_none_iff {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (test_exact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (a b : ℕ) :
    lastViaCover test a b = none ↔ ¬ ∃ u, Minimal S u ∧ u.positions ⊆ window L a b := by
  rw [lastViaCover, Option.map_eq_none_iff, lastCover, selectMin_none_iff,
    window_contains_minimal_iff_cover hmono]
  constructor
  · intro hn ⟨u, hu, hs⟩
    exact hn u ((mem_publicCover a b u).mpr hu) ((test_exact u).mpr hs)
  · intro hn u hu hs
    exact hn ⟨u, (mem_publicCover a b u).mp hu, (test_exact u).mp hs⟩

/-- Exact canonical output of the cover-and-descent last-hull algorithm. -/
theorem lastViaCover_eq_some_iff {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (test_exact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (a b : ℕ) (u : DyadicNode L) : lastViaCover test a b = some u ↔ Last S a b u := by
  constructor
  · exact lastViaCover_sound test test_exact hmono hleaf a b
  · intro hu
    cases he : lastViaCover test a b with
    | none =>
      exact ((lastViaCover_none_iff test test_exact hmono a b).mp he
        ⟨u, hu.1, hu.2.1⟩).elim
    | some v =>
      have hv := lastViaCover_sound test test_exact hmono hleaf a b he
      rw [hv.unique hu]

/-- Eager trace of the last-hull search, including each cover test once and
both child tests at every subsequently visited internal node. -/
def lastCoverTrace (test : DyadicNode L → Bool) (a b : ℕ) : List (DyadicNode L) :=
  publicCover L a b ++ match lastCover test a b with
    | none => []
    | some u => descentRightTrace test u.height u

/-- The last-hull search has the same multiplicity-preserving geometric
charge bound as the first-hull search, with no quantum query-cost claim. -/
theorem lastCoverTrace_sqrt_bound (test : DyadicNode L → Bool) (a b : ℕ) :
    ((lastCoverTrace test a b).map (fun u => Real.sqrt (u.positions.card : ℝ))).sum ≤
      16 * Real.sqrt ((window L a b).card : ℝ) := by
  have hcover := publicCover_sqrt_bound L a b
  unfold lastCoverTrace
  rw [List.map_append, List.sum_append]
  cases hs : lastCover test a b with
  | none =>
    simp only [List.map_nil, List.sum_nil, add_zero]
    have hn := Real.sqrt_nonneg ((window L a b).card : ℝ)
    nlinarith
  | some u =>
    have hsel := selectMin_some test (fun u => 2 ^ L - u.hi) (publicCover L a b) hs
    have huW := (mem_maximalCover.mp ((mem_publicCover a b u).mp hsel.1)).1
    have hcard : (u.positions.card : ℝ) ≤ (window L a b).card :=
      Nat.cast_le.mpr (Finset.card_le_card huW)
    have hsqrt := Real.sqrt_le_sqrt hcard
    have he : ((descentRightTrace test u.height u).map
        (fun v => Real.sqrt (v.positions.card : ℝ))).sum =
        ((descentRightTrace test u.height u).map
        (fun v => Real.sqrt ((2 : ℝ) ^ v.height))).sum := by
      simp only [card_positions, Nat.cast_pow, Nat.cast_ofNat]
    rw [he]
    have huEq : Real.sqrt ((2 : ℝ) ^ u.height) = Real.sqrt (u.positions.card : ℝ) := by
      simp [card_positions]
    have hd := descentRightTrace_sqrt_bound test u.height u
    rw [huEq] at hd
    nlinarith

/-- The efficient first-hull search agrees with the exhaustive reference
implementation for every exact hereditary marking with unmarked leaves. -/
theorem firstViaCover_eq_first {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (test_exact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u) (a b : ℕ) :
    firstViaCover test a b = first test a b := by
  cases hs : first test a b with
  | none =>
    exact (firstViaCover_none_iff test test_exact hmono a b).mpr
      ((first_none_iff test test_exact hmono hleaf a b).mp hs)
  | some u =>
    exact (firstViaCover_eq_some_iff test test_exact hmono hleaf a b u).mpr
      ((first_eq_some_iff test test_exact hmono hleaf a b u).mp hs)

/-- The efficient last-hull search agrees with the exhaustive reference
implementation, so the two constructions certify the same canonical hull. -/
theorem lastViaCover_eq_last {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (test_exact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u) (a b : ℕ) :
    lastViaCover test a b = last test a b := by
  cases hs : last test a b with
  | none =>
    exact (lastViaCover_none_iff test test_exact hmono a b).mpr
      ((last_none_iff test test_exact hmono hleaf a b).mp hs)
  | some u =>
    exact (lastViaCover_eq_some_iff test test_exact hmono hleaf a b u).mpr
      ((last_eq_some_iff test test_exact hmono hleaf a b u).mp hs)

/-- Efficient first and last hull search specialized to saturation of actual
pure products. Boolean node-test exactness is the only access hypothesis;
ancestor heredity and absence of saturated leaves are proved structural facts. -/
theorem saturated_cover_search_spec {k : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {letter : σ → TMat (k + 4)}
    (hL : ∀ z, IsPure (letter z)) (x : Fin (2 ^ L) → σ) (τ : ℝ)
    (test : DyadicNode L → Bool)
    (test_exact : ∀ u, test u = true ↔ Saturated letter x τ u)
    (a b : ℕ) (u : DyadicNode L) :
    (firstViaCover test a b = some u ↔ First (Saturated letter x τ) a b u) ∧
      (lastViaCover test a b = some u ↔ Last (Saturated letter x τ) a b u) :=
  ⟨firstViaCover_eq_some_iff test test_exact (saturated_hereditary hL x τ)
      (not_saturated_leaf hL x τ) a b u,
    lastViaCover_eq_some_iff test test_exact (saturated_hereditary hL x τ)
      (not_saturated_leaf hL x τ) a b u⟩


/-- Canonical first-hull validity can be checked by minimality, containment,
and the same exact window detector reporting no hull strictly before it. -/
theorem first_valid_iff_detector {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (test_exact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (a b : ℕ) (u : DyadicNode L) :
    First S a b u ↔ Minimal S u ∧ u.positions ⊆ window L a b ∧
      firstViaCover test a u.lo = none := by
  rw [firstViaCover_none_iff test test_exact hmono]
  constructor
  · rintro ⟨hu, huW, hfirst⟩
    refine ⟨hu, huW, ?_⟩
    rintro ⟨v, hv, hvW⟩
    have huend := (positions_subset_window_iff u a b).mp huW
    have hvend := (positions_subset_window_iff v a u.lo).mp hvW
    have hvfull : v.positions ⊆ window L a b :=
      (positions_subset_window_iff v a b).mpr
        ⟨hvend.1, hvend.2.trans (u.lo_lt_hi.le.trans huend.2)⟩
    have hkey := hfirst v hv hvfull
    have hp := v.lo_lt_hi
    omega
  · rintro ⟨hu, huW, hclear⟩
    refine ⟨hu, huW, ?_⟩
    intro v hv hvW
    by_contra hn
    have hlt : v.lo < u.lo := Nat.lt_of_not_ge hn
    have hne : v ≠ u := by
      intro he
      subst v
      exact (lt_irrefl _ hlt)
    have hsep := hi_le_lo_of_disjoint_of_lo_le (hv.disjoint hu hne) hlt.le
    have hvend := (positions_subset_window_iff v a b).mp hvW
    exact hclear ⟨v, hv, (positions_subset_window_iff v a u.lo).mpr ⟨hvend.1, hsep⟩⟩

/-- Canonical last-hull validity is minimality and containment together with
absence of a later hull, checked by the same exact public-window detector. -/
theorem last_valid_iff_detector {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (test_exact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (a b : ℕ) (u : DyadicNode L) :
    Last S a b u ↔ Minimal S u ∧ u.positions ⊆ window L a b ∧
      lastViaCover test u.hi b = none := by
  rw [lastViaCover_none_iff test test_exact hmono]
  constructor
  · rintro ⟨hu, huW, hlast⟩
    refine ⟨hu, huW, ?_⟩
    rintro ⟨v, hv, hvW⟩
    have huend := (positions_subset_window_iff u a b).mp huW
    have hvend := (positions_subset_window_iff v u.hi b).mp hvW
    have hvfull : v.positions ⊆ window L a b :=
      (positions_subset_window_iff v a b).mpr
        ⟨huend.1.trans (u.lo_lt_hi.le.trans hvend.1), hvend.2⟩
    have hkey := hlast v hv hvfull
    have hp := v.lo_lt_hi
    omega
  · rintro ⟨hu, huW, hclear⟩
    refine ⟨hu, huW, ?_⟩
    intro v hv hvW
    by_contra hn
    have hlt : u.hi < v.hi := Nat.lt_of_not_ge hn
    have hne : u ≠ v := by
      intro he
      subst v
      exact (lt_irrefl _ hlt)
    have hsep := hi_le_lo_of_disjoint_of_hi_le (hu.disjoint hv hne) hlt.le
    have hvend := (positions_subset_window_iff v a b).mp hvW
    exact hclear ⟨v, hv, (positions_subset_window_iff v u.hi b).mpr ⟨hsep, hvend.2⟩⟩

end MonoidProduct.DyadicNode.WindowHullSearch
