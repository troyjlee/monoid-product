import MonoidProduct.Tropical.DyadicCutLocator
import MonoidProduct.Tropical.DyadicGaps

set_option linter.style.header false

/-!
# Executable exact crossing-hull scans

The scan enumerates the original nodes crossing a public cut in increasing
height, calls a supplied exact Boolean marking oracle until its first true
answer, and then tests both children. Its correctness has no first-true
premise. The geometric charges below count exact oracle calls, including
repeated child calls; they do not construct a quantum implementation or
supply the paid quantum factors for those calls.
-/

namespace MonoidProduct.DyadicNode

variable {L c R : ℕ}

/-- The original node of height `h` containing original position `c`. -/
def atPosition (h : Fin (L + 1)) (c : ℕ) (hc : c < 2 ^ L) : DyadicNode L where
  height := h.val
  «prefix» := c / 2 ^ h.val
  height_le := Nat.le_of_lt_succ h.isLt
  prefix_lt := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    simpa [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ h.isLt)] using hc

/-- Endpoint characterization makes crossing a computable test on public data. -/
theorem crosses_iff_endpoints (u : DyadicNode L) :
    u.Crosses c ↔ u.lo < c ∧ c < u.hi := by
  constructor
  · rintro ⟨i, j, hi, hj, hic, hcj⟩
    have hi' := mem_positions_iff.mp hi
    have hj' := mem_positions_iff.mp hj
    exact ⟨hi'.1.trans_lt hic, hcj.trans_lt hj'.2⟩
  · rintro ⟨hl, hr⟩
    have hc := hr.trans_le u.hi_le_length
    refine ⟨⟨u.lo, u.lo_lt_hi.trans_le u.hi_le_length⟩, ⟨c, hc⟩,
      mem_positions_iff.mpr ⟨le_rfl, u.lo_lt_hi⟩,
      mem_positions_iff.mpr ⟨hl.le, hr⟩, hl, le_rfl⟩

/-- Finite canonical list of all original crossing nodes under a length cap.
The list is executable even though the global `Fintype DyadicNode` is not. -/
def crossingNodes (L c R : ℕ) : List (DyadicNode L) :=
  if hc : c < 2 ^ L then
    ((List.finRange (L + 1)).map fun h => atPosition h c hc).filter
      fun u => decide (u.lo < c ∧ c < u.hi ∧ 2 ^ u.height ≤ R)
  else []

/-- The enumerated list contains exactly the capped crossing nodes. -/
@[simp] theorem mem_crossingNodes {u : DyadicNode L} :
    u ∈ crossingNodes L c R ↔ u.Crosses c ∧ 2 ^ u.height ≤ R := by
  unfold crossingNodes
  split
  next hc =>
    simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hl, hr, hs⟩
      exact ⟨(crosses_iff_endpoints u).mpr ⟨hl, hr⟩, hs⟩
    · rintro ⟨hu, hs⟩
      have he : atPosition ⟨u.height, Nat.lt_succ_of_le u.height_le⟩ c hc = u := by
        apply DyadicNode.ext
        · rfl
        obtain ⟨_, hmem⟩ := cut_mem_of_crosses hu
        exact (mem_nodeSet.mp hmem)
      exact ⟨⟨⟨u.height, Nat.lt_succ_of_le u.height_le⟩, List.mem_finRange _, he⟩,
        (crosses_iff_endpoints u).mp hu |>.1,
        (crosses_iff_endpoints u).mp hu |>.2, hs⟩
  next hc =>
    simp only [List.not_mem_nil, false_iff, not_and]
    intro hu _
    obtain ⟨hc', _⟩ := cut_mem_of_crosses hu
    exact hc hc'

/-- Canonical crossing nodes occur in strictly increasing height. -/
theorem crossingNodes_pairwise (L c R : ℕ) :
    (crossingNodes L c R).Pairwise (fun u v => u.height < v.height) := by
  unfold crossingNodes
  split
  · apply List.Pairwise.filter
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa [atPosition] using hij
  · exact List.Pairwise.nil

/-- No crossing node is queried twice during the first-true part of the scan. -/
theorem crossingNodes_nodup (L c R : ℕ) : (crossingNodes L c R).Nodup :=
  (crossingNodes_pairwise L c R).imp fun h he => by cases he; omega

private theorem find_first {α : Type*} (f : α → Bool) (key : α → ℕ)
    {xs : List α} (hs : xs.Pairwise (fun u v => key u < key v))
    {u : α} (hf : xs.find? f = some u) :
    u ∈ xs ∧ f u = true ∧ ∀ v ∈ xs, key v < key u → f v = false := by
  induction xs with
  | nil => simp at hf
  | cons a xs ih =>
    obtain ⟨ha, hs⟩ := List.pairwise_cons.mp hs
    by_cases hfa : f a = true
    · have he : a = u := by simpa [List.find?_cons, hfa] using hf
      subst u
      refine ⟨by simp, hfa, ?_⟩
      intro v hv hvu
      rcases List.mem_cons.mp hv with rfl | hv
      · omega
      · have := ha v hv; omega
    · have hfa' : f a = false := Bool.eq_false_iff.mpr hfa
      have hf' : xs.find? f = some u := by simpa [List.find?_cons, hfa'] using hf
      obtain ⟨hu, hfu, hfirst⟩ := ih hs hf'
      refine ⟨List.mem_cons_of_mem _ hu, hfu, ?_⟩
      intro v hv hvu
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hfa'
      · exact hfirst v hv hvu

/-- Exact two-child test. It rejects leaves and succeeds precisely when both
children are unmarked. Its parent marking is supplied by the preceding scan. -/
def childrenUnmarked (mark : DyadicNode L → Bool) (u : DyadicNode L) : Bool :=
  if h : 0 < u.height then !mark (u.left h) && !mark (u.right h) else false

/-- Canonical exact cut locator: first true in the increasing crossing list,
then the two-child test. `mark` is an explicit Boolean oracle, not choice. -/
def scanCrossing (mark : DyadicNode L → Bool) (c R : ℕ) : Option (DyadicNode L) :=
  match (crossingNodes L c R).find? mark with
  | none => none
  | some u => if childrenUnmarked mark u then some u else none

/-- The executable child test agrees with intrinsic minimality when the
parent is marked, for hereditary markings with unmarked leaves. -/
theorem childrenUnmarked_iff {S : DyadicNode L → Prop}
    (mark : DyadicNode L → Bool) (hexact : ∀ u, mark u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (u : DyadicNode L) (hu : S u) :
    childrenUnmarked mark u = true ↔ Minimal S u := by
  rw [minimal_iff_children hmono hleaf]
  have hp : 0 < u.height := by
    by_contra hn
    exact hleaf u (by omega) hu
  simp only [childrenUnmarked, dite_eq_left hp, Bool.and_eq_true, Bool.not_eq_true', hu,
    true_and]
  simp only [← hexact, Bool.eq_false_iff]
  constructor
  · intro h; exact ⟨hp, h⟩
  · rintro ⟨h, hh⟩; exact hh

/-- Exact returned-hull specification, with no assumed first-true node.
In particular the result is the unique intrinsic minimal crossing hull. -/
theorem scanCrossing_eq_some_iff {S : DyadicNode L → Prop}
    (mark : DyadicNode L → Bool) (hexact : ∀ u, mark u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (u : DyadicNode L) :
    scanCrossing mark c R = some u ↔
      u.Crosses c ∧ 2 ^ u.height ≤ R ∧ Minimal S u := by
  unfold scanCrossing
  generalize hf : (crossingNodes L c R).find? mark = found
  cases found with
  | none =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro hc hs hm
    have hn := List.find?_eq_none.mp hf u (mem_crossingNodes.mpr ⟨hc, hs⟩)
    exact hn ((hexact u).mpr hm.1)
  | some v =>
    simp only
    obtain ⟨hv, hmark, hfirst⟩ := find_first mark height (crossingNodes_pairwise L c R) hf
    obtain ⟨hvc, hvsize⟩ := mem_crossingNodes.mp hv
    have hvs := (hexact v).mp hmark
    have hfirst' : ∀ w, w.Crosses c → 2 ^ w.height ≤ R → w.height < v.height → ¬ S w := by
      intro w hw hs hh hsw
      have := hfirst w (mem_crossingNodes.mpr ⟨hw, hs⟩) hh
      rw [(hexact w).mpr hsw] at this
      contradiction
    have hchild := childrenUnmarked_iff mark hexact hmono hleaf v hvs
    constructor
    · intro hout
      split at hout
      next ht =>
        have he : v = u := Option.some.inj hout
        subst u
        exact ⟨hvc, hvsize, hchild.mp ht⟩
      next ht => contradiction
    · rintro ⟨huc, husize, humin⟩
      have hvmin := (minimal_crossing_iff_first v hvc hvsize hvs hfirst').mp
        ⟨u, huc, husize, humin⟩
      have he := minimal_crossing_unique hvmin humin hvc huc
      rw [ite_eq_left (hchild.mpr hvmin), he]

/-- A successful result is the only minimal crossing hull under the cap. -/
theorem scanCrossing_unique {S : DyadicNode L → Prop}
    (mark : DyadicNode L → Bool) (hexact : ∀ u, mark u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {u : DyadicNode L} (hout : scanCrossing mark c R = some u)
    {v : DyadicNode L} (hvc : v.Crosses c) (_hvsize : 2 ^ v.height ≤ R)
    (hvmin : Minimal S v) : v = u := by
  obtain ⟨huc, _, humin⟩ := (scanCrossing_eq_some_iff mark hexact hmono hleaf u).mp hout
  exact minimal_crossing_unique hvmin humin hvc huc

/-- Failure of the exact cut locator is equivalent to absence of any minimal
marked hull crossing the cut under the public cap. -/
theorem scanCrossing_eq_none_iff {S : DyadicNode L → Prop}
    (mark : DyadicNode L → Bool) (hexact : ∀ u, mark u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u) :
    scanCrossing mark c R = none ↔
      ¬ ∃ u, u.Crosses c ∧ 2 ^ u.height ≤ R ∧ Minimal S u := by
  constructor
  · intro hn ⟨u, hu⟩
    have hs := (scanCrossing_eq_some_iff mark hexact hmono hleaf u).mpr hu
    rw [hn] at hs
    contradiction
  · intro hn
    cases he : scanCrossing mark c R with
    | none => rfl
    | some u => exact (hn ⟨u, (scanCrossing_eq_some_iff mark hexact hmono hleaf u).mp he⟩).elim

/-- The exact first-true oracle trace, including its terminal true query.
If there is no true answer, every node in the list is queried. -/
def firstTestTrace {α : Type*} (mark : α → Bool) : List α → List α
  | [] => []
  | u :: us => u :: if mark u then [] else firstTestTrace mark us

/-- A first-true trace is a sublist of its canonical candidate list. -/
theorem firstTestTrace_sublist {α : Type*} (mark : α → Bool) (us : List α) :
    List.Sublist (firstTestTrace mark us) us := by
  induction us with
  | nil => exact List.Sublist.refl _
  | cons u us ih =>
    simp only [firstTestTrace]
    split
    · exact List.Sublist.cons_cons _ (List.nil_sublist _)
    · exact List.Sublist.cons_cons _ ih

/-- The eager two-child trace used after a true parent. Leaves have no children.
Both calls are charged, even when one of these nodes was queried earlier. -/
def childTestTrace (u : DyadicNode L) : List (DyadicNode L) :=
  if h : 0 < u.height then [u.left h, u.right h] else []

/-- Exact oracle-call trace for the eager cut procedure. It retains repeated
calls rather than silently deduplicating the two final child tests. -/
def crossingTestTrace (mark : DyadicNode L → Bool) (c R : ℕ) : List (DyadicNode L) :=
  firstTestTrace mark (crossingNodes L c R) ++
    match (crossingNodes L c R).find? mark with
    | none => []
    | some u => childTestTrace u

/-- The first-true portion has geometric square-root charge at most `8 √R`. -/
theorem firstTestTrace_sqrt_bound (mark : DyadicNode L → Bool) (c R : ℕ) :
    ((firstTestTrace mark (crossingNodes L c R)).map
      fun u => Real.sqrt ((2 : ℝ) ^ u.height)).sum ≤ 8 * Real.sqrt R := by
  have hs := firstTestTrace_sublist mark (crossingNodes L c R)
  rw [← List.sum_toFinset _ (hs.nodup (crossingNodes_nodup L c R))]
  apply crossing_scan_sqrt_bound (c := c)
  · intro u hu
    exact (mem_crossingNodes.mp (hs.subset (List.mem_toFinset.mp hu))).1
  · intro u hu
    exact (mem_crossingNodes.mp (hs.subset (List.mem_toFinset.mp hu))).2

/-- The additional two child calls have square-root charge at most `2 √R`. -/
theorem childTestTrace_sqrt_bound (u : DyadicNode L) (hs : 2 ^ u.height ≤ R) :
    ((childTestTrace u).map fun v => Real.sqrt ((2 : ℝ) ^ v.height)).sum ≤
      2 * Real.sqrt R := by
  unfold childTestTrace
  split
  next h =>
    have hlen : 2 ^ (u.height - 1) ≤ R :=
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans hs
    have hcast : (2 : ℝ) ^ (u.height - 1) ≤ R := by exact_mod_cast hlen
    have hsqrt := Real.sqrt_le_sqrt hcast
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, left, right]
    linarith
  next h => simp [Real.sqrt_nonneg]

/-- The full eager trace, including both additional child tests and their
multiplicities, has geometric square-root charge at most `10 √R`.
This is an exact-oracle accounting theorem, not a quantum query bound. -/
theorem crossingTestTrace_sqrt_bound (mark : DyadicNode L → Bool) (c R : ℕ) :
    ((crossingTestTrace mark c R).map
      fun u => Real.sqrt ((2 : ℝ) ^ u.height)).sum ≤ 10 * Real.sqrt R := by
  unfold crossingTestTrace
  rw [List.map_append, List.sum_append]
  have hfirst := firstTestTrace_sqrt_bound mark c R
  split
  next he => simpa using hfirst.trans (by nlinarith [Real.sqrt_nonneg (R : ℝ)])
  next u he =>
    have hu := List.mem_of_find?_eq_some he
    have hsize := (mem_crossingNodes.mp hu).2
    have hchild := childTestTrace_sqrt_bound u hsize
    linarith

/-- Every call in the trace reads only the radius-`R` original neighborhood
of the cut, including the final child calls. -/
theorem crossingTestTrace_support_local (mark : DyadicNode L → Bool) (c R : ℕ)
    {u : DyadicNode L} (hu : u ∈ crossingTestTrace mark c R)
    {i : Fin (2 ^ L)} (hi : i ∈ u.positions) :
    i.val < c + R ∧ c < i.val + R := by
  unfold crossingTestTrace at hu
  rcases List.mem_append.mp hu with hu | hu
  · have hu' := (firstTestTrace_sublist mark _).subset hu
    obtain ⟨hc, hs⟩ := mem_crossingNodes.mp hu'
    exact crossing_support_local hc hs hi
  · split at hu
    next he => simp at hu
    next v he =>
      obtain ⟨hc, hs⟩ := mem_crossingNodes.mp (List.mem_of_find?_eq_some he)
      unfold childTestTrace at hu
      split at hu
      next h =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact crossing_support_local hc hs ((v.left_below h).2 hi)
        · exact crossing_support_local hc hs ((v.right_below h).2 hi)
      next h => simp at hu

/-- The no-first-true API specializes to the actual widest-switch saturation
predicate once an exact Boolean marking implementation is supplied. No
computability or quantum cost of real-number comparison is assumed here. -/
theorem scanCrossing_saturated_eq_some_iff {k : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {letter : σ → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin (2 ^ L) → σ) (τ : ℝ)
    (mark : DyadicNode L → Bool)
    (hexact : ∀ u, mark u = true ↔ Saturated letter x τ u) (u : DyadicNode L) :
    scanCrossing mark c R = some u ↔
      u.Crosses c ∧ 2 ^ u.height ≤ R ∧ MinimalSaturated letter x τ u :=
  scanCrossing_eq_some_iff mark hexact (saturated_hereditary hL x τ)
    (not_saturated_leaf hL x τ) u

end MonoidProduct.DyadicNode

