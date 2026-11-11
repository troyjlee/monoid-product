import MonoidProduct.Tropical.DyadicGaps
set_option linter.style.header false

/-!
# Exact left-first descent in the original tree

This finite recursion evaluates an exact Boolean marking of original nodes.
Starting at a marked node, it prefers a marked left child, then a marked right
child, and stops when neither is marked. Fuel equal to the original height
suffices. Correctness uses hereditary marking and unmarked leaves. The Boolean
node tests themselves are not implemented as quantum queries in this file.
-/

namespace MonoidProduct.DyadicNode

variable {L : ℕ}

/-- An explicit height-fuelled, left-first descent using exact node answers.
Only original children are visited, and no tree is rebuilt after restriction. -/
def descendLeft (test : DyadicNode L → Bool) : ℕ → DyadicNode L → DyadicNode L
  | 0, u => u
  | d + 1, u =>
    if h : 0 < u.height then
      if test (u.left h) then descendLeft test d (u.left h)
      else if test (u.right h) then descendLeft test d (u.right h)
      else u
    else u

/-- Every result of finite descent remains inside its original starting node. -/
theorem descendLeft_below (test : DyadicNode L → Bool) (d : ℕ) (u : DyadicNode L) :
    (descendLeft test d u).Below u := by
  induction d generalizing u with
  | zero => exact Below.refl u
  | succ d ih =>
    simp only [descendLeft]
    split
    next h =>
      split
      · exact (ih _).trans (left_below u h)
      · split
        · exact (ih _).trans (right_below u h)
        · exact Below.refl u
    next => exact Below.refl u

/-- A marked starting node leads to a marked result, even with insufficient fuel. -/
theorem descendLeft_marked (test : DyadicNode L → Bool) (d : ℕ) (u : DyadicNode L)
    (hu : test u = true) : test (descendLeft test d u) = true := by
  induction d generalizing u with
  | zero => exact hu
  | succ d ih =>
    simp only [descendLeft]
    split
    next h =>
      split
      next hl => exact ih _ hl
      next hl =>
        split
        next hr => exact ih _ hr
        next => exact hu
    next => exact hu

/-- With height-many steps, exact left-first descent returns an intrinsic
minimal marked node. Neither a chosen minimal node nor a first-true premise
is an input to this theorem. -/
theorem descendLeft_minimal {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (htest : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (d : ℕ) (u : DyadicNode L) (hfuel : u.height ≤ d) (hu : S u) :
    Minimal S (descendLeft test d u) := by
  induction d generalizing u with
  | zero => exact (hleaf u (by omega) hu).elim
  | succ d ih =>
    have hp : 0 < u.height := by
      by_contra hn
      exact hleaf u (by omega) hu
    simp only [descendLeft, dite_eq_left hp]
    split
    next hl =>
      exact ih _ (by change u.height - 1 ≤ d; omega) ((htest _).mp hl)
    next hl =>
      split
      next hr =>
        exact ih _ (by change u.height - 1 ≤ d; omega) ((htest _).mp hr)
      next hr =>
        exact (minimal_iff_children hmono hleaf u).mpr
          ⟨hu, hp, fun hs => hl ((htest _).mpr hs), fun hs => hr ((htest _).mpr hs)⟩

/-- A descendant's original endpoints are contained in those of its ancestor. -/
theorem Below.endpoint_bounds {u v : DyadicNode L} (h : u.Below v) :
    v.lo ≤ u.lo ∧ u.hi ≤ v.hi := by
  have hsubset : u.positions ⊆ window L v.lo v.hi := by
    intro i hi
    exact mem_window.mpr (mem_positions_iff.mp (h.2 hi))
  exact (positions_subset_window_iff u v.lo v.hi).mp hsubset

/-- The two original child intervals meet exactly at their shared midpoint. -/
theorem child_endpoint_eq (u : DyadicNode L) (h : 0 < u.height) :
    (u.left h).hi = (u.right h).lo := by
  simp only [hi, lo, left, right]

/-- Every original position in a left descendant precedes every original
position in a right descendant. -/
theorem left_descendant_hi_le_right_lo {u a b : DyadicNode L} (h : 0 < u.height)
    (ha : a.Below (u.left h)) (hb : b.Below (u.right h)) : a.hi ≤ b.lo := by
  exact ha.endpoint_bounds.2.trans ((child_endpoint_eq u h).le.trans hb.endpoint_bounds.1)

/-- Left-first descent returns the earliest intrinsic minimal hull below the
starting node, measured in the unchanged original left-endpoint coordinates. -/
theorem descendLeft_leftmost {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (htest : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (d : ℕ) (u : DyadicNode L) (hfuel : u.height ≤ d) (hu : S u)
    {v : DyadicNode L} (hv : Minimal S v) (hvu : v.Below u) :
    (descendLeft test d u).lo ≤ v.lo := by
  induction d generalizing u with
  | zero => exact (hleaf u (by omega) hu).elim
  | succ d ih =>
    have hp : 0 < u.height := by
      by_contra hn
      exact hleaf u (by omega) hu
    by_cases he : v = u
    · subst v
      have hm := descendLeft_marked test (d + 1) u ((htest u).mpr hu)
      have heq := hv.2 _ (descendLeft_below test (d + 1) u) ((htest _).mp hm)
      rw [heq]
    have hheight : v.height < u.height := by
      have hh := hvu.1
      have hn : v.height ≠ u.height := fun heq => he (eq_of_below_of_height_eq hvu heq)
      omega
    have hchild := below_child hvu hheight
    simp only [descendLeft, dite_eq_left hp]
    split
    next hl =>
      rcases hchild with hvl | hvr
      · exact ih _ (by change u.height - 1 ≤ d; omega) ((htest _).mp hl) hvl
      · exact (lo_lt_hi _).le.trans (left_descendant_hi_le_right_lo hp
          (descendLeft_below test d (u.left hp)) hvr)
    next hl =>
      have hvr : v.Below (u.right hp) := hchild.resolve_left
        (fun hvl => hl ((htest _).mpr (hmono hvl hv.1)))
      have hr : test (u.right hp) = true := (htest _).mpr (hmono hvr hv.1)
      simp only [hr, ite_true]
      exact ih _ (by change u.height - 1 ≤ d; omega) ((htest _).mp hr) hvr


/-- Exact eager-test trace of the descent: at every visited internal node,
both original children are tested before choosing the preferred true branch.
Repeated tests remain in the list and are charged with multiplicity. -/
def descentTrace (test : DyadicNode L → Bool) : ℕ → DyadicNode L → List (DyadicNode L)
  | 0, _ => []
  | d + 1, u =>
    if h : 0 < u.height then
      [u.left h, u.right h] ++
        if test (u.left h) then descentTrace test d (u.left h)
        else if test (u.right h) then descentTrace test d (u.right h)
        else []
    else []

/-- Every tested node uses positions within the original starting node. -/
theorem descentTrace_below (test : DyadicNode L → Bool) (d : ℕ) (u : DyadicNode L)
    {v : DyadicNode L} (hv : v ∈ descentTrace test d u) : v.Below u := by
  induction d generalizing u with
  | zero => simp [descentTrace] at hv
  | succ d ih =>
    simp only [descentTrace] at hv
    split at hv
    next h =>
      rcases List.mem_append.mp hv with hv | hv
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact left_below u h
        · exact right_below u h
      · split at hv
        · exact (ih _ hv).trans (left_below u h)
        · split at hv
          · exact (ih _ hv).trans (right_below u h)
          · simp at hv
    next => simp at hv

/-- All exact child tests, with multiplicity, fit under the geometric sum
of two nodes at each height strictly below the starting height. -/
theorem descentTrace_charge_le_geometric (test : DyadicNode L → Bool)
    (d : ℕ) (u : DyadicNode L) :
    ((descentTrace test d u).map (fun v => Real.sqrt ((2 : ℝ) ^ v.height))).sum ≤
      2 * ∑ j ∈ Finset.range u.height, Real.sqrt ((2 : ℝ) ^ j) := by
  induction d generalizing u with
  | zero => simp only [descentTrace, List.map_nil, List.sum_nil]; positivity
  | succ d ih =>
    by_cases hp : 0 < u.height
    · have he : u.height = (u.height - 1) + 1 := by omega
      have hsum : (∑ j ∈ Finset.range u.height, Real.sqrt ((2 : ℝ) ^ j)) =
          (∑ j ∈ Finset.range (u.height - 1), Real.sqrt ((2 : ℝ) ^ j)) +
            Real.sqrt ((2 : ℝ) ^ (u.height - 1)) := by
        conv_lhs => rw [he]
        rw [Finset.sum_range_succ]
      have hl := ih (u.left hp)
      have hr := ih (u.right hp)
      change _ ≤ 2 * ∑ j ∈ Finset.range (u.height - 1), _ at hl hr
      simp only [descentTrace, dite_eq_left hp, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      change Real.sqrt ((2 : ℝ) ^ (u.height - 1)) +
        Real.sqrt ((2 : ℝ) ^ (u.height - 1)) + _ ≤ _
      rw [hsum]
      split
      · nlinarith
      · split
        · nlinarith
        · simp only [List.map_nil, List.sum_nil]
          have hn : 0 ≤ ∑ j ∈ Finset.range (u.height - 1),
              Real.sqrt ((2 : ℝ) ^ j) := Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
          nlinarith
    · simp only [descentTrace, dite_eq_right hp, List.map_nil, List.sum_nil]
      positivity

/-- The full eager child-test trace has geometric charge at most eight times
the square root of the starting size. This is a node-size sum, not an assumed
or concluded quantum query cost for the Boolean tests. -/
theorem descentTrace_sqrt_bound (test : DyadicNode L → Bool) (d : ℕ) (u : DyadicNode L) :
    ((descentTrace test d u).map (fun v => Real.sqrt ((2 : ℝ) ^ v.height))).sum ≤
      8 * Real.sqrt ((2 : ℝ) ^ u.height) := by
  have hsum : (∑ j ∈ Finset.range u.height, Real.sqrt ((2 : ℝ) ^ j)) ≤
      ∑ j ∈ Finset.range (u.height + 1), Real.sqrt ((2 : ℝ) ^ j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => Real.sqrt_nonneg _)
  have hb := sum_sqrt_two_pow_le u.height
  have hc := descentTrace_charge_le_geometric test d u
  nlinarith

/-- An explicit height-fuelled, right-first descent using exact node answers.
Only original children are visited, and no tree is rebuilt after restriction. -/
def descendRight (test : DyadicNode L → Bool) : ℕ → DyadicNode L → DyadicNode L
  | 0, u => u
  | d + 1, u =>
    if h : 0 < u.height then
      if test (u.right h) then descendRight test d (u.right h)
      else if test (u.left h) then descendRight test d (u.left h)
      else u
    else u

/-- Every result of finite descent remains inside its original starting node. -/
theorem descendRight_below (test : DyadicNode L → Bool) (d : ℕ) (u : DyadicNode L) :
    (descendRight test d u).Below u := by
  induction d generalizing u with
  | zero => exact Below.refl u
  | succ d ih =>
    simp only [descendRight]
    split
    next h =>
      split
      · exact (ih _).trans (right_below u h)
      · split
        · exact (ih _).trans (left_below u h)
        · exact Below.refl u
    next => exact Below.refl u

/-- A marked starting node leads to a marked result, even with insufficient fuel. -/
theorem descendRight_marked (test : DyadicNode L → Bool) (d : ℕ) (u : DyadicNode L)
    (hu : test u = true) : test (descendRight test d u) = true := by
  induction d generalizing u with
  | zero => exact hu
  | succ d ih =>
    simp only [descendRight]
    split
    next h =>
      split
      next hl => exact ih _ hl
      next hl =>
        split
        next hr => exact ih _ hr
        next => exact hu
    next => exact hu

/-- With height-many steps, exact right-first descent returns an intrinsic
minimal marked node. Neither a chosen minimal node nor a first-true premise
is an input to this theorem. -/
theorem descendRight_minimal {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (htest : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (d : ℕ) (u : DyadicNode L) (hfuel : u.height ≤ d) (hu : S u) :
    Minimal S (descendRight test d u) := by
  induction d generalizing u with
  | zero => exact (hleaf u (by omega) hu).elim
  | succ d ih =>
    have hp : 0 < u.height := by
      by_contra hn
      exact hleaf u (by omega) hu
    simp only [descendRight, dite_eq_left hp]
    split
    next hl =>
      exact ih _ (by change u.height - 1 ≤ d; omega) ((htest _).mp hl)
    next hl =>
      split
      next hr =>
        exact ih _ (by change u.height - 1 ≤ d; omega) ((htest _).mp hr)
      next hr =>
        exact (minimal_iff_children hmono hleaf u).mpr
          ⟨hu, hp, fun hs => hr ((htest _).mpr hs), fun hs => hl ((htest _).mpr hs)⟩


/-- Right-first descent returns the latest intrinsic minimal hull below the
starting node, measured by its unchanged original right endpoint. -/
theorem descendRight_rightmost {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (htest : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (d : ℕ) (u : DyadicNode L) (hfuel : u.height ≤ d) (hu : S u)
    {v : DyadicNode L} (hv : Minimal S v) (hvu : v.Below u) :
    v.hi ≤ (descendRight test d u).hi := by
  induction d generalizing u with
  | zero => exact (hleaf u (by omega) hu).elim
  | succ d ih =>
    have hp : 0 < u.height := by
      by_contra hn
      exact hleaf u (by omega) hu
    by_cases he : v = u
    · subst v
      have hm := descendRight_marked test (d + 1) u ((htest u).mpr hu)
      have heq := hv.2 _ (descendRight_below test (d + 1) u) ((htest _).mp hm)
      rw [heq]
    have hheight : v.height < u.height := by
      have hh := hvu.1
      have hn : v.height ≠ u.height := fun heq => he (eq_of_below_of_height_eq hvu heq)
      omega
    have hchild := below_child hvu hheight
    simp only [descendRight, dite_eq_left hp]
    split
    next hr =>
      rcases hchild with hvl | hvr
      · exact (left_descendant_hi_le_right_lo hp hvl
          (descendRight_below test d (u.right hp))).trans (lo_lt_hi _).le
      · exact ih _ (by change u.height - 1 ≤ d; omega) ((htest _).mp hr) hvr
    next hr =>
      have hvl : v.Below (u.left hp) := hchild.resolve_right
        (fun hvr => hr ((htest _).mpr (hmono hvr hv.1)))
      have hl : test (u.left hp) = true := (htest _).mpr (hmono hvl hv.1)
      simp only [hl, ite_true]
      exact ih _ (by change u.height - 1 ≤ d; omega) ((htest _).mp hl) hvl

/-- Exact eager-test trace of the descent: at every visited internal node,
both original children are tested before choosing the preferred true branch.
Repeated tests remain in the list and are charged with multiplicity. -/
def descentRightTrace (test : DyadicNode L → Bool) : ℕ → DyadicNode L → List (DyadicNode L)
  | 0, _ => []
  | d + 1, u =>
    if h : 0 < u.height then
      [u.right h, u.left h] ++
        if test (u.right h) then descentRightTrace test d (u.right h)
        else if test (u.left h) then descentRightTrace test d (u.left h)
        else []
    else []

/-- Every tested node uses positions within the original starting node. -/
theorem descentRightTrace_below (test : DyadicNode L → Bool) (d : ℕ) (u : DyadicNode L)
    {v : DyadicNode L} (hv : v ∈ descentRightTrace test d u) : v.Below u := by
  induction d generalizing u with
  | zero => simp [descentRightTrace] at hv
  | succ d ih =>
    simp only [descentRightTrace] at hv
    split at hv
    next h =>
      rcases List.mem_append.mp hv with hv | hv
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact right_below u h
        · exact left_below u h
      · split at hv
        · exact (ih _ hv).trans (right_below u h)
        · split at hv
          · exact (ih _ hv).trans (left_below u h)
          · simp at hv
    next => simp at hv

/-- All exact child tests, with multiplicity, fit under the geometric sum
of two nodes at each height strictly below the starting height. -/
theorem descentRightTrace_charge_le_geometric (test : DyadicNode L → Bool)
    (d : ℕ) (u : DyadicNode L) :
    ((descentRightTrace test d u).map (fun v => Real.sqrt ((2 : ℝ) ^ v.height))).sum ≤
      2 * ∑ j ∈ Finset.range u.height, Real.sqrt ((2 : ℝ) ^ j) := by
  induction d generalizing u with
  | zero => simp only [descentRightTrace, List.map_nil, List.sum_nil]; positivity
  | succ d ih =>
    by_cases hp : 0 < u.height
    · have he : u.height = (u.height - 1) + 1 := by omega
      have hsum : (∑ j ∈ Finset.range u.height, Real.sqrt ((2 : ℝ) ^ j)) =
          (∑ j ∈ Finset.range (u.height - 1), Real.sqrt ((2 : ℝ) ^ j)) +
            Real.sqrt ((2 : ℝ) ^ (u.height - 1)) := by
        conv_lhs => rw [he]
        rw [Finset.sum_range_succ]
      have hl := ih (u.right hp)
      have hr := ih (u.left hp)
      change _ ≤ 2 * ∑ j ∈ Finset.range (u.height - 1), _ at hl hr
      simp only [descentRightTrace, dite_eq_left hp, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      change Real.sqrt ((2 : ℝ) ^ (u.height - 1)) +
        Real.sqrt ((2 : ℝ) ^ (u.height - 1)) + _ ≤ _
      rw [hsum]
      split
      · nlinarith
      · split
        · nlinarith
        · simp only [List.map_nil, List.sum_nil]
          have hn : 0 ≤ ∑ j ∈ Finset.range (u.height - 1),
              Real.sqrt ((2 : ℝ) ^ j) := Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
          nlinarith
    · simp only [descentRightTrace, dite_eq_right hp, List.map_nil, List.sum_nil]
      positivity

/-- The full eager child-test trace has geometric charge at most eight times
the square root of the starting size. This is a node-size sum, not an assumed
or concluded quantum query cost for the Boolean tests. -/
theorem descentRightTrace_sqrt_bound (test : DyadicNode L → Bool) (d : ℕ) (u : DyadicNode L) :
    ((descentRightTrace test d u).map (fun v => Real.sqrt ((2 : ℝ) ^ v.height))).sum ≤
      8 * Real.sqrt ((2 : ℝ) ^ u.height) := by
  have hsum : (∑ j ∈ Finset.range u.height, Real.sqrt ((2 : ℝ) ^ j)) ≤
      ∑ j ∈ Finset.range (u.height + 1), Real.sqrt ((2 : ℝ) ^ j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => Real.sqrt_nonneg _)
  have hb := sum_sqrt_two_pow_le u.height
  have hc := descentRightTrace_charge_le_geometric test d u
  nlinarith


end MonoidProduct.DyadicNode
