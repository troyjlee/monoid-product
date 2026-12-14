import MonoidProduct.Tropical.Block.Hulls.Tree

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Whole-hull tests and first/last hulls in a window

Part 1 of `alg:hull-gap` of [MS1]: test whether a public
position window contains an entire intrinsic hull, and find its first or last such hull.  Only
diagonal products are used: every node test is one diagonal-product call (`hasProfile_nodeSat`,
profile `2 A √len`).

* `descend a letter read x u`: from a node, move to the left child if it is saturated, otherwise
  to the right child if it is saturated, and stop when both are unsaturated (a leaf stops).  From
  a saturated node it reaches the first hull below it (`descend_spec`); `descendR` tests the right
  child first and reaches the last hull (`descendR_spec`).  Cost: the geometric sum of the child
  tests along the path, `20 A √len` (`hasProfile_descend`).
* `hullsIn a letter read x lo hi`: the hulls lying in the position window `[lo, hi)`;
  `firstHull`, `lastHull` select the one with the least or greatest left end.
* `hasProfile_firstHull`, `hasProfile_lastHull`: the window contains a hull exactly when one of
  its maximal dyadic cover nodes is saturated; all cover nodes are tested and the descent runs in
  the first (or last) saturated one.  Profile `80 A √(hi - lo)`.

A non-dyadic window is never declared to contain a hull because its own product saturates: only
dyadic nodes are tested.
-/

namespace MonoidProduct.BlockTriangular.Hulls

open Finset MonoidProduct.Tropical.ExactHistory

section Semantics

variable {V : Type} [Monoid V] [DecidableEq V]
    {W : Type} [Monoid W] [Fintype W] [DecidableEq W] [cfg : HullProjection V W]
    {S X : Type} {n D : ℕ}
variable (a : W) (letter : S → V) (read : X → Fin n → S)

open Classical in
/-- **The descent**: the left child if it is saturated, otherwise the right child if it is
saturated; stop when both are unsaturated. -/
noncomputable def descend (x : X) (u : DyadicNode D) : DyadicNode D :=
  if h : 0 < u.height then
    if NodeSat a letter read x (u.left h) then descend x (u.left h)
    else if NodeSat a letter read x (u.right h) then descend x (u.right h) else u
  else u
termination_by u.height
decreasing_by all_goals (simp only [DyadicNode.left, DyadicNode.right]; omega)

open Classical in
/-- **The mirror descent**: the right child first. -/
noncomputable def descendR (x : X) (u : DyadicNode D) : DyadicNode D :=
  if h : 0 < u.height then
    if NodeSat a letter read x (u.right h) then descendR x (u.right h)
    else if NodeSat a letter read x (u.left h) then descendR x (u.left h) else u
  else u
termination_by u.height
decreasing_by all_goals (simp only [DyadicNode.left, DyadicNode.right]; omega)

open Classical in
/-- The hulls lying in the position window `[lo, hi)`. -/
noncomputable def hullsIn (x : X) (lo hi : ℕ) : Finset (DyadicNode D) :=
  univ.filter fun u => IsHull a letter read x u ∧ lo ≤ u.lo ∧ u.hi ≤ hi

open Classical in
/-- **The first hull in a window**, or `none`. -/
noncomputable def firstHull (x : X) (lo hi : ℕ) : Option (DyadicNode D) :=
  if h : (hullsIn a letter read x lo hi).Nonempty then
    some (Classical.choose ((hullsIn a letter read x lo hi).exists_min_image DyadicNode.lo h))
  else none

open Classical in
/-- **The last hull in a window**, or `none`. -/
noncomputable def lastHull (x : X) (lo hi : ℕ) : Option (DyadicNode D) :=
  if h : (hullsIn a letter read x lo hi).Nonempty then
    some (Classical.choose ((hullsIn a letter read x lo hi).exists_max_image DyadicNode.lo h))
  else none

variable {a letter read} {x : X}

/-- A node below `u` is `u` or lies below one of its children. -/
private theorem sc_below_cases {u v : DyadicNode D} (hvu : v.Below u) :
    v = u ∨ ∃ h : 0 < u.height, v.Below (u.left h) ∨ v.Below (u.right h) := by
  by_cases hh : v.height = u.height
  · exact Or.inl (DyadicNode.eq_of_below_of_height_eq hvu hh)
  have hlt : v.height < u.height := lt_of_le_of_ne hvu.1 hh
  exact Or.inr ⟨by omega, DyadicNode.below_child hvu hlt⟩

private theorem sc_not_nodeSat_left {u : DyadicNode D} (hu : IsHull a letter read x u)
    (h : 0 < u.height) : ¬ NodeSat a letter read x (u.left h) :=
  (((isHull_iff_children u).1 hu).2 h).1

private theorem sc_not_nodeSat_right {u : DyadicNode D} (hu : IsHull a letter read x u)
    (h : 0 < u.height) : ¬ NodeSat a letter read x (u.right h) :=
  (((isHull_iff_children u).1 hu).2 h).2

theorem mem_hullsIn {lo hi : ℕ} {u : DyadicNode D} :
    u ∈ hullsIn a letter read x lo hi ↔ IsHull a letter read x u ∧ lo ≤ u.lo ∧ u.hi ≤ hi := by
  classical
  simp [hullsIn]

/-- **The descent reaches the first hull** below a saturated node. -/
theorem descend_spec {u : DyadicNode D} (hu : NodeSat a letter read x u) :
    IsHull a letter read x (descend a letter read x u) ∧ (descend a letter read x u).Below u ∧
      ∀ v, IsHull a letter read x v → v.Below u → (descend a letter read x u).lo ≤ v.lo := by
  generalize hm : u.height = m
  induction m using Nat.strong_induction_on generalizing u with
  | h m ih =>
  by_cases h : 0 < u.height
  swap
  · rw [descend.eq_1, dite_eq_right h]
    have hhull : IsHull a letter read x u := (isHull_leaf_iff (by omega)).2 hu
    exact ⟨hhull, DyadicNode.Below.refl u, fun v hv hvu =>
      (congrArg DyadicNode.lo (hhull.2 v hvu hv.1)).ge⟩
  have hlh : (u.left h).height < m := by change u.height - 1 < m; omega
  have hrh : (u.right h).height < m := by change u.height - 1 < m; omega
  by_cases hl : NodeSat a letter read x (u.left h)
  · rw [descend.eq_1, dite_eq_left h, ite_eq_left hl]
    obtain ⟨h1, h2, h3⟩ := ih _ hlh hl rfl
    refine ⟨h1, h2.trans (u.left_below h), fun v hv hvu => ?_⟩
    rcases sc_below_cases hvu with hvu' | ⟨_, hvl | hvr⟩
    · subst hvu'
      exact absurd hl (sc_not_nodeSat_left hv h)
    · exact h3 v hv hvl
    · have a1 := lo_le_of_below h2
      have a2 := lo_le_of_below hvr
      have a3 := hi_left u h
      have a4 := (descend a letter read x (u.left h)).lo_lt_hi
      omega
  by_cases hr : NodeSat a letter read x (u.right h)
  · rw [descend.eq_1, dite_eq_left h, ite_eq_right hl, ite_eq_left hr]
    obtain ⟨h1, h2, h3⟩ := ih _ hrh hr rfl
    refine ⟨h1, h2.trans (u.right_below h), fun v hv hvu => ?_⟩
    rcases sc_below_cases hvu with hvu' | ⟨_, hvl | hvr⟩
    · subst hvu'
      exact absurd hr (sc_not_nodeSat_right hv h)
    · exact absurd (nodeSat_hereditary hvl hv.1) hl
    · exact h3 v hv hvr
  · rw [descend.eq_1, dite_eq_left h, ite_eq_right hl, ite_eq_right hr]
    have hhull : IsHull a letter read x u := (isHull_iff_children u).2 ⟨hu, fun _ => ⟨hl, hr⟩⟩
    exact ⟨hhull, DyadicNode.Below.refl u, fun v hv hvu =>
      (congrArg DyadicNode.lo (hhull.2 v hvu hv.1)).ge⟩

/-- **The mirror descent reaches the last hull** below a saturated node. -/
theorem descendR_spec {u : DyadicNode D} (hu : NodeSat a letter read x u) :
    IsHull a letter read x (descendR a letter read x u) ∧ (descendR a letter read x u).Below u ∧
      ∀ v, IsHull a letter read x v → v.Below u → v.lo ≤ (descendR a letter read x u).lo := by
  generalize hm : u.height = m
  induction m using Nat.strong_induction_on generalizing u with
  | h m ih =>
  by_cases h : 0 < u.height
  swap
  · rw [descendR.eq_1, dite_eq_right h]
    have hhull : IsHull a letter read x u := (isHull_leaf_iff (by omega)).2 hu
    exact ⟨hhull, DyadicNode.Below.refl u, fun v hv hvu =>
      (congrArg DyadicNode.lo (hhull.2 v hvu hv.1)).le⟩
  have hlh : (u.left h).height < m := by change u.height - 1 < m; omega
  have hrh : (u.right h).height < m := by change u.height - 1 < m; omega
  by_cases hr : NodeSat a letter read x (u.right h)
  · rw [descendR.eq_1, dite_eq_left h, ite_eq_left hr]
    obtain ⟨h1, h2, h3⟩ := ih _ hrh hr rfl
    refine ⟨h1, h2.trans (u.right_below h), fun v hv hvu => ?_⟩
    rcases sc_below_cases hvu with hvu' | ⟨_, hvl | hvr⟩
    · subst hvu'
      exact absurd hr (sc_not_nodeSat_right hv h)
    · have a1 := lo_le_of_below h2
      have a2 := lo_le_of_below hvl
      have a3 := hi_left u h
      have a4 := v.lo_lt_hi
      omega
    · exact h3 v hv hvr
  by_cases hl : NodeSat a letter read x (u.left h)
  · rw [descendR.eq_1, dite_eq_left h, ite_eq_right hr, ite_eq_left hl]
    obtain ⟨h1, h2, h3⟩ := ih _ hlh hl rfl
    refine ⟨h1, h2.trans (u.left_below h), fun v hv hvu => ?_⟩
    rcases sc_below_cases hvu with hvu' | ⟨_, hvl | hvr⟩
    · subst hvu'
      exact absurd hl (sc_not_nodeSat_left hv h)
    · exact h3 v hv hvl
    · exact absurd (nodeSat_hereditary hvr hv.1) hr
  · rw [descendR.eq_1, dite_eq_left h, ite_eq_right hr, ite_eq_right hl]
    have hhull : IsHull a letter read x u := (isHull_iff_children u).2 ⟨hu, fun _ => ⟨hl, hr⟩⟩
    exact ⟨hhull, DyadicNode.Below.refl u, fun v hv hvu =>
      (congrArg DyadicNode.lo (hhull.2 v hvu hv.1)).le⟩

theorem firstHull_eq_some_iff {lo hi : ℕ} {u : DyadicNode D} :
    firstHull a letter read x lo hi = some u ↔
      u ∈ hullsIn a letter read x lo hi ∧
        ∀ v ∈ hullsIn (D := D) a letter read x lo hi, u.lo ≤ v.lo := by
  unfold firstHull
  constructor
  · intro he
    split_ifs at he with hne
    obtain ⟨h1, h2⟩ := Classical.choose_spec
      ((hullsIn a letter read x lo hi).exists_min_image DyadicNode.lo hne)
    rw [Option.some_inj] at he
    subst he
    exact ⟨h1, h2⟩
  · rintro ⟨hu, hmin⟩
    have hne : (hullsIn a letter read x lo hi).Nonempty := ⟨u, hu⟩
    rw [dite_eq_left hne, Option.some_inj]
    obtain ⟨h1, h2⟩ := Classical.choose_spec
      ((hullsIn a letter read x lo hi).exists_min_image DyadicNode.lo hne)
    exact hull_eq_of_lo_eq (mem_hullsIn.1 h1).1 (mem_hullsIn.1 hu).1
      (le_antisymm (h2 u hu) (hmin _ h1))

theorem firstHull_eq_none_iff {lo hi : ℕ} :
    firstHull (D := D) a letter read x lo hi = none ↔
      hullsIn (D := D) a letter read x lo hi = ∅ := by
  unfold firstHull
  rw [← Finset.not_nonempty_iff_eq_empty]
  split_ifs with hne <;> simp [hne]

theorem lastHull_eq_some_iff {lo hi : ℕ} {u : DyadicNode D} :
    lastHull a letter read x lo hi = some u ↔
      u ∈ hullsIn a letter read x lo hi ∧
        ∀ v ∈ hullsIn (D := D) a letter read x lo hi, v.lo ≤ u.lo := by
  unfold lastHull
  constructor
  · intro he
    split_ifs at he with hne
    obtain ⟨h1, h2⟩ := Classical.choose_spec
      ((hullsIn a letter read x lo hi).exists_max_image DyadicNode.lo hne)
    rw [Option.some_inj] at he
    subst he
    exact ⟨h1, h2⟩
  · rintro ⟨hu, hmax⟩
    have hne : (hullsIn a letter read x lo hi).Nonempty := ⟨u, hu⟩
    rw [dite_eq_left hne, Option.some_inj]
    obtain ⟨h1, h2⟩ := Classical.choose_spec
      ((hullsIn a letter read x lo hi).exists_max_image DyadicNode.lo hne)
    exact hull_eq_of_lo_eq (mem_hullsIn.1 h1).1 (mem_hullsIn.1 hu).1
      (le_antisymm (hmax _ h1) (h2 u hu))

theorem lastHull_eq_none_iff {lo hi : ℕ} :
    lastHull (D := D) a letter read x lo hi = none ↔
      hullsIn (D := D) a letter read x lo hi = ∅ := by
  unfold lastHull
  rw [← Finset.not_nonempty_iff_eq_empty]
  split_ifs with hne <;> simp [hne]

end Semantics

section Generic

/-! ## Generic descents and scans -/

variable {V : Type} [Monoid V] [DecidableEq V]
    {W : Type} [Monoid W] [Fintype W] [DecidableEq W] [cfg : HullProjection V W]
    {S X : Type} {n D : ℕ} {a : W}
  {letter : S → V} {read : X → Fin n → S}

/-- A generic descent (left or right child first) stays below its start. -/
private theorem sc_desc_below (fst snd : (u : DyadicNode D) → 0 < u.height → DyadicNode D)
    (hfst : ∀ u h, (fst u h).Below u ∧ (fst u h).height < u.height)
    (hsnd : ∀ u h, (snd u h).Below u ∧ (snd u h).height < u.height)
    (desc : X → DyadicNode D → DyadicNode D)
    (heq : ∀ x u, desc x u = if h : 0 < u.height then
      if NodeSat a letter read x (fst u h) then desc x (fst u h)
      else if NodeSat a letter read x (snd u h) then desc x (snd u h) else u else u)
    (x : X) (u : DyadicNode D) : (desc x u).Below u := by
  generalize hm : u.height = m
  induction m using Nat.strong_induction_on generalizing u with
  | h m ih =>
  rw [heq]
  split_ifs with h h1 h2
  · exact (ih _ (by have := (hfst u h).2; omega) _ rfl).trans (hfst u h).1
  · exact (ih _ (by have := (hsnd u h).2; omega) _ rfl).trans (hsnd u h).1
  · exact DyadicNode.Below.refl u
  · exact DyadicNode.Below.refl u

open Classical in
/-- **The paid generic descent**: the two child tests at every level, along the path. -/
private theorem sc_hasProfile_desc [DecidableEq S] [Fintype X] {B : ℝ} (hB : 0 ≤ B)
    (hnode : ∀ v : DyadicNode D, HasProfile read (fun x => decide (NodeSat a letter read x v))
      (fun _ => 2 * B * Real.sqrt (len v)))
    (fst snd : (u : DyadicNode D) → 0 < u.height → DyadicNode D)
    (hfst : ∀ u h, (fst u h).Below u ∧ (fst u h).height < u.height ∧ 2 * len (fst u h) = len u)
    (hsnd : ∀ u h, (snd u h).Below u ∧ (snd u h).height < u.height ∧ 2 * len (snd u h) = len u)
    (hdisj : ∀ u h (w : DyadicNode D), w.Below (fst u h) → w.Below (snd u h) → False)
    (desc : X → DyadicNode D → DyadicNode D)
    (heq : ∀ x u, desc x u = if h : 0 < u.height then
      if NodeSat a letter read x (fst u h) then desc x (fst u h)
      else if NodeSat a letter read x (snd u h) then desc x (snd u h) else u else u)
    (u : DyadicNode D) :
    HasProfile read (fun x => desc x u) (fun _ => 20 * B * Real.sqrt (len u)) := by
  have hb : ∀ x v, (desc x v).Below v := sc_desc_below (a := a) (letter := letter)
    (read := read) fst snd (fun u h => ⟨(hfst u h).1, (hfst u h).2.1⟩)
    (fun u h => ⟨(hsnd u h).1, (hsnd u h).2.1⟩) desc heq
  generalize hm : u.height = m
  induction m using Nat.strong_induction_on generalizing u with
  | h m ih =>
  by_cases h : 0 < u.height
  swap
  · have hconst : ∀ x, desc x u = u := fun x => by rw [heq, dite_eq_right h]
    exact (HasProfile.const read _ fun x y => by rw [hconst x, hconst y]).mono fun _ => by
      positivity
  obtain ⟨hb₁, hh₁, hl₁⟩ := hfst u h
  obtain ⟨hb₂, hh₂, hl₂⟩ := hsnd u h
  have ih₁ := ih _ (by omega) (fst u h) rfl
  have ih₂ := ih _ (by omega) (snd u h) rfl
  have hnot₁ : ¬ u.Below (fst u h) := fun hu => by have := hu.1; omega
  have hnot₂ : ¬ u.Below (snd u h) := fun hu => by have := hu.1; omega
  have hlen : (len (snd u h) : ℝ) = len (fst u h) := by exact_mod_cast (by omega : _ = _)
  have hs0 : 0 ≤ Real.sqrt (len (fst u h)) := Real.sqrt_nonneg _
  -- the second test, on the inputs whose first child is unsaturated
  have hfib : ∀ b : Bool, HasProfile
      (fun z : {x // decide (NodeSat a letter read x (fst u h)) = b} => read z.1)
      (fun z => desc z.1 u) (fun _ => 22 * B * Real.sqrt (len (fst u h))) := by
    intro b
    cases b with
    | true =>
      have he : ∀ z : {x // decide (NodeSat a letter read x (fst u h)) = true},
          desc z.1 u = desc z.1 (fst u h) := fun z => by
        rw [heq, dite_eq_left h, ite_eq_left (of_decide_eq_true z.2)]
      refine ((ih₁.comap Subtype.val).ofKer fun z z' => by rw [he z, he z']).mono fun _ => ?_
      have : 0 ≤ B * Real.sqrt (len (fst u h)) := mul_nonneg hB hs0
      linarith
    | false =>
      have hseq := ((hnode (snd u h)).comap
        (Subtype.val : {x // decide (NodeSat a letter read x (fst u h)) = false} → X)).seq
        (g := fun z => desc z.1 u) (d := fun _ => 20 * B * Real.sqrt (len (snd u h)))
        fun b' => by
          cases b' with
          | true =>
            have he : ∀ w : {z : {x // decide (NodeSat a letter read x (fst u h)) = false} //
                decide (NodeSat a letter read z.1 (snd u h)) = true},
                desc w.1.1 u = desc w.1.1 (snd u h) := fun w => by
              rw [heq, dite_eq_left h, ite_eq_right (of_decide_eq_false w.1.2),
                ite_eq_left (of_decide_eq_true w.2)]
            exact (ih₂.comap fun w : {z : {x // decide (NodeSat a letter read x (fst u h)) =
                false} // decide (NodeSat a letter read z.1 (snd u h)) = true} => w.1.1).ofKer
              fun w w' => by rw [he w, he w']
          | false =>
            have he : ∀ w : {z : {x // decide (NodeSat a letter read x (fst u h)) = false} //
                decide (NodeSat a letter read z.1 (snd u h)) = false}, desc w.1.1 u = u :=
              fun w => by
                rw [heq, dite_eq_left h, ite_eq_right (of_decide_eq_false w.1.2),
                  ite_eq_right (of_decide_eq_false w.2)]
            exact (HasProfile.const _ _ fun w w' => by rw [he w, he w']).mono fun _ => by
              positivity
      have hdet : ∀ z : {x // decide (NodeSat a letter read x (fst u h)) = false},
          decide (NodeSat a letter read z.1 (snd u h)) = true ↔
            (desc z.1 u).Below (snd u h) := by
        intro z
        by_cases h2 : NodeSat a letter read z.1 (snd u h)
        · rw [heq, dite_eq_left h, ite_eq_right (of_decide_eq_false z.2), ite_eq_left h2]
          exact ⟨fun _ => hb _ _, fun _ => decide_eq_true h2⟩
        · rw [heq, dite_eq_left h, ite_eq_right (of_decide_eq_false z.2), ite_eq_right h2]
          exact ⟨fun h' => absurd (of_decide_eq_true h') h2, fun h' => absurd h' hnot₂⟩
      refine (hseq.ofKer (g := fun z => desc z.1 u) fun z z' => ?_).mono fun _ => ?_
      · simp only [Prod.mk.injEq]
        refine ⟨fun h' => h'.2, fun h' => ⟨Bool.eq_iff_iff.2 ?_, h'⟩⟩
        rw [hdet z, hdet z', h']
      · rw [hlen]
        linarith
  have hdet : ∀ x, decide (NodeSat a letter read x (fst u h)) = true ↔
      (desc x u).Below (fst u h) := by
    intro x
    by_cases h1 : NodeSat a letter read x (fst u h)
    · rw [heq, dite_eq_left h, ite_eq_left h1]
      exact ⟨fun _ => hb _ _, fun _ => decide_eq_true h1⟩
    · refine ⟨fun h' => absurd (of_decide_eq_true h') h1, fun h' => ?_⟩
      rw [heq, dite_eq_left h, ite_eq_right h1] at h'
      split_ifs at h' with h2
      · exact (hdisj u h _ h' (hb _ _)).elim
      · exact (hnot₁ h').elim
  have hseq := (hnode (fst u h)).seq (g := fun x => desc x u)
    (d := fun _ => 22 * B * Real.sqrt (len (fst u h))) hfib
  refine (hseq.ofKer (g := fun x => desc x u) fun x y => ?_).mono fun _ => ?_
  · simp only [Prod.mk.injEq]
    refine ⟨fun h' => h'.2, fun h' => ⟨Bool.eq_iff_iff.2 ?_, h'⟩⟩
    rw [hdet x, hdet y, h']
  · have hlu : (len u : ℝ) = 2 * len (fst u h) := by exact_mod_cast hl₁.symm
    have hsq1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (len (fst u h)))
    have hsq2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (len u))
    have ht0 := Real.sqrt_nonneg (len u : ℝ)
    have hkey : 6 * Real.sqrt (len (fst u h)) ≤ 5 * Real.sqrt (len u) := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hkey hB]

/-- A list search depends only on the list of test answers. -/
private theorem sc_find?_congr {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, l.map p = l.map q → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.find?_cons, h.1, sc_find?_congr h.2]

/-- **The semantic scan**: the descent in the first saturated node of a list of cover nodes,
ordered by a relation, selects the extreme hull of the window. -/
private theorem sc_scan_spec {x : X} {lo hi : ℕ} (l : List (DyadicNode D))
    (hl : ∀ Q, Q ∈ l ↔ Q ∈ DyadicNode.maximalCover (DyadicNode.window D lo hi))
    (R : DyadicNode D → DyadicNode D → Prop)
    (hord : l.Pairwise fun Q Q' => ∀ d v : DyadicNode D, d.Below Q → v.Below Q' → R d v)
    (desc : X → DyadicNode D → DyadicNode D)
    (hdesc : ∀ Q, NodeSat a letter read x Q → IsHull a letter read x (desc x Q) ∧
      (desc x Q).Below Q ∧ ∀ v, IsHull a letter read x v → v.Below Q → R (desc x Q) v) :
    (∀ Q, l.find? (fun Q => decide (NodeSat a letter read x Q)) = some Q →
      desc x Q ∈ hullsIn a letter read x lo hi ∧
        ∀ v ∈ hullsIn (D := D) a letter read x lo hi, R (desc x Q) v) ∧
    (l.find? (fun Q => decide (NodeSat a letter read x Q)) = none →
      hullsIn (D := D) a letter read x lo hi = ∅) := by
  have hcov : ∀ v, v ∈ hullsIn (D := D) a letter read x lo hi →
      ∃ Q' ∈ l, v.Below Q' ∧ NodeSat a letter read x Q' := by
    intro v hv
    obtain ⟨hvh, hva, hvb⟩ := mem_hullsIn.1 hv
    obtain ⟨Q', hQ', hvQ'⟩ := DyadicNode.exists_maximal_above _ v
      ((DyadicNode.positions_subset_window_iff v lo hi).2 ⟨hva, hvb⟩)
    exact ⟨Q', (hl Q').2 hQ', hvQ', nodeSat_hereditary hvQ' hvh.1⟩
  refine ⟨fun Q hQ => ?_, fun hQ => ?_⟩
  · obtain ⟨hsat, as, bs, hsplit, has⟩ := List.find?_eq_some_iff_append.1 hQ
    have hsat' : NodeSat a letter read x Q := of_decide_eq_true hsat
    obtain ⟨h1, h2, h3⟩ := hdesc Q hsat'
    have hQl : Q ∈ l := List.mem_of_find?_eq_some hQ
    have hQW := (DyadicNode.mem_maximalCover.1 ((hl Q).1 hQl)).1
    refine ⟨mem_hullsIn.2 ⟨h1, (DyadicNode.positions_subset_window_iff _ lo hi).1
      (h2.2.trans hQW)⟩, fun v hv => ?_⟩
    obtain ⟨Q', hQ'l, hvQ', hQ'sat⟩ := hcov v hv
    rw [hsplit] at hQ'l hord
    rcases List.mem_append.1 hQ'l with hQ'a | hQ'b
    · have := has Q' hQ'a
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact absurd hQ'sat this
    · rcases List.mem_cons.1 hQ'b with rfl | hQ'b
      · exact h3 v (mem_hullsIn.1 hv).1 hvQ'
      · exact (List.pairwise_cons.1 (List.pairwise_append.1 hord).2.1).1 Q' hQ'b _ v h2 hvQ'
  · rw [List.find?_eq_none] at hQ
    refine Finset.eq_empty_iff_forall_notMem.2 fun v hv => ?_
    obtain ⟨Q', hQ'l, -, hQ'sat⟩ := hcov v hv
    exact hQ Q' hQ'l (decide_eq_true hQ'sat)

open Classical in
/-- **The paid scan**: the tests of all nodes of a list, then the descent in the first
saturated one. -/
private theorem sc_hasProfile_scan [DecidableEq S] [Fintype X] {c B : ℝ} (hc : 0 ≤ c)
    (hB : 0 ≤ B)
    (hnode : ∀ v : DyadicNode D, HasProfile read (fun x => decide (NodeSat a letter read x v))
      (fun _ => 2 * c * Real.sqrt (len v)))
    (desc : X → DyadicNode D → DyadicNode D)
    (hdesc : ∀ v, HasProfile read (fun x => desc x v) (fun _ => 20 * c * Real.sqrt (len v)))
    (l : List (DyadicNode D)) (hsum : (l.map fun Q => Real.sqrt (len Q)).sum ≤ 8 * B)
    (hlen : ∀ Q ∈ l, Real.sqrt (len Q) ≤ B) :
    HasProfile read
      (fun x => (l.find? fun Q => decide (NodeSat a letter read x Q)).map (desc x))
      (fun _ => 72 * c * B) := by
  have htests := MonoidProduct.HiddenAtoms.Unitriangular.hasProfile_mapList (read := read) l
    (fun Q x => decide (NodeSat a letter read x Q))
    (fun Q _ => 2 * c * Real.sqrt (len Q)) fun Q _ => hnode Q
  have hfib : ∀ t : List Bool, HasProfile
      (fun z : {x // (l.map fun Q => decide (NodeSat a letter read x Q)) = t} => read z.1)
      (fun z => (l.find? fun Q => decide (NodeSat a letter read z.1 Q)).map (desc z.1))
      (fun _ => 20 * c * B) := by
    intro t
    rcases isEmpty_or_nonempty
        {x // (l.map fun Q => decide (NodeSat a letter read x Q)) = t} with hZ | hZ
    · exact MonoidProduct.HiddenAtoms.Partition.hasProfile_of_isEmpty _ _ _
    obtain ⟨z₀⟩ := hZ
    have hfind : ∀ z : {x // (l.map fun Q => decide (NodeSat a letter read x Q)) = t},
        (l.find? fun Q => decide (NodeSat a letter read z.1 Q)) =
          l.find? fun Q => decide (NodeSat a letter read z₀.1 Q) :=
      fun z => sc_find?_congr (z.2.trans z₀.2.symm)
    cases hQ : l.find? fun Q => decide (NodeSat a letter read z₀.1 Q) with
    | none =>
      refine (HasProfile.const _ _ fun z z' => ?_).mono fun _ => by positivity
      simp only [hfind z, hfind z', hQ, Option.map_none]
    | some Q =>
      have he : ∀ z : {x // (l.map fun Q => decide (NodeSat a letter read x Q)) = t},
          (l.find? fun Q => decide (NodeSat a letter read z.1 Q)).map (desc z.1) =
            some (desc z.1 Q) :=
        fun z => by rw [hfind z, hQ, Option.map_some]
      refine (((hdesc Q).comap Subtype.val).ofKer fun z z' => ?_).mono fun _ => ?_
      · rw [he z, he z', Option.some_inj]
      · exact mul_le_mul_of_nonneg_left (hlen Q (List.mem_of_find?_eq_some hQ))
          (by positivity)
  have hseq := htests.seq (g := fun x => (l.find? fun Q => decide (NodeSat a letter read x Q)).map
    (desc x)) (d := fun _ => 20 * c * B) hfib
  refine (hseq.output _ fun x y hxy => (Prod.mk.inj hxy).2).mono fun _ => ?_
  rw [List.sum_map_mul_left]
  have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * c)
  nlinarith

/-- The cover nodes of a window have total square-root length at most `8 √(hi - lo)`. -/
private theorem sc_cover_sum {lo hi : ℕ} (hhi : hi ≤ 2 ^ D) :
    ((DyadicNode.orderedCover D lo hi).map fun Q => Real.sqrt (len Q)).sum ≤
      8 * Real.sqrt ((hi - lo : ℕ) : ℝ) := by
  classical
  rw [← List.sum_toFinset _ (DyadicNode.orderedCover_nodup _ _ _),
    DyadicNode.orderedCover_toFinset]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun Q _ => ?_)
    (DyadicNode.maximalCover_sum_sqrt_length_le (L := D) lo hi hhi)
  rw [DyadicNode.card_positions]
  rfl

/-- Every cover node of a window is at most as long as the window. -/
private theorem sc_cover_len {lo hi : ℕ} (hhi : hi ≤ 2 ^ D) {Q : DyadicNode D}
    (hQ : Q ∈ DyadicNode.orderedCover D lo hi) :
    Real.sqrt (len Q) ≤ Real.sqrt ((hi - lo : ℕ) : ℝ) := by
  apply Real.sqrt_le_sqrt
  have h := Finset.card_le_card
    (DyadicNode.mem_maximalCover.1 ((DyadicNode.mem_orderedCover _ _ Q).1 hQ)).1
  rw [DyadicNode.card_positions, DyadicNode.card_window _ _ hhi] at h
  exact_mod_cast (show len Q ≤ hi - lo by unfold len; omega)

end Generic

section Cost

variable {V : Type} [Monoid V] [DecidableEq V]
    {W : Type} [Monoid W] [Fintype W] [DecidableEq W] [cfg : HullProjection V W]
    {S X : Type} {n D : ℕ} [Finite S] [DecidableEq S] [Fintype X]
  {a : W} {letter : S → V} {read : X → Fin n → S} {A : ℝ}

/-- **The node test**: one diagonal-product call. -/
theorem hasProfile_nodeSat (hA : DiagonalRootFamily W A) (u : DyadicNode D) :
    HasProfile read (fun x => decide (NodeSat a letter read x u))
      (fun _ => 2 * A * Real.sqrt (len u)) := by
  classical
  have hlen : u.hi - u.lo = len u := by have := hi_eq u; omega
  refine ((hasProfile_dprod hA letter read u.lo u.hi).output _ fun x y hxy => ?_).mono
    fun _ => ?_
  · exact decide_eq_decide.2 (by unfold NodeSat; rw [hxy])
  · rw [hlen, mul_assoc]

/-- **The paid descent**: at most `20 A √len` at every input. -/
theorem hasProfile_descend (hA : DiagonalRootFamily W A) (u : DyadicNode D) :
    HasProfile read (fun x => descend a letter read x u)
      (fun _ => 20 * A * Real.sqrt (len u)) := by
  classical
  refine sc_hasProfile_desc hA.nonneg (fun v => hasProfile_nodeSat hA v)
    (fun u h => u.left h) (fun u h => u.right h)
    (fun u h => ⟨u.left_below h, by change u.height - 1 < u.height; omega, (len_child u h).1⟩)
    (fun u h => ⟨u.right_below h, by change u.height - 1 < u.height; omega, (len_child u h).2⟩)
    (fun u h w hl hr => ?_) (descend a letter read) (fun x u => descend.eq_1 a letter read x u) u
  have a1 := lo_le_of_below hl
  have a2 := lo_le_of_below hr
  have a3 := hi_left u h
  have a4 := w.lo_lt_hi
  omega

theorem hasProfile_descendR (hA : DiagonalRootFamily W A) (u : DyadicNode D) :
    HasProfile read (fun x => descendR a letter read x u)
      (fun _ => 20 * A * Real.sqrt (len u)) := by
  classical
  refine sc_hasProfile_desc hA.nonneg (fun v => hasProfile_nodeSat hA v)
    (fun u h => u.right h) (fun u h => u.left h)
    (fun u h => ⟨u.right_below h, by change u.height - 1 < u.height; omega, (len_child u h).2⟩)
    (fun u h => ⟨u.left_below h, by change u.height - 1 < u.height; omega, (len_child u h).1⟩)
    (fun u h w hr hl => ?_) (descendR a letter read)
    (fun x u => descendR.eq_1 a letter read x u) u
  have a1 := lo_le_of_below hl
  have a2 := lo_le_of_below hr
  have a3 := hi_left u h
  have a4 := w.lo_lt_hi
  omega

/-- **The first hull in a public window** (`alg:hull-gap`, part 1). -/
theorem hasProfile_firstHull (hA : DiagonalRootFamily W A) {lo hi : ℕ}
    (hhi : hi ≤ 2 ^ D) :
    HasProfile read (fun x => firstHull (D := D) a letter read x lo hi)
      (fun _ => 80 * A * Real.sqrt ((hi - lo : ℕ) : ℝ)) := by
  classical
  have hfun : ∀ x, firstHull (D := D) a letter read x lo hi =
      ((DyadicNode.orderedCover D lo hi).find?
        fun Q => decide (NodeSat a letter read x Q)).map (descend a letter read x) := by
    intro x
    obtain ⟨hsome, hnone⟩ := sc_scan_spec (x := x) _
      (fun Q => DyadicNode.mem_orderedCover _ _ Q) (fun d v => d.lo ≤ v.lo)
      ((DyadicNode.orderedCover_pairwise D _ _).imp fun {Q Q'} hQQ' d v hd hv => by
        have a1 := lo_le_of_below hd
        have a2 := lo_le_of_below hv
        have a3 := d.lo_lt_hi
        omega)
      (descend a letter read) fun Q hQ => descend_spec hQ
    cases hQ : (DyadicNode.orderedCover D lo hi).find?
        fun Q => decide (NodeSat a letter read x Q) with
    | none => rw [Option.map_none, firstHull_eq_none_iff]; exact hnone hQ
    | some Q => rw [Option.map_some, firstHull_eq_some_iff]; exact hsome Q hQ
  have hscan := sc_hasProfile_scan (a := a) (letter := letter) (read := read) hA.nonneg
    (Real.sqrt_nonneg ((hi - lo : ℕ) : ℝ)) (fun v => hasProfile_nodeSat hA v)
    (descend a letter read) (fun v => hasProfile_descend hA v)
    _ (sc_cover_sum hhi) fun Q hQ => sc_cover_len hhi hQ
  rw [show (fun x => firstHull (D := D) a letter read x lo hi) = _ from funext hfun]
  refine hscan.mono fun _ => ?_
  have : 0 ≤ A * Real.sqrt ((hi - lo : ℕ) : ℝ) := mul_nonneg hA.nonneg (Real.sqrt_nonneg _)
  linarith

/-- **The last hull in a public window** (`alg:hull-gap`, part 1). -/
theorem hasProfile_lastHull (hA : DiagonalRootFamily W A) {lo hi : ℕ}
    (hhi : hi ≤ 2 ^ D) :
    HasProfile read (fun x => lastHull (D := D) a letter read x lo hi)
      (fun _ => 80 * A * Real.sqrt ((hi - lo : ℕ) : ℝ)) := by
  classical
  have hfun : ∀ x, lastHull (D := D) a letter read x lo hi =
      ((DyadicNode.orderedCover D lo hi).reverse.find?
        fun Q => decide (NodeSat a letter read x Q)).map (descendR a letter read x) := by
    intro x
    obtain ⟨hsome, hnone⟩ := sc_scan_spec (x := x) _
      (fun Q => List.mem_reverse.trans (DyadicNode.mem_orderedCover _ _ Q))
      (fun d v => v.lo ≤ d.lo)
      (List.pairwise_reverse.2 ((DyadicNode.orderedCover_pairwise D _ _).imp
        fun {Q Q'} hQQ' d v hd hv => by
          have a1 := lo_le_of_below hd
          have a2 := lo_le_of_below hv
          have a3 := v.lo_lt_hi
          omega))
      (descendR a letter read) fun Q hQ => descendR_spec hQ
    cases hQ : (DyadicNode.orderedCover D lo hi).reverse.find?
        fun Q => decide (NodeSat a letter read x Q) with
    | none => rw [Option.map_none, lastHull_eq_none_iff]; exact hnone hQ
    | some Q => rw [Option.map_some, lastHull_eq_some_iff]; exact hsome Q hQ
  have hsum := sc_cover_sum (D := D) (lo := lo) hhi
  rw [← List.sum_reverse, ← List.map_reverse] at hsum
  have hscan := sc_hasProfile_scan (a := a) (letter := letter) (read := read) hA.nonneg
    (Real.sqrt_nonneg ((hi - lo : ℕ) : ℝ)) (fun v => hasProfile_nodeSat hA v)
    (descendR a letter read) (fun v => hasProfile_descendR hA v)
    _ hsum fun Q hQ => sc_cover_len hhi (List.mem_reverse.1 hQ)
  rw [show (fun x => lastHull (D := D) a letter read x lo hi) = _ from funext hfun]
  refine hscan.mono fun _ => ?_
  have : 0 ≤ A * Real.sqrt ((hi - lo : ℕ) : ℝ) := mul_nonneg hA.nonneg (Real.sqrt_nonneg _)
  linarith

end Cost

end MonoidProduct.BlockTriangular.Hulls
