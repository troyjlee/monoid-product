import MonoidProduct.Tropical.HiddenAtoms.Utri.NodeAccess

set_option linter.style.header false

/-!
# Size-capped hull scans: first and last hulls in a window

The first part of `hid:hull-scan` of `square-root-products-and-optimization.tex`, for pure
letters of width `k + 4`, assuming the full products of pure width `k + 3`.

* `descend A L τ x u`: from a node, move to the left child if it is saturated, otherwise to
  the right child if it is saturated, and stop when both are unsaturated.  From a saturated
  node it reaches the first hull below it (`descend_spec`); `descendR` tests the right child
  first and reaches the last hull (`descendR_spec`).  Its cost is the geometric sum of the
  child tests along the path, at most `20 accConst C (1 + K) c √|Q|` at every input
  (`hasProfile_descend`).
* `hullsIn A L τ x a b`: the hulls lying in the public tick window `[a, b)`; `firstHull` and
  `lastHull` select the one with the smallest or largest left end (hulls are disjoint, so the
  selection is unique: `firstHull_eq_some_iff`).
* `hasProfile_firstHull`, `hasProfile_lastHull`: the window contains a hull exactly when one
  of its maximal dyadic cover nodes is saturated; all cover nodes are tested (their costs add
  up to `16 accConst C (1 + K) c √(b - a)`), and the descent runs in the first (or last)
  saturated one.  Profile `80 accConst C (1 + K) c √(b - a)`.
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.HiddenAtoms.NeighborOr
open MonoidProduct.Tropical.ExactHistory

section Semantics

variable {k D : ℕ} {X P : Type} (A : Partition X P) (L : ℕ × ℕ × P → TMat (k + 4)) (τ : ℝ)

open Classical in
/-- **The descent**: the left child if it is saturated, otherwise the right child if it is
saturated; stop when both are unsaturated. -/
noncomputable def descend (x : X) (u : DyadicNode D) : DyadicNode D :=
  if h : 0 < u.height then
    if NodeSat A L τ x (u.left h) then descend x (u.left h)
    else if NodeSat A L τ x (u.right h) then descend x (u.right h) else u
  else u
termination_by u.height
decreasing_by all_goals (simp only [DyadicNode.left, DyadicNode.right]; omega)

open Classical in
/-- **The mirror descent**: the right child first. -/
noncomputable def descendR (x : X) (u : DyadicNode D) : DyadicNode D :=
  if h : 0 < u.height then
    if NodeSat A L τ x (u.right h) then descendR x (u.right h)
    else if NodeSat A L τ x (u.left h) then descendR x (u.left h) else u
  else u
termination_by u.height
decreasing_by all_goals (simp only [DyadicNode.left, DyadicNode.right]; omega)

open Classical in
/-- The hulls lying in the tick window `[a, b)`. -/
noncomputable def hullsIn (x : X) (a b : ℕ) : Finset (DyadicNode D) :=
  univ.filter fun u => IsHull A L τ x u ∧ a ≤ nlo A u ∧ nhi A u ≤ b

open Classical in
/-- **The first hull in a window**, or `none`. -/
noncomputable def firstHull (x : X) (a b : ℕ) : Option (DyadicNode D) :=
  if h : (hullsIn A L τ x a b).Nonempty then
    some (Classical.choose ((hullsIn A L τ x a b).exists_min_image (nlo A) h))
  else none

open Classical in
/-- **The last hull in a window**, or `none`. -/
noncomputable def lastHull (x : X) (a b : ℕ) : Option (DyadicNode D) :=
  if h : (hullsIn A L τ x a b).Nonempty then
    some (Classical.choose ((hullsIn A L τ x a b).exists_max_image (nlo A) h))
  else none

variable {A L τ} {x : X}

/-- A node below `u` is `u` or lies below one of its children. -/
private theorem hs_below_cases {u v : DyadicNode D} (hvu : v.Below u) :
    v = u ∨ ∃ h : 0 < u.height, v.Below (u.left h) ∨ v.Below (u.right h) := by
  by_cases hh : v.height = u.height
  · exact Or.inl (DyadicNode.eq_of_below_of_height_eq hvu hh)
  have hlt : v.height < u.height := lt_of_le_of_ne hvu.1 hh
  exact Or.inr ⟨by omega, DyadicNode.below_child hvu hlt⟩

private theorem hs_not_nodeSat_left (hL : ∀ w, IsPure (L w)) {u : DyadicNode D}
    (hu : IsHull A L τ x u) (h : 0 < u.height) : ¬ NodeSat A L τ x (u.left h) := by
  obtain ⟨_, _, hl, _⟩ := (isHull_iff_children hL u).1 hu
  exact hl

private theorem hs_not_nodeSat_right (hL : ∀ w, IsPure (L w)) {u : DyadicNode D}
    (hu : IsHull A L τ x u) (h : 0 < u.height) : ¬ NodeSat A L τ x (u.right h) := by
  obtain ⟨_, _, _, hr⟩ := (isHull_iff_children hL u).1 hu
  exact hr

theorem mem_hullsIn {a b : ℕ} {u : DyadicNode D} :
    u ∈ hullsIn A L τ x a b ↔ IsHull A L τ x u ∧ a ≤ nlo A u ∧ nhi A u ≤ b := by
  classical
  simp [hullsIn]

/-- **The descent reaches the first hull** below a saturated node. -/
theorem descend_spec (hL : ∀ w, IsPure (L w)) {u : DyadicNode D} (hu : NodeSat A L τ x u) :
    IsHull A L τ x (descend A L τ x u) ∧ (descend A L τ x u).Below u ∧
      ∀ v, IsHull A L τ x v → v.Below u → nlo A (descend A L τ x u) ≤ nlo A v := by
  generalize hn : u.height = n
  induction n using Nat.strong_induction_on generalizing u with
  | h n ih =>
  have h : 0 < u.height := by
    by_contra h0
    exact not_nodeSat_leaf hL u (by omega) hu
  have hlh : (u.left h).height < n := by change u.height - 1 < n; omega
  have hrh : (u.right h).height < n := by change u.height - 1 < n; omega
  by_cases hl : NodeSat A L τ x (u.left h)
  · rw [descend.eq_1, dite_eq_left h, ite_eq_left hl]
    obtain ⟨h1, h2, h3⟩ := ih _ hlh hl rfl
    refine ⟨h1, h2.trans (u.left_below h), fun v hv hvu => ?_⟩
    rcases hs_below_cases hvu with hvu' | ⟨_, hvl | hvr⟩
    · subst hvu'
      exact absurd hl (hs_not_nodeSat_left hL hv h)
    · exact h3 v hv hvl
    · have a1 := nlo_le_of_below (A := A) h2
      have a2 := nlo_le_of_below (A := A) hvr
      have a3 := nhi_left (A := A) u h
      have a4 := nlo_lt_nhi (A := A) (descend A L τ x (u.left h))
      omega
  by_cases hr : NodeSat A L τ x (u.right h)
  · rw [descend.eq_1, dite_eq_left h, ite_eq_right hl, ite_eq_left hr]
    obtain ⟨h1, h2, h3⟩ := ih _ hrh hr rfl
    refine ⟨h1, h2.trans (u.right_below h), fun v hv hvu => ?_⟩
    rcases hs_below_cases hvu with hvu' | ⟨_, hvl | hvr⟩
    · subst hvu'
      exact absurd hr (hs_not_nodeSat_right hL hv h)
    · exact absurd (nodeSat_hereditary hL τ x hvl hv.1) hl
    · exact h3 v hv hvr
  · rw [descend.eq_1, dite_eq_left h, ite_eq_right hl, ite_eq_right hr]
    have hhull : IsHull A L τ x u := (isHull_iff_children hL u).2 ⟨hu, h, hl, hr⟩
    exact ⟨hhull, DyadicNode.Below.refl u, fun v hv hvu =>
      (congrArg (nlo A) (hhull.2 v hvu hv.1)).ge⟩

/-- **The mirror descent reaches the last hull** below a saturated node. -/
theorem descendR_spec (hL : ∀ w, IsPure (L w)) {u : DyadicNode D} (hu : NodeSat A L τ x u) :
    IsHull A L τ x (descendR A L τ x u) ∧ (descendR A L τ x u).Below u ∧
      ∀ v, IsHull A L τ x v → v.Below u → nlo A v ≤ nlo A (descendR A L τ x u) := by
  generalize hn : u.height = n
  induction n using Nat.strong_induction_on generalizing u with
  | h n ih =>
  have h : 0 < u.height := by
    by_contra h0
    exact not_nodeSat_leaf hL u (by omega) hu
  have hlh : (u.left h).height < n := by change u.height - 1 < n; omega
  have hrh : (u.right h).height < n := by change u.height - 1 < n; omega
  by_cases hr : NodeSat A L τ x (u.right h)
  · rw [descendR.eq_1, dite_eq_left h, ite_eq_left hr]
    obtain ⟨h1, h2, h3⟩ := ih _ hrh hr rfl
    refine ⟨h1, h2.trans (u.right_below h), fun v hv hvu => ?_⟩
    rcases hs_below_cases hvu with hvu' | ⟨_, hvl | hvr⟩
    · subst hvu'
      exact absurd hr (hs_not_nodeSat_right hL hv h)
    · have a1 := nlo_le_of_below (A := A) h2
      have a2 := nlo_le_of_below (A := A) hvl
      have a3 := nhi_left (A := A) u h
      have a4 := nlo_lt_nhi (A := A) v
      omega
    · exact h3 v hv hvr
  by_cases hl : NodeSat A L τ x (u.left h)
  · rw [descendR.eq_1, dite_eq_left h, ite_eq_right hr, ite_eq_left hl]
    obtain ⟨h1, h2, h3⟩ := ih _ hlh hl rfl
    refine ⟨h1, h2.trans (u.left_below h), fun v hv hvu => ?_⟩
    rcases hs_below_cases hvu with hvu' | ⟨_, hvl | hvr⟩
    · subst hvu'
      exact absurd hl (hs_not_nodeSat_left hL hv h)
    · exact h3 v hv hvl
    · exact absurd (nodeSat_hereditary hL τ x hvr hv.1) hr
  · rw [descendR.eq_1, dite_eq_left h, ite_eq_right hr, ite_eq_right hl]
    have hhull : IsHull A L τ x u := (isHull_iff_children hL u).2 ⟨hu, h, hl, hr⟩
    exact ⟨hhull, DyadicNode.Below.refl u, fun v hv hvu =>
      (congrArg (nlo A) (hhull.2 v hvu hv.1)).le⟩

theorem firstHull_eq_some_iff {a b : ℕ} {u : DyadicNode D} :
    firstHull A L τ x a b = some u ↔
      u ∈ hullsIn A L τ x a b ∧ ∀ v ∈ hullsIn (D := D) A L τ x a b, nlo A u ≤ nlo A v := by
  unfold firstHull
  constructor
  · intro he
    split_ifs at he with hne
    obtain ⟨h1, h2⟩ := Classical.choose_spec ((hullsIn A L τ x a b).exists_min_image (nlo A) hne)
    rw [Option.some_inj] at he
    subst he
    exact ⟨h1, h2⟩
  · rintro ⟨hu, hmin⟩
    have hne : (hullsIn A L τ x a b).Nonempty := ⟨u, hu⟩
    rw [dite_eq_left hne, Option.some_inj]
    obtain ⟨h1, h2⟩ := Classical.choose_spec ((hullsIn A L τ x a b).exists_min_image (nlo A) hne)
    exact hull_eq_of_nlo_eq (mem_hullsIn.1 h1).1 (mem_hullsIn.1 hu).1
      (le_antisymm (h2 u hu) (hmin _ h1))

theorem firstHull_eq_none_iff {a b : ℕ} :
    firstHull (D := D) A L τ x a b = none ↔ hullsIn (D := D) A L τ x a b = ∅ := by
  unfold firstHull
  rw [← Finset.not_nonempty_iff_eq_empty]
  split_ifs with hne <;> simp [hne]

theorem lastHull_eq_some_iff {a b : ℕ} {u : DyadicNode D} :
    lastHull A L τ x a b = some u ↔
      u ∈ hullsIn A L τ x a b ∧ ∀ v ∈ hullsIn (D := D) A L τ x a b, nlo A v ≤ nlo A u := by
  unfold lastHull
  constructor
  · intro he
    split_ifs at he with hne
    obtain ⟨h1, h2⟩ := Classical.choose_spec ((hullsIn A L τ x a b).exists_max_image (nlo A) hne)
    rw [Option.some_inj] at he
    subst he
    exact ⟨h1, h2⟩
  · rintro ⟨hu, hmax⟩
    have hne : (hullsIn A L τ x a b).Nonempty := ⟨u, hu⟩
    rw [dite_eq_left hne, Option.some_inj]
    obtain ⟨h1, h2⟩ := Classical.choose_spec ((hullsIn A L τ x a b).exists_max_image (nlo A) hne)
    exact hull_eq_of_nlo_eq (mem_hullsIn.1 h1).1 (mem_hullsIn.1 hu).1
      (le_antisymm (hmax _ h1) (h2 u hu))

theorem lastHull_eq_none_iff {a b : ℕ} :
    lastHull (D := D) A L τ x a b = none ↔ hullsIn (D := D) A L τ x a b = ∅ := by
  unfold lastHull
  rw [← Finset.not_nonempty_iff_eq_empty]
  split_ifs with hne <;> simp [hne]

end Semantics

section Generic

/-! ## Generic descents and scans -/

variable {k D : ℕ} {X P : Type} {A : Partition X P} {L : ℕ × ℕ × P → TMat (k + 4)} {τ : ℝ}

open Classical in
/-- A generic descent (left or right child first) stays below its start. -/
private theorem hs_desc_below (fst snd : (u : DyadicNode D) → 0 < u.height → DyadicNode D)
    (hfst : ∀ u h, (fst u h).Below u ∧ (fst u h).height < u.height)
    (hsnd : ∀ u h, (snd u h).Below u ∧ (snd u h).height < u.height)
    (desc : X → DyadicNode D → DyadicNode D)
    (heq : ∀ x u, desc x u = if h : 0 < u.height then
      if NodeSat A L τ x (fst u h) then desc x (fst u h)
      else if NodeSat A L τ x (snd u h) then desc x (snd u h) else u else u)
    (x : X) (u : DyadicNode D) : (desc x u).Below u := by
  generalize hn : u.height = n
  induction n using Nat.strong_induction_on generalizing u with
  | h n ih =>
  rw [heq]
  split_ifs with h h1 h2
  · exact (ih _ (by have := (hfst u h).2; omega) _ rfl).trans (hfst u h).1
  · exact (ih _ (by have := (hsnd u h).2; omega) _ rfl).trans (hsnd u h).1
  · exact DyadicNode.Below.refl u
  · exact DyadicNode.Below.refl u

open Classical in
/-- **The paid generic descent**: the two child tests at every level, along the path. -/
private theorem hs_hasProfile_desc {I S : Type} [Fintype X] [Fintype I] [DecidableEq S]
    {read : X → I → S} {a : ℝ} (ha : 0 ≤ a)
    (hnode : ∀ v : DyadicNode D, HasProfile read (fun x => decide (NodeSat A L τ x v))
      (fun _ => 2 * a * Real.sqrt (len v)))
    (fst snd : (u : DyadicNode D) → 0 < u.height → DyadicNode D)
    (hfst : ∀ u h, (fst u h).Below u ∧ (fst u h).height < u.height ∧ 2 * len (fst u h) = len u)
    (hsnd : ∀ u h, (snd u h).Below u ∧ (snd u h).height < u.height ∧ 2 * len (snd u h) = len u)
    (hdisj : ∀ u h (w : DyadicNode D), w.Below (fst u h) → w.Below (snd u h) → False)
    (desc : X → DyadicNode D → DyadicNode D)
    (heq : ∀ x u, desc x u = if h : 0 < u.height then
      if NodeSat A L τ x (fst u h) then desc x (fst u h)
      else if NodeSat A L τ x (snd u h) then desc x (snd u h) else u else u)
    (u : DyadicNode D) :
    HasProfile read (fun x => desc x u) (fun _ => 20 * a * Real.sqrt (len u)) := by
  have hb : ∀ x v, (desc x v).Below v := hs_desc_below (A := A) (L := L) (τ := τ) fst snd
    (fun u h => ⟨(hfst u h).1, (hfst u h).2.1⟩) (fun u h => ⟨(hsnd u h).1, (hsnd u h).2.1⟩)
    desc heq
  generalize hn : u.height = n
  induction n using Nat.strong_induction_on generalizing u with
  | h n ih =>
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
      (fun z : {x // decide (NodeSat A L τ x (fst u h)) = b} => read z.1) (fun z => desc z.1 u)
      (fun _ => 22 * a * Real.sqrt (len (fst u h))) := by
    intro b
    cases b with
    | true =>
      have he : ∀ z : {x // decide (NodeSat A L τ x (fst u h)) = true},
          desc z.1 u = desc z.1 (fst u h) := fun z => by
        rw [heq, dite_eq_left h, ite_eq_left (of_decide_eq_true z.2)]
      refine ((ih₁.comap Subtype.val).ofKer fun z z' => by rw [he z, he z']).mono fun _ => ?_
      have : 0 ≤ a * Real.sqrt (len (fst u h)) := mul_nonneg ha hs0
      linarith
    | false =>
      have hseq := ((hnode (snd u h)).comap
        (Subtype.val : {x // decide (NodeSat A L τ x (fst u h)) = false} → X)).seq
        (g := fun z => desc z.1 u) (d := fun _ => 20 * a * Real.sqrt (len (snd u h)))
        fun b' => by
          cases b' with
          | true =>
            have he : ∀ w : {z : {x // decide (NodeSat A L τ x (fst u h)) = false} //
                decide (NodeSat A L τ z.1 (snd u h)) = true},
                desc w.1.1 u = desc w.1.1 (snd u h) := fun w => by
              rw [heq, dite_eq_left h, ite_eq_right (of_decide_eq_false w.1.2),
                ite_eq_left (of_decide_eq_true w.2)]
            exact (ih₂.comap fun w : {z : {x // decide (NodeSat A L τ x (fst u h)) = false} //
                decide (NodeSat A L τ z.1 (snd u h)) = true} => w.1.1).ofKer fun w w' => by
              rw [he w, he w']
          | false =>
            have he : ∀ w : {z : {x // decide (NodeSat A L τ x (fst u h)) = false} //
                decide (NodeSat A L τ z.1 (snd u h)) = false}, desc w.1.1 u = u := fun w => by
              rw [heq, dite_eq_left h, ite_eq_right (of_decide_eq_false w.1.2),
                ite_eq_right (of_decide_eq_false w.2)]
            exact (HasProfile.const _ _ fun w w' => by rw [he w, he w']).mono fun _ => by
              positivity
      have hdet : ∀ z : {x // decide (NodeSat A L τ x (fst u h)) = false},
          decide (NodeSat A L τ z.1 (snd u h)) = true ↔ (desc z.1 u).Below (snd u h) := by
        intro z
        by_cases h2 : NodeSat A L τ z.1 (snd u h)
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
  have hdet : ∀ x, decide (NodeSat A L τ x (fst u h)) = true ↔ (desc x u).Below (fst u h) := by
    intro x
    by_cases h1 : NodeSat A L τ x (fst u h)
    · rw [heq, dite_eq_left h, ite_eq_left h1]
      exact ⟨fun _ => hb _ _, fun _ => decide_eq_true h1⟩
    · refine ⟨fun h' => absurd (of_decide_eq_true h') h1, fun h' => ?_⟩
      rw [heq, dite_eq_left h, ite_eq_right h1] at h'
      split_ifs at h' with h2
      · exact (hdisj u h _ h' (hb _ _)).elim
      · exact (hnot₁ h').elim
  have hseq := (hnode (fst u h)).seq (g := fun x => desc x u)
    (d := fun _ => 22 * a * Real.sqrt (len (fst u h))) hfib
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
    nlinarith [mul_le_mul_of_nonneg_left hkey ha]

/-- A list search depends only on the list of test answers. -/
private theorem hs_find?_congr {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, l.map p = l.map q → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.find?_cons, h.1, hs_find?_congr h.2]

/-- A hull lies in the tick window `[a, b)` exactly when it lies in the relative window. -/
private theorem hs_window_iff {a b : ℕ} (ha : A.lo ≤ a) (v : DyadicNode D) :
    (a ≤ nlo A v ∧ nhi A v ≤ b) ↔
      v.positions ⊆ DyadicNode.window D (a - A.lo) (b - A.lo) := by
  rw [DyadicNode.positions_subset_window_iff]
  have := v.lo_lt_hi
  unfold nlo nhi
  omega

open Classical in
/-- **The semantic scan**: the descent in the first saturated node of a list of cover nodes,
ordered by a relation, selects the extreme hull of the window. -/
private theorem hs_scan_spec (hL : ∀ w, IsPure (L w)) {x : X} {a b : ℕ} (ha : A.lo ≤ a)
    (l : List (DyadicNode D))
    (hl : ∀ Q, Q ∈ l ↔ Q ∈ DyadicNode.maximalCover (DyadicNode.window D (a - A.lo) (b - A.lo)))
    (R : DyadicNode D → DyadicNode D → Prop)
    (hord : l.Pairwise fun Q Q' => ∀ d v : DyadicNode D, d.Below Q → v.Below Q' → R d v)
    (desc : X → DyadicNode D → DyadicNode D)
    (hdesc : ∀ Q, NodeSat A L τ x Q → IsHull A L τ x (desc x Q) ∧ (desc x Q).Below Q ∧
      ∀ v, IsHull A L τ x v → v.Below Q → R (desc x Q) v) :
    (∀ Q, l.find? (fun Q => decide (NodeSat A L τ x Q)) = some Q →
      desc x Q ∈ hullsIn A L τ x a b ∧ ∀ v ∈ hullsIn (D := D) A L τ x a b, R (desc x Q) v) ∧
    (l.find? (fun Q => decide (NodeSat A L τ x Q)) = none →
      hullsIn (D := D) A L τ x a b = ∅) := by
  have hcov : ∀ v, v ∈ hullsIn (D := D) A L τ x a b →
      ∃ Q' ∈ l, v.Below Q' ∧ NodeSat A L τ x Q' := by
    intro v hv
    obtain ⟨hvh, hva, hvb⟩ := mem_hullsIn.1 hv
    obtain ⟨Q', hQ', hvQ'⟩ :=
      DyadicNode.exists_maximal_above _ v ((hs_window_iff ha v).1 ⟨hva, hvb⟩)
    exact ⟨Q', (hl Q').2 hQ', hvQ', nodeSat_hereditary hL τ x hvQ' hvh.1⟩
  refine ⟨fun Q hQ => ?_, fun hQ => ?_⟩
  · obtain ⟨hsat, as, bs, hsplit, has⟩ := List.find?_eq_some_iff_append.1 hQ
    have hsat' : NodeSat A L τ x Q := of_decide_eq_true hsat
    obtain ⟨h1, h2, h3⟩ := hdesc Q hsat'
    have hQl : Q ∈ l := List.mem_of_find?_eq_some hQ
    have hQW := (DyadicNode.mem_maximalCover.1 ((hl Q).1 hQl)).1
    refine ⟨mem_hullsIn.2 ⟨h1, (hs_window_iff ha _).2 (h2.2.trans hQW)⟩, fun v hv => ?_⟩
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
private theorem hs_hasProfile_scan {I S : Type} [Fintype X] [Fintype I] [DecidableEq S]
    {read : X → I → S} {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hnode : ∀ v : DyadicNode D, HasProfile read (fun x => decide (NodeSat A L τ x v))
      (fun _ => 2 * a * Real.sqrt (len v)))
    (desc : X → DyadicNode D → DyadicNode D)
    (hdesc : ∀ v, HasProfile read (fun x => desc x v) (fun _ => 20 * a * Real.sqrt (len v)))
    (l : List (DyadicNode D)) (hsum : (l.map fun Q => Real.sqrt (len Q)).sum ≤ 8 * B)
    (hlen : ∀ Q ∈ l, Real.sqrt (len Q) ≤ B) :
    HasProfile read (fun x => (l.find? fun Q => decide (NodeSat A L τ x Q)).map (desc x))
      (fun _ => 72 * a * B) := by
  have htests := hasProfile_mapList (read := read) l (fun Q x => decide (NodeSat A L τ x Q))
    (fun Q _ => 2 * a * Real.sqrt (len Q)) fun Q _ => hnode Q
  have hfib : ∀ t : List Bool, HasProfile
      (fun z : {x // (l.map fun Q => decide (NodeSat A L τ x Q)) = t} => read z.1)
      (fun z => (l.find? fun Q => decide (NodeSat A L τ z.1 Q)).map (desc z.1))
      (fun _ => 20 * a * B) := by
    intro t
    rcases isEmpty_or_nonempty {x // (l.map fun Q => decide (NodeSat A L τ x Q)) = t} with
      hZ | hZ
    · exact Partition.hasProfile_of_isEmpty _ _ _
    obtain ⟨z₀⟩ := hZ
    have hfind : ∀ z : {x // (l.map fun Q => decide (NodeSat A L τ x Q)) = t},
        (l.find? fun Q => decide (NodeSat A L τ z.1 Q)) =
          l.find? fun Q => decide (NodeSat A L τ z₀.1 Q) :=
      fun z => hs_find?_congr (z.2.trans z₀.2.symm)
    cases hQ : l.find? fun Q => decide (NodeSat A L τ z₀.1 Q) with
    | none =>
      refine (HasProfile.const _ _ fun z z' => ?_).mono fun _ => by positivity
      simp only [hfind z, hfind z', hQ, Option.map_none]
    | some Q =>
      have he : ∀ z : {x // (l.map fun Q => decide (NodeSat A L τ x Q)) = t},
          (l.find? fun Q => decide (NodeSat A L τ z.1 Q)).map (desc z.1) = some (desc z.1 Q) :=
        fun z => by rw [hfind z, hQ, Option.map_some]
      refine (((hdesc Q).comap Subtype.val).ofKer fun z z' => ?_).mono fun _ => ?_
      · rw [he z, he z', Option.some_inj]
      · exact mul_le_mul_of_nonneg_left (hlen Q (List.mem_of_find?_eq_some hQ)) (by positivity)
  have hseq := htests.seq (g := fun x => (l.find? fun Q => decide (NodeSat A L τ x Q)).map
    (desc x)) (d := fun _ => 20 * a * B) hfib
  refine (hseq.output _ fun x y hxy => (Prod.mk.inj hxy).2).mono fun _ => ?_
  rw [List.sum_map_mul_left]
  have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * a)
  nlinarith

/-- The cover nodes of a window have total square-root length at most `8 √(b - a)`. -/
private theorem hs_cover_sum {o a b : ℕ} (ha : o ≤ a) (hab : a ≤ b) (hb : b ≤ o + 2 ^ D) :
    ((DyadicNode.orderedCover D (a - o) (b - o)).map fun Q => Real.sqrt (len Q)).sum ≤
      8 * Real.sqrt ((b - a : ℕ) : ℝ) := by
  classical
  rw [← List.sum_toFinset _ (DyadicNode.orderedCover_nodup _ _ _),
    DyadicNode.orderedCover_toFinset]
  have h := DyadicNode.maximalCover_sum_sqrt_length_le (L := D) (a - o) (b - o) (by omega)
  rw [show b - o - (a - o) = b - a by omega] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun Q _ => ?_) h
  rw [DyadicNode.card_positions]
  rfl

/-- Every cover node of a window is at most as long as the window. -/
private theorem hs_cover_len {o a b : ℕ} (ha : o ≤ a) (hab : a ≤ b) (hb : b ≤ o + 2 ^ D)
    {Q : DyadicNode D} (hQ : Q ∈ DyadicNode.orderedCover D (a - o) (b - o)) :
    Real.sqrt (len Q) ≤ Real.sqrt ((b - a : ℕ) : ℝ) := by
  apply Real.sqrt_le_sqrt
  have h := Finset.card_le_card
    (DyadicNode.mem_maximalCover.1 ((DyadicNode.mem_orderedCover _ _ Q).1 hQ)).1
  rw [DyadicNode.card_positions, DyadicNode.card_window _ _ (by omega)] at h
  exact_mod_cast (show len Q ≤ b - a by unfold len; omega)

end Generic

section Cost

variable {k D : ℕ} {X P I S : Type} [Fintype X] [DecidableEq P] [Fintype I] [DecidableEq S]
  {A : Partition X P} {read : X → I → S} {c K C : ℝ} {L : ℕ × ℕ × P → TMat (k + 4)}

/-- **The paid descent**: at most `20 accConst C (1 + K) c √|Q|` at every input. -/
theorem hasProfile_descend (hP : PureBound (k + 3) C) (hC : 0 ≤ C) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hS : A.HasStrongInterface read c K) (hL : ∀ w, IsPure (L w)) (τ : ℝ) (u : DyadicNode D) :
    HasProfile read (fun x => descend A L τ x u)
      (fun _ => 20 * accConst C * (1 + K) * c * Real.sqrt (len u)) := by
  classical
  have ha : 0 ≤ accConst C * (1 + K) * c :=
    mul_nonneg (mul_nonneg (accConst_nonneg hC) (by linarith)) hc
  refine (hs_hasProfile_desc (A := A) (L := L) (τ := τ) ha
    (fun v => (hasProfile_nodeSat hP hC hc hK hS hL τ v).mono fun _ => le_of_eq (by ring))
    (fun u h => u.left h) (fun u h => u.right h)
    (fun u h => ⟨u.left_below h, by change u.height - 1 < u.height; omega, (len_child u h).1⟩)
    (fun u h => ⟨u.right_below h, by change u.height - 1 < u.height; omega, (len_child u h).2⟩)
    (fun u h w hl hr => ?_) (descend A L τ) (fun x u => descend.eq_1 A L τ x u) u).mono
    fun _ => le_of_eq (by ring)
  have a1 := nlo_le_of_below (A := A) hl
  have a2 := nlo_le_of_below (A := A) hr
  have a3 := nhi_left (A := A) u h
  have a4 := nlo_lt_nhi (A := A) w
  omega

theorem hasProfile_descendR (hP : PureBound (k + 3) C) (hC : 0 ≤ C) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hS : A.HasStrongInterface read c K) (hL : ∀ w, IsPure (L w)) (τ : ℝ) (u : DyadicNode D) :
    HasProfile read (fun x => descendR A L τ x u)
      (fun _ => 20 * accConst C * (1 + K) * c * Real.sqrt (len u)) := by
  classical
  have ha : 0 ≤ accConst C * (1 + K) * c :=
    mul_nonneg (mul_nonneg (accConst_nonneg hC) (by linarith)) hc
  refine (hs_hasProfile_desc (A := A) (L := L) (τ := τ) ha
    (fun v => (hasProfile_nodeSat hP hC hc hK hS hL τ v).mono fun _ => le_of_eq (by ring))
    (fun u h => u.right h) (fun u h => u.left h)
    (fun u h => ⟨u.right_below h, by change u.height - 1 < u.height; omega, (len_child u h).2⟩)
    (fun u h => ⟨u.left_below h, by change u.height - 1 < u.height; omega, (len_child u h).1⟩)
    (fun u h w hr hl => ?_) (descendR A L τ) (fun x u => descendR.eq_1 A L τ x u) u).mono
    fun _ => le_of_eq (by ring)
  have a1 := nlo_le_of_below (A := A) hl
  have a2 := nlo_le_of_below (A := A) hr
  have a3 := nhi_left (A := A) u h
  have a4 := nlo_lt_nhi (A := A) w
  omega

/-- **The first hull in a public window** (`hid:hull-scan`). -/
theorem hasProfile_firstHull (hP : PureBound (k + 3) C) (hC : 0 ≤ C) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hS : A.HasStrongInterface read c K) (hL : ∀ w, IsPure (L w)) (τ : ℝ) {a b : ℕ}
    (ha : A.lo ≤ a) (hab : a ≤ b) (hb : b ≤ A.lo + 2 ^ D) :
    HasProfile read (fun x => firstHull (D := D) A L τ x a b)
      (fun _ => 80 * accConst C * (1 + K) * c * Real.sqrt ((b - a : ℕ) : ℝ)) := by
  classical
  have ha' : 0 ≤ accConst C * (1 + K) * c :=
    mul_nonneg (mul_nonneg (accConst_nonneg hC) (by linarith)) hc
  have hfun : ∀ x, firstHull (D := D) A L τ x a b =
      ((DyadicNode.orderedCover D (a - A.lo) (b - A.lo)).find?
        fun Q => decide (NodeSat A L τ x Q)).map (descend A L τ x) := by
    intro x
    obtain ⟨hsome, hnone⟩ := hs_scan_spec (x := x) hL ha _
      (fun Q => DyadicNode.mem_orderedCover _ _ Q) (fun d v => nlo A d ≤ nlo A v)
      ((DyadicNode.orderedCover_pairwise D _ _).imp fun {Q Q'} hQQ' d v hd hv => by
        have a1 := nlo_le_of_below (A := A) hd
        have a2 := nlo_le_of_below (A := A) hv
        have a3 := nlo_lt_nhi (A := A) d
        have e1 : nhi A Q = A.lo + Q.hi := rfl
        have e2 : nlo A Q' = A.lo + Q'.lo := rfl
        omega)
      (descend A L τ) fun Q hQ => descend_spec hL hQ
    cases hQ : (DyadicNode.orderedCover D (a - A.lo) (b - A.lo)).find?
        fun Q => decide (NodeSat A L τ x Q) with
    | none => rw [Option.map_none, firstHull_eq_none_iff]; exact hnone hQ
    | some Q => rw [Option.map_some, firstHull_eq_some_iff]; exact hsome Q hQ
  have hscan := hs_hasProfile_scan (A := A) (L := L) (τ := τ) (read := read) ha'
    (Real.sqrt_nonneg ((b - a : ℕ) : ℝ))
    (fun v => (hasProfile_nodeSat hP hC hc hK hS hL τ v).mono fun _ => le_of_eq (by ring))
    (descend A L τ)
    (fun v => (hasProfile_descend hP hC hc hK hS hL τ v).mono fun _ => le_of_eq (by ring))
    _ (hs_cover_sum ha hab hb) fun Q hQ => hs_cover_len ha hab hb hQ
  rw [show (fun x => firstHull (D := D) A L τ x a b) = _ from funext hfun]
  refine hscan.mono fun _ => ?_
  have : 0 ≤ accConst C * (1 + K) * c * Real.sqrt ((b - a : ℕ) : ℝ) :=
    mul_nonneg ha' (Real.sqrt_nonneg _)
  linarith

/-- **The last hull in a public window** (`hid:hull-scan`). -/
theorem hasProfile_lastHull (hP : PureBound (k + 3) C) (hC : 0 ≤ C) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hS : A.HasStrongInterface read c K) (hL : ∀ w, IsPure (L w)) (τ : ℝ) {a b : ℕ}
    (ha : A.lo ≤ a) (hab : a ≤ b) (hb : b ≤ A.lo + 2 ^ D) :
    HasProfile read (fun x => lastHull (D := D) A L τ x a b)
      (fun _ => 80 * accConst C * (1 + K) * c * Real.sqrt ((b - a : ℕ) : ℝ)) := by
  classical
  have ha' : 0 ≤ accConst C * (1 + K) * c :=
    mul_nonneg (mul_nonneg (accConst_nonneg hC) (by linarith)) hc
  have hfun : ∀ x, lastHull (D := D) A L τ x a b =
      ((DyadicNode.orderedCover D (a - A.lo) (b - A.lo)).reverse.find?
        fun Q => decide (NodeSat A L τ x Q)).map (descendR A L τ x) := by
    intro x
    obtain ⟨hsome, hnone⟩ := hs_scan_spec (x := x) hL ha _
      (fun Q => List.mem_reverse.trans (DyadicNode.mem_orderedCover _ _ Q))
      (fun d v => nlo A v ≤ nlo A d)
      (List.pairwise_reverse.2 ((DyadicNode.orderedCover_pairwise D _ _).imp
        fun {Q Q'} hQQ' d v hd hv => by
          have a1 := nlo_le_of_below (A := A) hd
          have a2 := nlo_le_of_below (A := A) hv
          have a3 := nlo_lt_nhi (A := A) v
          have e1 : nhi A Q = A.lo + Q.hi := rfl
          have e2 : nlo A Q' = A.lo + Q'.lo := rfl
          omega))
      (descendR A L τ) fun Q hQ => descendR_spec hL hQ
    cases hQ : (DyadicNode.orderedCover D (a - A.lo) (b - A.lo)).reverse.find?
        fun Q => decide (NodeSat A L τ x Q) with
    | none => rw [Option.map_none, lastHull_eq_none_iff]; exact hnone hQ
    | some Q => rw [Option.map_some, lastHull_eq_some_iff]; exact hsome Q hQ
  have hsum := hs_cover_sum (D := D) ha hab hb
  rw [← List.sum_reverse, ← List.map_reverse] at hsum
  have hscan := hs_hasProfile_scan (A := A) (L := L) (τ := τ) (read := read) ha'
    (Real.sqrt_nonneg ((b - a : ℕ) : ℝ))
    (fun v => (hasProfile_nodeSat hP hC hc hK hS hL τ v).mono fun _ => le_of_eq (by ring))
    (descendR A L τ)
    (fun v => (hasProfile_descendR hP hC hc hK hS hL τ v).mono fun _ => le_of_eq (by ring))
    _ hsum fun Q hQ => hs_cover_len ha hab hb (List.mem_reverse.1 hQ)
  rw [show (fun x => lastHull (D := D) A L τ x a b) = _ from funext hfun]
  refine hscan.mono fun _ => ?_
  have : 0 ≤ accConst C * (1 + K) * c * Real.sqrt ((b - a : ℕ) : ℝ) :=
    mul_nonneg ha' (Real.sqrt_nonneg _)
  linarith

end Cost

end MonoidProduct.HiddenAtoms.Unitriangular
