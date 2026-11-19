/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.DenseHost
import MonoidProduct.Jones.BaseFinder

/-!
# Event geometry of the capped eligible finder

`square-root-products-and-optimization.tex`, proof of `jf:eligible-finder`.  The finder works on
sub-hosts `[lo, hi]` of a word of `N` letters whose public base is the thinned dense base in
`[lo, hi)` (`pieceBase`, a base of scale `B`), with an eligible set `E` of starts.  Answers are
position pairs `(start, finish)` of hulls (`sourcePairs`); the canonical first or last eligible
event is `extremePair`, and the eligible events crossing a cut are `crossingPairs`.

* `extremePair_split_first`, `extremePair_split_last`: bisection at a cut `m`.  For the first
  eligible event: if some eligible event lies wholly in `[lo, m]`, the first one of the left half;
  otherwise the first crossing one; otherwise the first one of `[m + 1, hi]`.  For the last: the
  mirror image.  (Events are strictly ordered by start and by end.)
* `crossing_zero`, `crossing_succ`: a level-`0` event never crosses a cut.  A crossing eligible
  level-`(q+1)` event is the hull of a consecutive level-`q` pair whose first member crosses the
  cut or is the last eligible level-`q` event wholly left of it; so the crossing level-`(q+1)`
  events are the events starting at these candidate starts that cross the cut.
* `sourcePairs_eq_biUnion`: the eligible events of a host are the events at its eligible starts
  (`eventAtPair`: the level-`q` event starting at `a`, unique if it exists).
* `extremePair_zero`: at level `0` the events are the hook letters, and the first or last eligible
  one is the first-or-last eligible active search of `BaseFinder`.
* Volumes (`jg:outgoing`): `U_q ≤ U_{q+1}`; restriction to a sub-host with fewer eligible starts
  does not increase `U_q`; an eligible event at a level `q ≥ 1` is no longer than `U_q`.
* Spacing of the thinned dense base: a window of length `ℓ` holds at most `ℓ / B + 2` of its
  addresses (`pieceBase_card_le`, `base_window_card_le`), and at most `q` level-`q` events cross a
  cut (`crossingPairs_card_le`).
-/

set_option linter.unusedSectionVars false

namespace MonoidProduct.Jones.EligibleFinding

open Finset MonoidProduct.FixedHeight.CarrierThinning
open Continuation SourceDetector DenseHost
open scoped BigOperators

variable {k N : ℕ}

/-- The public base of the sub-host `[lo, hi]`: the thinned dense base in `[lo, hi)`. -/
noncomputable def pieceBase {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ) :
    Finset ℕ :=
  (denseThin N hB σ).base.filter fun z => lo ≤ z ∧ z < hi

/-- The sub-host `[lo, hi]` of the thinned dense host, with eligible starts `E`. -/
noncomputable def subHost {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ)
    (E : Finset ℕ) : Node where
  lo := lo
  hi := hi
  base := pieceBase hB σ lo hi
  eligible := E
  depth := fun _ => 0

/-- The host `[lo, hi]` with the single eligible start `a`. -/
def pointHost (lo hi a : ℕ) : Node where
  lo := lo
  hi := hi
  base := {a}
  eligible := {a}
  depth := fun _ => 0

/-- The eligible starts in `[lo, m]` (left half of a cut at `m`). -/
def leftElig (E : Finset ℕ) (lo m : ℕ) : Finset ℕ := E.filter fun z => lo ≤ z ∧ z ≤ m

/-- The eligible starts in `[m + 1, hi]` (right half of a cut at `m`). -/
def rightElig (E : Finset ℕ) (m hi : ℕ) : Finset ℕ := E.filter fun z => m + 1 ≤ z ∧ z ≤ hi

/-- The eligible sources of a host, as position pairs `(start, finish)`. -/
noncomputable def sourcePairs (w : Fin N → Option (Fin (k + 1))) (q : ℕ) (x : Node) :
    Finset (Fin N × Fin N) := by
  classical
  exact univ.filter fun p => (⟨p.1.val, p.2.val⟩ : Hull) ∈ x.sources w q

/-- The pair with the least (or, for `last`, the largest) start. -/
noncomputable def pick (last : Bool) (s : Finset (Fin N × Fin N)) : Option (Fin N × Fin N) :=
  if h : s.Nonempty then
    some (if last then (s.exists_max_image (fun p => p.1) h).choose
      else (s.exists_min_image (fun p => p.1) h).choose)
  else none

/-- The canonical first (or last) eligible source of a host, as a pair. -/
noncomputable def extremePair (last : Bool) (w : Fin N → Option (Fin (k + 1))) (q : ℕ)
    (x : Node) : Option (Fin N × Fin N) :=
  pick last (sourcePairs w q x)

/-- The eligible sources crossing the cut `m`: `start ≤ m < finish`. -/
noncomputable def crossingPairs (w : Fin N → Option (Fin (k + 1))) (q : ℕ) (x : Node) (m : ℕ) :
    Finset (Fin N × Fin N) :=
  (sourcePairs w q x).filter fun p => p.1.val ≤ m ∧ m < p.2.val

/-- The level-`q` event of `[lo, hi]` starting at `a`, if any. -/
noncomputable def eventAtPair (w : Fin N → Option (Fin (k + 1))) (q lo hi a : ℕ) :
    Option (Fin N × Fin N) :=
  extremePair false w q (pointHost lo hi a)

/-! ### The thinned dense base -/

/-- The whole thinned dense host is the sub-host `[0, N - 1]` with all of its base eligible. -/
theorem subHost_top {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) :
    subHost hB σ 0 (N - 1) (denseThin N hB σ).base = denseThin N hB σ := by
  have hsub : selectedCarrier (denseBase N) hB σ ⊆ range (N - 1) := selectedCarrier_subset _ hB σ
  have hbase : pieceBase hB σ 0 (N - 1) = selectedCarrier (denseBase N) hB σ :=
    filter_true_of_mem fun z hz => ⟨Nat.zero_le z, mem_range.mp (hsub hz)⟩
  have helig : denseBase N ∩ selectedCarrier (denseBase N) hB σ =
      selectedCarrier (denseBase N) hB σ := inter_eq_right.mpr hsub
  change (⟨0, N - 1, pieceBase hB σ 0 (N - 1), selectedCarrier (denseBase N) hB σ,
      fun _ => 0⟩ : Node) =
    ⟨0, N - 1, selectedCarrier (denseBase N) hB σ,
      denseBase N ∩ selectedCarrier (denseBase N) hB σ, fun _ => 0⟩
  rw [hbase, helig]

/-- The base of a sub-host lies in the thinned base. -/
theorem pieceBase_subset {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ) :
    pieceBase hB σ lo hi ⊆ (denseThin N hB σ).base :=
  filter_subset _ _

/-- In the dense base `[0, N - 1)` the public rank of an address is the address itself. -/
private theorem rank_dense {i : ℕ} (hi : i ∈ denseBase N) : rank (denseBase N) i = i := by
  have hc : (denseBase N).card = N - 1 := card_range _
  have hf : ∀ x : Fin (denseBase N).card, (x : ℕ) ∈ denseBase N := fun x => by
    have hx := x.isLt
    exact mem_range.mpr (by omega)
  have hu := orderEmbOfFin_unique (s := denseBase N) rfl hf Fin.val_strictMono
  unfold rank
  rw [dite_eq_left hi]
  have h1 := congrArg Subtype.val (((denseBase N).orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
  rw [coe_orderIsoOfFin_apply, ← hu] at h1
  exact h1

/-- At most one selected address of the dense base in each block `{z | z / B = j}`, so a window
`[lo, hi]` holds at most `(hi - lo) / B + 2` of them. -/
private theorem selected_card_window_le {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (S : Finset ℕ) (hS : S ⊆ selectedCarrier (denseBase N) hB σ) {lo hi : ℕ}
    (hw : ∀ z ∈ S, lo ≤ z ∧ z ≤ hi) : S.card ≤ (hi - lo) / B + 2 := by
  have hinj : Set.InjOn (fun z => z / B) (S : Set ℕ) := by
    intro i hi' j hj' hij
    have hiP := selectedCarrier_subset _ hB σ (hS hi')
    have hjP := selectedCarrier_subset _ hB σ (hS hj')
    refine selected_group_injective (hS hi') (hS hj') (Fin.ext ?_)
    change rank (denseBase N) i / B = rank (denseBase N) j / B
    rw [rank_dense hiP, rank_dense hjP]
    exact hij
  have h0 := Nat.zero_le ((hi - lo) / B)
  have hkey : hi / B ≤ (hi - lo) / B + lo / B + 1 := by
    rcases le_or_gt lo hi with h | h
    · have hadd := Nat.add_div (a := hi - lo) (b := lo) hB
      rw [Nat.sub_add_cancel h] at hadd
      rw [hadd]
      split_ifs <;> omega
    · have := Nat.div_le_div_right (c := B) h.le
      omega
  calc S.card = (S.image fun z => z / B).card := (card_image_of_injOn hinj).symm
    _ ≤ (Icc (lo / B) (hi / B)).card := card_le_card fun y hy => by
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
        obtain ⟨h1, h2⟩ := hw z hz
        exact mem_Icc.mpr ⟨Nat.div_le_div_right h1, Nat.div_le_div_right h2⟩
    _ = hi / B + 1 - lo / B := Nat.card_Icc _ _
    _ ≤ (hi - lo) / B + 2 := by omega

/-- Spacing: the thinned base has at most `(hi - lo) / B + 2` addresses in `[lo, hi)`. -/
theorem pieceBase_card_le {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ) :
    (pieceBase hB σ lo hi).card ≤ (hi - lo) / B + 2 := by
  exact selected_card_window_le hB σ _ (filter_subset _ _) fun _ hz =>
    ⟨(mem_filter.mp hz).2.1, (mem_filter.mp hz).2.2.le⟩

/-- Spacing: the thinned base has at most `(hi + 1 - lo) / B + 2` addresses in `[lo, hi]`. -/
theorem base_window_card_le {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ) :
    ((denseThin N hB σ).base.filter fun z => lo ≤ z ∧ z ≤ hi).card ≤ (hi + 1 - lo) / B + 2 := by
  refine (selected_card_window_le hB σ _ (filter_subset _ _) fun _ hz =>
    (mem_filter.mp hz).2).trans ?_
  have := Nat.div_le_div_right (c := B) (show hi - lo ≤ hi + 1 - lo by omega)
  omega

/-! ### Pairs and the canonical answers -/

/-- `pick` returns a member with an extreme first coordinate. -/
theorem pick_eq_some (last : Bool) (s : Finset (Fin N × Fin N))
    (hinj : ∀ p ∈ s, ∀ p' ∈ s, p.1 = p'.1 → p = p') (p : Fin N × Fin N) :
    pick last s = some p ↔
      p ∈ s ∧ ∀ p' ∈ s, (if last then p'.1 ≤ p.1 else p.1 ≤ p'.1) := by
  unfold pick
  by_cases h : s.Nonempty
  · cases last with
    | false =>
      obtain ⟨hc, hmin⟩ := (s.exists_min_image (fun p => p.1) h).choose_spec
      simp only [h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨hc, hmin⟩
      · rintro ⟨hp, hpmin⟩
        exact hinj _ hc p hp (le_antisymm (hmin p hp) (hpmin _ hc))
    | true =>
      obtain ⟨hc, hmax⟩ := (s.exists_max_image (fun p => p.1) h).choose_spec
      simp only [h, ↓reduceDIte, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨hc, hmax⟩
      · rintro ⟨hp, hpmax⟩
        exact hinj _ hc p hp (le_antisymm (hpmax _ hc) (hmax p hp))
  · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff, not_and]
    exact fun hp => absurd ⟨p, hp⟩ h

/-- `pick` fails exactly on the empty set. -/
theorem pick_eq_none (last : Bool) (s : Finset (Fin N × Fin N)) :
    pick last s = none ↔ s = ∅ := by
  unfold pick
  by_cases h : s.Nonempty
  · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff]
    exact h.ne_empty
  · simp only [h, ↓reduceDIte, true_iff]
    exact not_nonempty_iff_eq_empty.mp h

/-- `pick` on a set agrees with `pick` on a nonempty subset dominating the rest. -/
private theorem pick_eq_of_subset (last : Bool) {s t : Finset (Fin N × Fin N)}
    (hinj : ∀ p ∈ s, ∀ p' ∈ s, p.1 = p'.1 → p = p') (hts : t ⊆ s) (ht : t.Nonempty)
    (hdom : ∀ p ∈ t, ∀ p' ∈ s, p' ∉ t → (if last then p'.1 ≤ p.1 else p.1 ≤ p'.1)) :
    pick last s = pick last t := by
  have hinj' : ∀ p ∈ t, ∀ p' ∈ t, p.1 = p'.1 → p = p' :=
    fun p hp p' hp' => hinj p (hts hp) p' (hts hp')
  obtain ⟨p, hp⟩ : ∃ p, pick last t = some p := by
    cases h : pick last t with
    | none => exact absurd ((pick_eq_none last t).mp h) ht.ne_empty
    | some p => exact ⟨p, rfl⟩
  rw [hp]
  obtain ⟨hpt, hext⟩ := (pick_eq_some last t hinj' p).mp hp
  refine (pick_eq_some last s hinj p).mpr ⟨hts hpt, fun p' hp' => ?_⟩
  by_cases h' : p' ∈ t
  · exact hext p' h'
  · exact hdom p hpt p' hp' h'

/-- Events are valid hulls. -/
private theorem jonesEvents_valid' (w : Fin N → Option (Fin (k + 1))) (q : ℕ) :
    ∀ e ∈ jonesEvents w q, e.start ≤ e.finish := by
  rw [jonesEvents_eq_level]
  exact EventHierarchy.level_valid _ _ q

/-- Positive-level interval events have at least two letters. -/
private theorem intervalEvents_start_lt' {q : ℕ} (hq : 1 ≤ q) (w : Fin N → Option (Fin (k + 1)))
    (A B : ℕ) {e : Hull} (he : e ∈ intervalEvents w q A B) : e.start < e.finish := by
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
  rw [intervalEvents_succ] at he
  obtain ⟨e', f', hef, -, rfl⟩ := EventHierarchy.mem_next.mp he
  exact hef.2.2.1.trans_le (intervalEvents_valid w s A B f' hef.2.1)

/-- Membership in the source pairs. -/
private theorem mem_sourcePairs (w : Fin N → Option (Fin (k + 1))) (q : ℕ) (x : Node)
    (p : Fin N × Fin N) :
    p ∈ sourcePairs w q x ↔ (⟨p.1.val, p.2.val⟩ : Hull) ∈ x.sources w q := by
  simp [sourcePairs]

/-- Membership in the source pairs of a sub-host. -/
private theorem mem_sourcePairs_subHost {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (w : Fin N → Option (Fin (k + 1))) (q lo hi : ℕ) (E : Finset ℕ) (p : Fin N × Fin N) :
    p ∈ sourcePairs w q (subHost hB σ lo hi E) ↔
      (⟨p.1.val, p.2.val⟩ : Hull) ∈ jonesEvents w q ∧ lo ≤ p.1.val ∧ p.2.val ≤ hi ∧
        p.1.val ∈ E := by
  rw [mem_sourcePairs]
  simp only [Node.sources, subHost]
  simp only [eligibleSources, intervalEvents, Volumes.window, mem_filter, and_assoc]

/-- A source inside the word as a source pair. -/
private theorem pair_mem_sourcePairs {w : Fin N → Option (Fin (k + 1))} {q : ℕ} {x : Node}
    {e : Hull} (he : e ∈ x.sources w q) (h1 : e.start < N) (h2 : e.finish < N) :
    ((⟨e.start, h1⟩, ⟨e.finish, h2⟩) : Fin N × Fin N) ∈ sourcePairs w q x :=
  (mem_sourcePairs w q x _).mpr he

/-- The hull of a source pair is an event. -/
private theorem sourcePairs_jones {w : Fin N → Option (Fin (k + 1))} {q : ℕ} {x : Node}
    {p : Fin N × Fin N} (hp : p ∈ sourcePairs w q x) :
    (⟨p.1.val, p.2.val⟩ : Hull) ∈ jonesEvents w q :=
  Volumes.window_subset _ _ _ (mem_filter.mp ((mem_sourcePairs w q x p).mp hp)).1

/-- Source pairs are ordered by start and by end alike. -/
private theorem sourcePairs_lt {w : Fin N → Option (Fin (k + 1))} {q : ℕ} {x : Node}
    {p p' : Fin N × Fin N} (hp : p ∈ sourcePairs w q x) (hp' : p' ∈ sourcePairs w q x)
    (h : p.1.val < p'.1.val) : p.2.val < p'.2.val :=
  (jonesEvents_strictlyOrdered w q).2 _ (sourcePairs_jones hp) _ (sourcePairs_jones hp') h

/-- Distinct sources have distinct starts. -/
theorem sourcePairs_inj (w : Fin N → Option (Fin (k + 1))) (q : ℕ) (x : Node) :
    ∀ p ∈ sourcePairs w q x, ∀ p' ∈ sourcePairs w q x, p.1 = p'.1 → p = p' := by
  intro p hp p' hp' h
  have he := sources_start_inj w q x _ ((mem_sourcePairs w q x p).mp hp) _
    ((mem_sourcePairs w q x p').mp hp') (congrArg Fin.val h)
  simp only [Hull.mk.injEq] at he
  exact Prod.ext h (Fin.ext he.2)

/-- A host inside the word has as many source pairs as sources. -/
theorem sourcePairs_nonempty_iff (w : Fin N → Option (Fin (k + 1))) (q : ℕ) (x : Node)
    (hx : x.hi < N) : (sourcePairs w q x).Nonempty ↔ 0 < sourceCount q x w := by
  rw [sourceCount, card_pos]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨_, (mem_sourcePairs w q x p).mp hp⟩
  · rintro ⟨e, he⟩
    have heI := (mem_filter.mp he).1
    have hv := intervalEvents_valid w q x.lo x.hi e heI
    have hw := (within_intervalEvents w q x.lo x.hi e heI).2
    exact ⟨_, pair_mem_sourcePairs he (by omega) (by omega)⟩

/-- The first pair of `DenseHost` is the canonical first answer, for a host inside the word. -/
theorem firstPair_eq_extremePair (w : Fin N → Option (Fin (k + 1))) (q : ℕ) (x : Node)
    (hx : x.hi < N) : firstPair w q x = extremePair false w q x := by
  unfold firstPair extremePair
  cases hf : firstSource w q x with
  | none =>
    have hne : ¬ (x.sources w q).Nonempty := by
      intro h
      unfold firstSource at hf
      rw [dite_eq_left h] at hf
      exact absurd hf (Option.some_ne_none _)
    rw [Option.bind_none]
    refine ((pick_eq_none false _).mpr (eq_empty_iff_forall_notMem.mpr fun p hp => ?_)).symm
    exact hne ⟨_, (mem_sourcePairs w q x p).mp hp⟩
  | some e =>
    obtain ⟨he, hmin⟩ := (firstSource_eq_some_iff w q x e).mp hf
    have heI := (mem_filter.mp he).1
    have hv := intervalEvents_valid w q x.lo x.hi e heI
    have hw := (within_intervalEvents w q x.lo x.hi e heI).2
    have h1 : e.start < N := by omega
    have h2 : e.finish < N := by omega
    have hp : hullPair N e = some (⟨e.start, h1⟩, ⟨e.finish, h2⟩) := by
      unfold hullPair
      rw [dite_eq_left ⟨h1, h2⟩]
    rw [Option.bind_some, hp]
    refine ((pick_eq_some false _ (sourcePairs_inj w q x) _).mpr
      ⟨pair_mem_sourcePairs he h1 h2, fun p' hp' => ?_⟩).symm
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Fin.le_def.mpr (hmin _ ((mem_sourcePairs w q x p').mp hp'))

/-- At a level `q ≥ 1` only the starts below `hi` matter (no event starts at its last letter);
the base of a sub-host plays no role in its sources. -/
theorem sources_filter_lt {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (w : Fin N → Option (Fin (k + 1))) {q : ℕ} (hq : 1 ≤ q) (lo hi : ℕ) (E : Finset ℕ) :
    (subHost hB σ lo hi (E.filter fun z => z < hi)).sources w q =
      (subHost hB σ lo hi E).sources w q := by
  ext e
  simp only [Node.sources, subHost]
  simp only [eligibleSources, mem_filter]
  constructor
  · rintro ⟨he, hE, -⟩
    exact ⟨he, hE⟩
  · rintro ⟨he, hE⟩
    refine ⟨he, hE, ?_⟩
    have h1 := intervalEvents_start_lt' hq w lo hi he
    have h2 := (within_intervalEvents w q lo hi e he).2
    omega

/-! ### Bisection -/

/-- The sources of the left half `[lo, m]` are the sources of `[lo, hi]` ending by `m`. -/
private theorem mem_left {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (w : Fin N → Option (Fin (k + 1))) (q : ℕ) {lo m hi : ℕ} (hmh : m ≤ hi) (E : Finset ℕ)
    (p : Fin N × Fin N) :
    p ∈ sourcePairs w q (subHost hB σ lo m (leftElig E lo m)) ↔
      p ∈ sourcePairs w q (subHost hB σ lo hi E) ∧ p.2.val ≤ m := by
  rw [mem_sourcePairs_subHost, mem_sourcePairs_subHost]
  simp only [leftElig, mem_filter]
  constructor
  · rintro ⟨hj, h1, h2, hE, -, -⟩
    exact ⟨⟨hj, h1, h2.trans hmh, hE⟩, h2⟩
  · rintro ⟨⟨hj, h1, -, hE⟩, h2⟩
    have hv : p.1.val ≤ p.2.val := jonesEvents_valid' w q _ hj
    exact ⟨hj, h1, h2, hE, h1, hv.trans h2⟩

/-- The sources of the right half `[m + 1, hi]` are the sources of `[lo, hi]` starting after
`m`. -/
private theorem mem_right {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (w : Fin N → Option (Fin (k + 1))) (q : ℕ) {lo m hi : ℕ} (hlm : lo ≤ m) (E : Finset ℕ)
    (p : Fin N × Fin N) :
    p ∈ sourcePairs w q (subHost hB σ (m + 1) hi (rightElig E m hi)) ↔
      p ∈ sourcePairs w q (subHost hB σ lo hi E) ∧ m + 1 ≤ p.1.val := by
  rw [mem_sourcePairs_subHost, mem_sourcePairs_subHost]
  simp only [rightElig, mem_filter]
  constructor
  · rintro ⟨hj, h1, h2, hE, -, -⟩
    exact ⟨⟨hj, by omega, h2, hE⟩, h1⟩
  · rintro ⟨⟨hj, -, h2, hE⟩, h1⟩
    have hv : p.1.val ≤ p.2.val := jonesEvents_valid' w q _ hj
    exact ⟨hj, h1, h2, hE, h1, hv.trans h2⟩

/-- **Bisection for the first eligible event.** -/
theorem extremePair_split_first {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (w : Fin N → Option (Fin (k + 1))) (q : ℕ) {lo m hi : ℕ} (hlm : lo ≤ m) (hmh : m < hi)
    (hhi : hi < N) (E : Finset ℕ) :
    extremePair false w q (subHost hB σ lo hi E) =
      if (sourcePairs w q (subHost hB σ lo m (leftElig E lo m))).Nonempty then
        extremePair false w q (subHost hB σ lo m (leftElig E lo m))
      else if (crossingPairs w q (subHost hB σ lo hi E) m).Nonempty then
        pick false (crossingPairs w q (subHost hB σ lo hi E) m)
      else extremePair false w q (subHost hB σ (m + 1) hi (rightElig E m hi)) := by
  have _ := hhi  -- `hi < N` is not needed: the three parts split the pairs of any host
  have hinj := sourcePairs_inj w q (subHost hB σ lo hi E)
  have hL := mem_left hB σ w q (lo := lo) hmh.le E
  have hR := mem_right hB σ w q (hi := hi) hlm E
  unfold extremePair
  split_ifs with hLne hCne
  · refine pick_eq_of_subset false hinj (fun p hp => ((hL p).mp hp).1) hLne ?_
    intro p hp p' hp' hnot
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hpS, hp2⟩ := (hL p).mp hp
    have hp'2 : m < p'.2.val := by
      by_contra hc
      exact hnot ((hL p').mpr ⟨hp', by omega⟩)
    refine Fin.le_def.mpr (le_of_not_gt fun hlt => ?_)
    have := sourcePairs_lt hp' hpS hlt
    omega
  · refine pick_eq_of_subset false hinj (filter_subset _ _) hCne ?_
    intro p hp p' hp' hnot
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hp1 := (mem_filter.mp hp).2.1
    have hp'2 : m < p'.2.val := by
      by_contra hc
      exact hLne ⟨p', (hL p').mpr ⟨hp', by omega⟩⟩
    have hp'1 : m < p'.1.val := by
      by_contra hc
      exact hnot (mem_filter.mpr ⟨hp', by omega, hp'2⟩)
    exact Fin.le_def.mpr (by omega)
  · congr 1
    ext p
    rw [hR p]
    refine ⟨fun hp => ⟨hp, ?_⟩, fun h => h.1⟩
    have hp2 : m < p.2.val := by
      by_contra hc
      exact hLne ⟨p, (hL p).mpr ⟨hp, by omega⟩⟩
    by_contra hc
    exact hCne ⟨p, mem_filter.mpr ⟨hp, by omega, hp2⟩⟩

/-- **Bisection for the last eligible event.** -/
theorem extremePair_split_last {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (w : Fin N → Option (Fin (k + 1))) (q : ℕ) {lo m hi : ℕ} (hlm : lo ≤ m) (hmh : m < hi)
    (hhi : hi < N) (E : Finset ℕ) :
    extremePair true w q (subHost hB σ lo hi E) =
      if (sourcePairs w q (subHost hB σ (m + 1) hi (rightElig E m hi))).Nonempty then
        extremePair true w q (subHost hB σ (m + 1) hi (rightElig E m hi))
      else if (crossingPairs w q (subHost hB σ lo hi E) m).Nonempty then
        pick true (crossingPairs w q (subHost hB σ lo hi E) m)
      else extremePair true w q (subHost hB σ lo m (leftElig E lo m)) := by
  have _ := hhi  -- `hi < N` is not needed: the three parts split the pairs of any host
  have hinj := sourcePairs_inj w q (subHost hB σ lo hi E)
  have hL := mem_left hB σ w q (lo := lo) hmh.le E
  have hR := mem_right hB σ w q (hi := hi) hlm E
  unfold extremePair
  split_ifs with hRne hCne
  · refine pick_eq_of_subset true hinj (fun p hp => ((hR p).mp hp).1) hRne ?_
    intro p hp p' hp' hnot
    simp only [↓reduceIte]
    have hp1 := ((hR p).mp hp).2
    have hp'1 : p'.1.val ≤ m := by
      by_contra hc
      exact hnot ((hR p').mpr ⟨hp', by omega⟩)
    exact Fin.le_def.mpr (by omega)
  · refine pick_eq_of_subset true hinj (filter_subset _ _) hCne ?_
    intro p hp p' hp' hnot
    simp only [↓reduceIte]
    obtain ⟨hpS, -, hp2⟩ := mem_filter.mp hp
    have hp'1 : p'.1.val ≤ m := by
      by_contra hc
      exact hRne ⟨p', (hR p').mpr ⟨hp', by omega⟩⟩
    have hp'2 : p'.2.val ≤ m := by
      by_contra hc
      exact hnot (mem_filter.mpr ⟨hp', hp'1, by omega⟩)
    refine Fin.le_def.mpr (le_of_not_gt fun hlt => ?_)
    have := sourcePairs_lt hpS hp' hlt
    omega
  · congr 1
    ext p
    rw [hL p]
    refine ⟨fun hp => ⟨hp, ?_⟩, fun h => h.1⟩
    have hp1 : p.1.val ≤ m := by
      by_contra hc
      exact hRne ⟨p, (hR p).mpr ⟨hp, by omega⟩⟩
    by_contra hc
    exact hCne ⟨p, mem_filter.mpr ⟨hp, hp1, by omega⟩⟩

/-! ### Crossing lists -/

/-- Level-`0` events are the singleton hulls of the active letters. -/
private theorem mem_jonesEvents_zero (w : Fin N → Option (Fin (k + 1))) (p : Fin N × Fin N) :
    (⟨p.1.val, p.2.val⟩ : Hull) ∈ jonesEvents w 0 ↔ p.1 = p.2 ∧ (w p.1).isSome = true := by
  rw [jonesEvents_eq_level]
  change _ ∈ (activePositions w).image EventHierarchy.pointHull ↔ _
  simp only [mem_image, activePositions, mem_filter, mem_univ, true_and,
    EventHierarchy.pointHull, Hull.mk.injEq]
  constructor
  · rintro ⟨a, ⟨i, hi, rfl⟩, h1, h2⟩
    have h12 : p.1 = p.2 := Fin.ext (h1.symm.trans h2)
    have hip : i = p.1 := Fin.ext h1
    exact ⟨h12, hip ▸ hi⟩
  · rintro ⟨h12, ha⟩
    exact ⟨p.1.val, ⟨p.1, ha, rfl⟩, rfl, by rw [h12]⟩

/-- A level-`0` event is one letter and never crosses a cut. -/
theorem crossing_zero (w : Fin N → Option (Fin (k + 1))) (x : Node) (m : ℕ) :
    crossingPairs w 0 x m = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  obtain ⟨hpS, h1, h2⟩ := mem_filter.mp hp
  have h12 := ((mem_jonesEvents_zero w p).mp (sourcePairs_jones hpS)).1
  rw [h12] at h1
  omega

/-- At most `q` level-`q` events cross a cut. -/
theorem crossingPairs_card_le (w : Fin N → Option (Fin (k + 1))) (q : ℕ) (x : Node) (m : ℕ) :
    (crossingPairs w q x m).card ≤ q := by
  have hinj : Function.Injective fun p : Fin N × Fin N => (⟨p.1.val, p.2.val⟩ : Hull) := by
    intro p p' h
    simp only [Hull.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  calc (crossingPairs w q x m).card
      = ((crossingPairs w q x m).image fun p => (⟨p.1.val, p.2.val⟩ : Hull)).card :=
        (card_image_of_injective _ hinj).symm
    _ ≤ ((intervalEvents w q x.lo x.hi).filter fun e => e.start ≤ m ∧ m < e.finish).card := by
        refine card_le_card fun e he => ?_
        obtain ⟨p, hp, rfl⟩ := mem_image.mp he
        obtain ⟨hpS, h1, h2⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨(mem_filter.mp ((mem_sourcePairs w q x p).mp hpS)).1, h1, h2⟩
    _ ≤ q := intervalEvents_crossing_le w q x.lo x.hi m

/-- The level-`q` event at `a`, characterized (used before its public form). -/
private theorem eventAtPair_some_iff (w : Fin N → Option (Fin (k + 1))) (q lo hi a : ℕ)
    (p : Fin N × Fin N) :
    eventAtPair w q lo hi a = some p ↔
      p.1.val = a ∧ (⟨p.1.val, p.2.val⟩ : Hull) ∈ intervalEvents w q lo hi := by
  have hmem : ∀ p' : Fin N × Fin N, p' ∈ sourcePairs w q (pointHost lo hi a) ↔
      p'.1.val = a ∧ (⟨p'.1.val, p'.2.val⟩ : Hull) ∈ intervalEvents w q lo hi := by
    intro p'
    rw [mem_sourcePairs]
    simp only [Node.sources, pointHost]
    simp only [eligibleSources, mem_filter, mem_singleton]
    exact and_comm
  unfold eventAtPair extremePair
  rw [pick_eq_some false _ (sourcePairs_inj w q _) p, hmem]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨fun h => h.1, fun h => ⟨h, fun p' hp' => ?_⟩⟩
  have := ((hmem p').mp hp').1
  exact Fin.le_def.mpr (by omega)

/-- **The crossing list at the next level**: the crossing eligible level-`(q+1)` events are the
level-`(q+1)` events, at the starts of the crossing eligible level-`q` events and of the last
eligible level-`q` event of `[lo, m]`, that are eligible and cross the cut. -/
theorem crossing_succ {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (w : Fin N → Option (Fin (k + 1))) (q : ℕ) {lo m hi : ℕ} (hlm : lo ≤ m) (hmh : m < hi)
    (hhi : hi < N) (E : Finset ℕ) :
    crossingPairs w (q + 1) (subHost hB σ lo hi E) m =
      (((crossingPairs w q (subHost hB σ lo hi E) m).image Prod.fst ∪
          ((extremePair true w q (subHost hB σ lo m (leftElig E lo m))).toFinset.image
            Prod.fst)).biUnion fun a => (eventAtPair w (q + 1) lo hi a.val).toFinset).filter
        fun p => p.1.val ∈ E ∧ p.1.val ≤ m ∧ m < p.2.val := by
  have _ := hlm  -- `lo ≤ m` is not needed for this identity
  have hL := mem_left hB σ w q (lo := lo) hmh.le E
  ext p
  constructor
  · intro hp
    obtain ⟨hpS, hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨hpI, hpE⟩ := mem_filter.mp ((mem_sourcePairs w (q + 1) _ p).mp hpS)
    have hpI' : (⟨p.1.val, p.2.val⟩ : Hull) ∈ intervalEvents w (q + 1) lo hi := hpI
    have hpE' : p.1.val ∈ E := hpE
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨p.1, ?_, ?_⟩, hpE', hp1, hp2⟩
    · rw [intervalEvents_succ] at hpI
      obtain ⟨e', f', hef, -, hpair⟩ := EventHierarchy.mem_next.mp hpI
      have hs : e'.start = p.1.val := congrArg Hull.start hpair
      have hf : f'.finish = p.2.val := congrArg Hull.finish hpair
      have hS := intervalEvents_strictlyOrdered w q lo hi
      have hv := intervalEvents_valid w q lo hi e' hef.1
      have hw := (within_intervalEvents w q lo hi e' hef.1).2
      have he' : e' ∈ (subHost hB σ lo hi E).sources w q :=
        mem_filter.mpr ⟨hef.1, show e'.start ∈ E by rw [hs]; exact hpE'⟩
      have h1 : e'.start < N := by omega
      have h2 : e'.finish < N := by omega
      have hpe := pair_mem_sourcePairs he' h1 h2
      rw [mem_union]
      by_cases hcross : m < e'.finish
      · refine Or.inl (mem_image.mpr ⟨(⟨e'.start, h1⟩, ⟨e'.finish, h2⟩),
          mem_filter.mpr ⟨hpe, ?_, hcross⟩, Fin.ext hs⟩)
        change e'.start ≤ m
        omega
      · refine Or.inr (mem_image.mpr ⟨(⟨e'.start, h1⟩, ⟨e'.finish, h2⟩), ?_, Fin.ext hs⟩)
        rw [Option.mem_toFinset, Option.mem_def]
        refine (pick_eq_some true _ (sourcePairs_inj w q _) _).mpr
          ⟨(hL _).mpr ⟨hpe, by change e'.finish ≤ m; omega⟩, fun p' hp' => ?_⟩
        simp only [↓reduceIte]
        obtain ⟨hp'S, hp'2⟩ := (hL p').mp hp'
        obtain ⟨hj, hlo, hhi', -⟩ := (mem_sourcePairs_subHost hB σ w q lo hi E p').mp hp'S
        have hp'I : (⟨p'.1.val, p'.2.val⟩ : Hull) ∈ intervalEvents w q lo hi :=
          mem_filter.mpr ⟨hj, hlo, hhi'⟩
        refine Fin.le_def.mpr (le_of_not_gt fun hlt => ?_)
        have hfg : f'.start ≤ p'.1.val := hef.2.2.2 _ hp'I hlt
        have := EventHierarchy.finish_le_of_start_le hS hef.2.1 hp'I hfg
        change f'.finish ≤ p'.2.val at this
        omega
    · rw [Option.mem_toFinset, Option.mem_def, eventAtPair_some_iff]
      exact ⟨rfl, hpI'⟩
  · intro hp
    obtain ⟨hpU, hpE, hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨a, -, ha⟩ := mem_biUnion.mp hpU
    rw [Option.mem_toFinset, Option.mem_def, eventAtPair_some_iff] at ha
    exact mem_filter.mpr ⟨(mem_sourcePairs w (q + 1) _ p).mpr (mem_filter.mpr ⟨ha.2, hpE⟩),
      hp1, hp2⟩

/-! ### Events at given starts -/

/-- The level-`q` event at `a`, characterized. -/
theorem eventAtPair_eq_some_iff (w : Fin N → Option (Fin (k + 1))) (q lo hi a : ℕ)
    (p : Fin N × Fin N) :
    eventAtPair w q lo hi a = some p ↔
      p.1.val = a ∧ (⟨p.1.val, p.2.val⟩ : Hull) ∈ intervalEvents w q lo hi := by
  exact eventAtPair_some_iff w q lo hi a p

/-- There is no level-`q` event at `a` in `[lo, hi]` exactly when `eventAtPair` fails (for a
host inside the word). -/
theorem eventAtPair_eq_none_iff (w : Fin N → Option (Fin (k + 1))) (q lo hi a : ℕ)
    (hhi : hi < N) :
    eventAtPair w q lo hi a = none ↔ ∀ e ∈ intervalEvents w q lo hi, e.start ≠ a := by
  unfold eventAtPair extremePair
  rw [pick_eq_none, ← not_nonempty_iff_eq_empty]
  constructor
  · intro h e he hea
    have hv := intervalEvents_valid w q lo hi e he
    have hw := (within_intervalEvents w q lo hi e he).2
    have hs : e ∈ (pointHost lo hi a).sources w q := mem_filter.mpr ⟨he, mem_singleton.mpr hea⟩
    exact h ⟨_, pair_mem_sourcePairs hs (by omega) (by omega)⟩
  · rintro h ⟨p, hp⟩
    obtain ⟨hpI, hpa⟩ := mem_filter.mp ((mem_sourcePairs w q _ p).mp hp)
    exact h _ hpI (mem_singleton.mp hpa)

/-- **The eligible events are the events at the eligible starts.** -/
theorem sourcePairs_eq_biUnion {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (w : Fin N → Option (Fin (k + 1))) (q lo hi : ℕ) (hhi : hi < N) (E : Finset ℕ) :
    sourcePairs w q (subHost hB σ lo hi E) =
      (univ.filter fun a : Fin N => a.val ∈ E ∧ lo ≤ a.val ∧ a.val ≤ hi).biUnion
        fun a => (eventAtPair w q lo hi a.val).toFinset := by
  have _ := hhi  -- `hi < N` is not needed: pairs only name positions of the word
  ext p
  rw [mem_sourcePairs_subHost, mem_biUnion]
  simp only [mem_filter, mem_univ, true_and, Option.mem_toFinset, Option.mem_def,
    eventAtPair_eq_some_iff]
  constructor
  · rintro ⟨hj, hlo, hhi', hE⟩
    have hv : p.1.val ≤ p.2.val := jonesEvents_valid' w q _ hj
    exact ⟨p.1, ⟨hE, hlo, hv.trans hhi'⟩, rfl, mem_filter.mpr ⟨hj, hlo, hhi'⟩⟩
  · rintro ⟨a, ⟨haE, -, -⟩, hpa, hI⟩
    obtain ⟨hj, hlo, hhi'⟩ := mem_filter.mp hI
    exact ⟨hj, hlo, hhi', hpa ▸ haE⟩

/-- **Level zero**: the first or last eligible event is the first or last eligible hook. -/
theorem extremePair_zero {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (w : Fin N → Option (Fin (k + 1))) (last : Bool) (lo hi : ℕ) (hhi : hi < N)
    (E : Finset ℕ) :
    extremePair last w 0 (subHost hB σ lo hi E) =
      (BaseFinder.eligibleCanonical (univ.filter fun a : Fin N => a.val ∈ E ∧ lo ≤ a.val ∧
        a.val ≤ hi) last (fun s => s.isSome) w).map fun i => (i, i) := by
  have _ := hhi  -- `hi < N` is not needed: level-`0` events are letters of the word
  set F := univ.filter fun a : Fin N => a.val ∈ E ∧ lo ≤ a.val ∧ a.val ≤ hi with hF
  have hmem : ∀ p : Fin N × Fin N, p ∈ sourcePairs w 0 (subHost hB σ lo hi E) ↔
      p.1 = p.2 ∧ p.1 ∈ F ∧ (w p.1).isSome = true := by
    intro p
    rw [mem_sourcePairs_subHost, mem_jonesEvents_zero, hF]
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h12, ha⟩, hlo, hhi', hE⟩
      exact ⟨h12, ⟨hE, hlo, by rw [h12]; exact hhi'⟩, ha⟩
    · rintro ⟨h12, ⟨hE, hlo, hhi'⟩, ha⟩
      exact ⟨⟨h12, ha⟩, hlo, by rw [← h12]; exact hhi', hE⟩
  have hinj := sourcePairs_inj w 0 (subHost hB σ lo hi E)
  unfold extremePair
  cases hc : BaseFinder.eligibleCanonical F last (fun s => s.isSome) w with
  | none =>
    rw [Option.map_none, pick_eq_none]
    unfold BaseFinder.eligibleCanonical at hc
    have hn := (BaseFinder.canonical_none_iff _ last _ w).mp hc
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨-, hpF, ha⟩ := (hmem p).mp hp
    obtain ⟨j, hj⟩ := BaseFinder.exists_publicCoordinate F p.1 hpF
    have hz := hn j
    rw [hj, ha] at hz
    cases hz
  | some i =>
    rw [Option.map_some]
    obtain ⟨hiF, hia, hext⟩ := (BaseFinder.eligibleCanonical_some_iff F last _ w i).mp hc
    refine (pick_eq_some last _ hinj (i, i)).mpr ⟨(hmem _).mpr ⟨rfl, hiF, hia⟩, fun p' hp' => ?_⟩
    obtain ⟨-, hpF, ha⟩ := (hmem p').mp hp'
    exact hext p'.1 hpF ha

/-! ### Volumes -/

/-- `U_q ≤ U_{q+1}`. -/
theorem sourceVolume_le_succ (w : Fin N → Option (Fin (k + 1))) (q : ℕ) (x : Node) :
    sourceVolume q x w ≤ sourceVolume (q + 1) x w := by
  unfold sourceVolume Node.outVolume jonesVolume Volumes.volume
  rw [sum_range_succ]
  exact_mod_cast Nat.le_add_right _ _

/-- Restriction to a sub-host with fewer eligible starts does not increase `U_q`. -/
theorem sourceVolume_subHost_le {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (w : Fin N → Option (Fin (k + 1))) (q : ℕ) {lo hi lo' hi' : ℕ} {E E' : Finset ℕ}
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi) (hE : E' ⊆ E) :
    sourceVolume q (subHost hB σ lo' hi' E') w ≤ sourceVolume q (subHost hB σ lo hi E) w := by
  unfold sourceVolume Node.outVolume jonesVolume
  exact_mod_cast Volumes.volume_mono (jonesEvents w) q hlo hhi hE

/-- **The span guard**: an eligible event at a level `q ≥ 1` is no longer than `U_q`. -/
theorem eventAtPair_guard {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (w : Fin N → Option (Fin (k + 1))) {q : ℕ} (hq : 1 ≤ q) (lo hi : ℕ) {E : Finset ℕ} {a : ℕ}
    (ha : a ∈ E) {p : Fin N × Fin N} (hp : eventAtPair w q lo hi a = some p) :
    ((p.2.val - p.1.val : ℕ) : ℝ) ≤ sourceVolume q (subHost hB σ lo hi E) w := by
  obtain ⟨hpa, hpI⟩ := (eventAtPair_eq_some_iff w q lo hi a p).mp hp
  have hs : (⟨p.1.val, p.2.val⟩ : Hull) ∈ (subHost hB σ lo hi E).sources w q :=
    mem_filter.mpr ⟨hpI, show p.1.val ∈ E by rw [hpa]; exact ha⟩
  have hle : p.2.val - p.1.val ≤ (subHost hB σ lo hi E).outVolume w q :=
    hull_length_le_volume hq _ w hs
  unfold sourceVolume
  exact_mod_cast hle

end MonoidProduct.Jones.EligibleFinding
