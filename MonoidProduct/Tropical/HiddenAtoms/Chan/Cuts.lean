import MonoidProduct.Tropical.HiddenAtoms.NeighborOr.Geometry
import MonoidProduct.Tropical.HiddenAtoms.NeighborOr.History

set_option linter.style.header false

/-!
# Record optimization: public cuts and the whole-atom children

The decomposition step of `opt:chan` of `square-root-products-and-optimization.tex`
with arity `b = 256`, on the hidden-atom interface.  A whole-atom subhost
`u = [a, b)` of mass `L = rank u` (the conventions of `NeighborOr`) is cut at 256
public ticks; the atoms meeting the cuts are removed, and the remaining whole-atom
gaps are the children.

* `cutTick u k = a + ⌊k L / 256⌋`, `k < 256`, and `cutTicks u`, the list of the 256
  cut ticks (empty when `L = 0`).  They lie in `[a, b)` (`cutTick_lt`), are monotone,
  consecutive ones differ by at most `⌈L/256⌉` (`cutTick_succ_le`), the last one is
  within `⌈L/256⌉` of `b` (`le_cutTick_last`), and for `L ≤ 256` every tick of the
  subhost is a cut tick (`exists_cutTick_eq`).
* `cutAtoms A u x`: the located atoms of the cut ticks.  `gapsOf b`: a public function
  of a list of atoms, the nonempty gaps between consecutive atoms and after the last
  one up to `b`.  `cutChildren A u x = gapsOf u.2 (cutAtoms A u x)`.
* `cutChildren_length`, `cutChildren_valid`, `cutChildren_rank`: at most 256 children,
  each a whole-atom subhost of mass below `L/256`.
* **The atom partition**: `mem_subStarts_iff`, `cutChildren_pairwise_disjoint`,
  `cutStart_not_mem_child`, and the finset form `subStarts_eq_cut_union`,
  `disjoint_cutStarts`, `cutChildren_pairwiseDisjoint`: the atoms of the subhost are the
  cut atoms (`cutStarts`) and the atoms of the children, disjointly.
* `hasProfile_cutAtoms`, `hasProfile_cutChildren`: the 256 locator calls at public
  ticks have profile `256 c √L`; the children are a function of their answers.
-/

namespace MonoidProduct.HiddenAtoms.Chan

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.HiddenAtoms.NeighborOr
open MonoidProduct.Tropical.ExactHistory

/-! ## Public cut ticks -/

/-- The `k`-th public cut tick `a + ⌊k L / 256⌋` of a subhost `[a, b)`, for `k < 256`. -/
def cutTick (u : State) (k : ℕ) : ℕ := u.1 + k * rank u / 256

/-- The 256 public cut ticks of a subhost, none for an empty subhost. -/
def cutTicks (u : State) : List ℕ :=
  if rank u = 0 then [] else (List.range 256).map (cutTick u)

theorem cutTick_zero (u : State) : cutTick u 0 = u.1 := by
  simp [cutTick]

theorem le_cutTick (u : State) (k : ℕ) : u.1 ≤ cutTick u k :=
  Nat.le_add_right _ _

theorem cutTick_mono (u : State) {k k' : ℕ} (h : k ≤ k') : cutTick u k ≤ cutTick u k' := by
  unfold cutTick
  have := Nat.div_le_div_right (c := 256) (Nat.mul_le_mul_right (rank u) h)
  omega

/-- **The cut ticks lie in the subhost.** -/
theorem cutTick_lt (u : State) (hu : 0 < rank u) {k : ℕ} (hk : k < 256) :
    cutTick u k < u.2 := by
  have h1 : k * rank u < rank u * 256 := by
    rw [mul_comm (rank u)]
    exact Nat.mul_lt_mul_of_pos_right hk hu
  have h2 : k * rank u / 256 < rank u := (Nat.div_lt_iff_lt_mul (by norm_num)).2 h1
  have hL : rank u = u.2 - u.1 := rfl
  unfold cutTick
  omega

/-- **Consecutive cut ticks differ by at most `⌈L/256⌉`.** -/
theorem cutTick_succ_le (u : State) (k : ℕ) :
    cutTick u (k + 1) ≤ cutTick u k + (rank u + 255) / 256 := by
  unfold cutTick
  rw [add_one_mul]
  generalize k * rank u = m
  omega

/-- **The last cut tick is within `⌈L/256⌉` of the right end.** -/
theorem le_cutTick_last (u : State) : u.2 ≤ cutTick u 255 + (rank u + 255) / 256 := by
  unfold cutTick rank
  omega

/-- **On a subhost of mass at most 256 every tick is a cut tick.** -/
theorem exists_cutTick_eq (u : State) (h : rank u ≤ 256) {p : ℕ} (hp1 : u.1 ≤ p)
    (hp2 : p < u.2) : ∃ k < 256, cutTick u k = p := by
  have hL : rank u = u.2 - u.1 := rfl
  have hLpos : 0 < rank u := by omega
  have hdm := Nat.div_add_mod (256 * (p - u.1) + rank u - 1) (rank u)
  have hmod := Nat.mod_lt (256 * (p - u.1) + rank u - 1) hLpos
  refine ⟨(256 * (p - u.1) + rank u - 1) / rank u, ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hLpos]
    omega
  · unfold cutTick
    rw [mul_comm] at hdm
    generalize (256 * (p - u.1) + rank u - 1) / rank u * rank u = m at hdm ⊢
    omega

theorem mem_cutTicks {p : ℕ} {u : State} :
    p ∈ cutTicks u ↔ rank u ≠ 0 ∧ ∃ k < 256, cutTick u k = p := by
  unfold cutTicks
  by_cases h : rank u = 0
  · simp [h]
  · simp [h]

theorem length_cutTicks_le (u : State) : (cutTicks u).length ≤ 256 := by
  unfold cutTicks
  split_ifs <;> simp

/-- A cut tick lies in the subhost. -/
theorem cutTicks_mem {p : ℕ} {u : State} (hp : p ∈ cutTicks u) : u.1 ≤ p ∧ p < u.2 := by
  obtain ⟨h, k, hk, rfl⟩ := mem_cutTicks.1 hp
  exact ⟨le_cutTick u k, cutTick_lt u (Nat.pos_of_ne_zero h) hk⟩

/-! ## Gaps between consecutive atoms -/

section Gaps

variable {P : Type}

/-- The left end of the first atom of a list, or `b` for the empty list. -/
def nextStart (b : ℕ) : List (ℕ × ℕ × P) → ℕ
  | [] => b
  | a :: _ => a.1

/-- **The gaps** of a list of atoms (given by endpoints and payload): between the right
end of each atom and the left end of the next one, or `b` after the last one, kept when
nonempty.  A public function of the list. -/
def gapsOf (b : ℕ) : List (ℕ × ℕ × P) → List State
  | [] => []
  | a :: l => (if a.2.1 < nextStart b l then [(a.2.1, nextStart b l)] else []) ++ gapsOf b l

theorem length_gapsOf_le (b : ℕ) (l : List (ℕ × ℕ × P)) : (gapsOf b l).length ≤ l.length := by
  induction l with
  | nil => simp [gapsOf]
  | cons a l ih =>
    rw [gapsOf, List.length_append, List.length_cons]
    split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- The gaps of the atoms at consecutive indices `a, …, a + n - 1`. -/
theorem gapsOf_map_range' (b : ℕ) (g : ℕ → ℕ × ℕ × P) (a n : ℕ) :
    gapsOf b ((List.range' a n).map g) =
      ((List.range' a n).map fun k =>
        ((g k).2.1, if k + 1 < a + n then (g (k + 1)).1 else b)).filter
          fun w => w.1 < w.2 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have hnext : nextStart b ((List.range' (a + 1) n).map g) =
        if a + 1 < a + (n + 1) then (g (a + 1)).1 else b := by
      cases n with
      | zero => simp [nextStart]
      | succ n => simp [List.range'_succ, nextStart]
    have hfun : (fun k => ((g k).2.1, if k + 1 < a + 1 + n then (g (k + 1)).1 else b)) =
        (fun k => ((g k).2.1, if k + 1 < a + (n + 1) then (g (k + 1)).1 else b)) := by
      funext k
      rw [Nat.add_right_comm, Nat.add_assoc]
    rw [List.range'_succ, List.map_cons, List.map_cons, gapsOf, ih, hfun, hnext,
      List.filter_cons]
    split_ifs with h1 h2 h2 <;> simp_all <;> omega

end Gaps

/-! ## Cut atoms and children -/

variable {X P : Type}

section Defs

variable (A : Partition X P)

/-- **The cut atoms**: the located atoms of the 256 public cut ticks. -/
def cutAtoms (u : State) (x : X) : List (ℕ × ℕ × P) := (cutTicks u).map (A.locate x)

/-- **The children**: the nonempty whole-atom gaps left by removing the cut atoms, a public
function of the cut atoms. -/
def cutChildren (u : State) (x : X) : List State := gapsOf u.2 (cutAtoms A u x)

/-- The gap after the `k`-th cut atom: up to the next cut atom, or to the right end. -/
def gapAt (u : State) (x : X) (k : ℕ) : State :=
  (A.stop x (cutTick u k), if k + 1 < 256 then A.start x (cutTick u (k + 1)) else u.2)

end Defs

variable {A : Partition X P} {x : X} {u : State}

theorem mem_cutAtoms {a : ℕ × ℕ × P} :
    a ∈ cutAtoms A u x ↔ ∃ p ∈ cutTicks u, A.locate x p = a :=
  List.mem_map

theorem cutChildren_eq (h : rank u ≠ 0) :
    cutChildren A u x = ((List.range 256).map (gapAt A u x)).filter fun w => w.1 < w.2 := by
  simp only [cutChildren, cutAtoms, cutTicks, h, ↓reduceIte, List.map_map,
    List.range_eq_range', gapsOf_map_range']
  rfl

theorem mem_cutChildren {w : State} :
    w ∈ cutChildren A u x ↔ rank u ≠ 0 ∧ ∃ k < 256, gapAt A u x k = w ∧ w.1 < w.2 := by
  by_cases h : rank u = 0
  · simp [cutChildren, cutAtoms, cutTicks, h, gapsOf]
  · rw [cutChildren_eq h]
    simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq, ne_eq, h,
      not_false_eq_true, true_and]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hw⟩
      exact ⟨k, hk, rfl, hw⟩
    · rintro ⟨k, hk, rfl, hw⟩
      exact ⟨⟨k, hk, rfl⟩, hw⟩

/-- **At most 256 children.** -/
theorem cutChildren_length : (cutChildren A u x).length ≤ 256 :=
  (length_gapsOf_le _ _).trans (by rw [cutAtoms, List.length_map]; exact length_cutTicks_le u)

/-! ## Geometry of the cut atoms -/

section Geometry

variable (hu : valid A u x) (hL : 0 < rank u)
include hu hL

omit hL in
theorem lo_le_cutTick (k : ℕ) : A.lo ≤ cutTick u k :=
  lo_le_of_valid hu (le_cutTick u k)

theorem cutTick_lt_hi {k : ℕ} (hk : k < 256) : cutTick u k < A.hi :=
  lt_hi_of_valid hu (cutTick_lt u hL hk)

omit hL in
/-- The left ends of the cut atoms are monotone. -/
theorem cutStart_mono {k k' : ℕ} (h : k ≤ k') :
    A.start x (cutTick u k) ≤ A.start x (cutTick u k') :=
  le_start (start_mem (lo_le_cutTick hu k)) (start_le_self.trans (cutTick_mono u h))

theorem cutStart_lt_cutStop {k : ℕ} (hk : k < 256) :
    A.start x (cutTick u k) < A.stop x (cutTick u k) :=
  start_lt_stop (cutTick_lt_hi hu hL hk)

/-- The `k`-th gap lies in the subhost and has boundary ends. -/
theorem gapAt_bounds {k : ℕ} (hk : k < 256) :
    u.1 ≤ (gapAt A u x k).1 ∧ (gapAt A u x k).2 ≤ u.2 ∧ (gapAt A u x k).1 ∈ A.bd x ∧
      (gapAt A u x k).2 ∈ A.bd x := by
  have h1 := lt_stop (x := x) (cutTick_lt_hi hu hL hk)
  have h2 := le_cutTick u k
  refine ⟨by simp only [gapAt]; omega, ?_, (stop_mem (cutTick_lt_hi hu hL hk)).1, ?_⟩
  · simp only [gapAt]
    split_ifs with hk'
    · exact start_le_self.trans (cutTick_lt u hL hk').le
    · exact le_rfl
  · simp only [gapAt]
    split_ifs with hk'
    · exact start_mem (lo_le_cutTick hu _)
    · exact hu.2.2

/-- **A gap has mass below `L/256`**: it lies strictly between two consecutive cut ticks, or
between the last cut tick and the right end. -/
theorem gapAt_rank {k : ℕ} (hk : k < 256) : 256 * rank (gapAt A u x k) < rank u := by
  have h1 := lt_stop (x := x) (cutTick_lt_hi hu hL hk)
  have hlast := le_cutTick_last u
  unfold rank at hL ⊢
  simp only [gapAt]
  split_ifs with hk'
  · have h2 : A.start x (cutTick u (k + 1)) ≤ cutTick u (k + 1) := start_le_self
    have h3 := cutTick_succ_le u k
    unfold rank at h3
    omega
  · have hk255 : k = 255 := by omega
    subst hk255
    unfold rank at hlast
    omega

end Geometry

/-! ## The children -/

/-- **The children are whole-atom subhosts.** -/
theorem cutChildren_valid (hu : valid A u x) : ∀ w ∈ cutChildren A u x, valid A w x := by
  intro w hw
  obtain ⟨h, k, hk, rfl, hlt⟩ := mem_cutChildren.1 hw
  obtain ⟨-, -, h3, h4⟩ := gapAt_bounds hu (Nat.pos_of_ne_zero h) hk
  exact ⟨hlt.le, h3, h4⟩

/-- **The children lie in the subhost.** -/
theorem cutChildren_bounds (hu : valid A u x) {w : State} (hw : w ∈ cutChildren A u x) :
    u.1 ≤ w.1 ∧ w.2 ≤ u.2 := by
  obtain ⟨h, k, hk, rfl, -⟩ := mem_cutChildren.1 hw
  obtain ⟨h1, h2, -, -⟩ := gapAt_bounds hu (Nat.pos_of_ne_zero h) hk
  exact ⟨h1, h2⟩

/-- **Each child has mass below `L/256`.** -/
theorem cutChildren_rank_lt (hu : valid A u x) {w : State} (hw : w ∈ cutChildren A u x) :
    256 * rank w < rank u := by
  obtain ⟨h, k, hk, rfl, -⟩ := mem_cutChildren.1 hw
  exact gapAt_rank hu (Nat.pos_of_ne_zero h) hk

/-- **Each child is smaller, by a factor at least 128.** -/
theorem cutChildren_rank (hu : valid A u x) :
    ∀ w ∈ cutChildren A u x, rank w < rank u ∧ 128 * rank w ≤ rank u := by
  intro w hw
  have := cutChildren_rank_lt hu hw
  omega

/-- On a subhost of mass at most 256 there are no children. -/
theorem cutChildren_eq_nil (hu : valid A u x) (h : rank u ≤ 256) : cutChildren A u x = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun w hw => ?_
  have h1 := cutChildren_rank_lt hu hw
  have h2 := (cutChildren_valid hu w hw).1
  obtain ⟨-, k, -, rfl, hlt⟩ := mem_cutChildren.1 hw
  unfold rank at h1 h
  omega

/-- **The children are separated**: each one ends before the next one starts. -/
theorem cutChildren_pairwise (hu : valid A u x) :
    (cutChildren A u x).Pairwise fun w w' => w.2 ≤ w'.1 := by
  by_cases h : rank u = 0
  · simp [cutChildren, cutAtoms, cutTicks, h, gapsOf]
  have hL := Nat.pos_of_ne_zero h
  rw [cutChildren_eq h]
  refine List.Pairwise.filter _ (List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem ?_))
  intro i j _ hj hij
  rw [List.mem_range] at hj
  have hi1 : i + 1 < 256 := by omega
  simp only [gapAt, hi1, ↓reduceIte]
  have h1 := cutStart_mono (x := x) hu (by omega : i + 1 ≤ j)
  have h2 := cutStart_lt_cutStop (x := x) hu hL hj
  omega

/-- **The atoms of distinct children are disjoint.** -/
theorem cutChildren_pairwise_disjoint (hu : valid A u x) :
    (cutChildren A u x).Pairwise fun w w' => Disjoint (subStarts A x w) (subStarts A x w') := by
  refine (cutChildren_pairwise hu).imp fun {w w'} h => disjoint_left.2 fun b hb hb' => ?_
  have h1 := (mem_subStarts.1 hb).2.2
  have h2 := (mem_subStarts.1 hb').2.1
  omega

/-- The atoms of distinct children are disjoint, in the form used by `Finset.sum_biUnion`. -/
theorem cutChildren_pairwiseDisjoint (hu : valid A u x) :
    ((cutChildren A u x).toFinset : Set State).PairwiseDisjoint (subStarts A x) :=
  fun w hw w' hw' hne => @List.Pairwise.forall _ _ _ ⟨fun _ _ h => h.symm⟩
    (cutChildren_pairwise_disjoint hu) w (List.mem_toFinset.1 hw) w'
    (List.mem_toFinset.1 hw') hne

/-- The children have no duplicates. -/
theorem cutChildren_nodup (hu : valid A u x) : (cutChildren A u x).Nodup := by
  refine (cutChildren_pairwise hu).imp_of_mem fun {w w'} hw _ h heq => ?_
  subst heq
  obtain ⟨-, -, -, -, hlt⟩ := mem_cutChildren.1 hw
  omega

/-- **The cut atoms are not atoms of any child.** -/
theorem cutStart_not_mem_child (hu : valid A u x) {w : State} (hw : w ∈ cutChildren A u x)
    {p : ℕ} (hp : p ∈ cutTicks u) : A.start x p ∉ subStarts A x w := by
  intro hs
  obtain ⟨h, k, hk, rfl, -⟩ := mem_cutChildren.1 hw
  obtain ⟨-, j, hj, rfl⟩ := mem_cutTicks.1 hp
  have hL := Nat.pos_of_ne_zero h
  obtain ⟨-, hs1, hs2⟩ := mem_subStarts.1 hs
  simp only [gapAt] at hs1 hs2
  rcases le_or_gt j k with hjk | hjk
  · have h1 := cutStart_mono (x := x) hu hjk
    have h2 := cutStart_lt_cutStop (x := x) hu hL hk
    omega
  · have hk1 : k + 1 < 256 := by omega
    simp only [hk1, ↓reduceIte] at hs2
    have h1 := cutStart_mono (x := x) hu (by omega : k + 1 ≤ j)
    omega

/-! ## The atom partition -/

/-- **The atom partition**: an atom of the subhost either meets a cut tick or is an atom of
a child, and conversely. -/
theorem mem_subStarts_iff (hu : valid A u x) (s : ℕ) :
    s ∈ subStarts A x u ↔
      (∃ p ∈ cutTicks u, A.start x p = s) ∨ ∃ w ∈ cutChildren A u x, s ∈ subStarts A x w := by
  constructor
  · intro hs
    obtain ⟨⟨hsb, hsh⟩, hs1, hs2⟩ := mem_subStarts.1 hs
    have hL : 0 < rank u := by unfold rank; omega
    have hL' : rank u ≠ 0 := hL.ne'
    set k := Nat.findGreatest (fun k => cutTick u k ≤ s) 255 with hkdef
    have hk255 : k ≤ 255 := Nat.findGreatest_le 255
    have hk : k < 256 := by omega
    have hks : cutTick u k ≤ s :=
      Nat.findGreatest_spec (P := fun k => cutTick u k ≤ s) (Nat.zero_le 255)
        (by rw [cutTick_zero]; exact hs1)
    have hmem : ∀ j < 256, cutTick u j ∈ cutTicks u := fun j hj =>
      mem_cutTicks.2 ⟨hL', j, hj, rfl⟩
    have hstart : A.start x (cutTick u k) ≤ s := start_le_self.trans hks
    rcases lt_or_ge s (A.stop x (cutTick u k)) with hst | hst
    · refine Or.inl ⟨cutTick u k, hmem k hk, le_antisymm hstart ?_⟩
      by_contra hne
      exact not_mem_of_lt_of_lt hsb (not_le.1 hne) hst
    · by_cases hk1 : k + 1 < 256
      · have hgt : s < cutTick u (k + 1) := by
          have := Nat.findGreatest_is_greatest (P := fun k => cutTick u k ≤ s)
            (k := k + 1) (n := 255) (by omega) (by omega)
          exact not_le.1 this
        have hle : s ≤ A.start x (cutTick u (k + 1)) := le_start hsb hgt.le
        rcases hle.lt_or_eq with hlt | heq
        · refine Or.inr ⟨gapAt A u x k, mem_cutChildren.2 ⟨hL', k, hk, rfl, ?_⟩, ?_⟩
          · simp only [gapAt, hk1, ↓reduceIte]
            omega
          · refine mem_subStarts.2 ⟨⟨hsb, hsh⟩, hst, ?_⟩
            simp only [gapAt, hk1, ↓reduceIte]
            exact hlt
        · exact Or.inl ⟨cutTick u (k + 1), hmem _ hk1, heq.symm⟩
      · refine Or.inr ⟨gapAt A u x k, mem_cutChildren.2 ⟨hL', k, hk, rfl, ?_⟩, ?_⟩
        · simp only [gapAt, hk1, ↓reduceIte]
          omega
        · refine mem_subStarts.2 ⟨⟨hsb, hsh⟩, hst, ?_⟩
          simp only [gapAt, hk1, ↓reduceIte]
          exact hs2
  · rintro (⟨p, hp, rfl⟩ | ⟨w, hw, hs⟩)
    · obtain ⟨h1, h2⟩ := cutTicks_mem hp
      exact start_mem_subStarts hu h1 h2
    · obtain ⟨h1, h2⟩ := cutChildren_bounds hu hw
      obtain ⟨hs0, hs1, hs2⟩ := mem_subStarts.1 hs
      exact mem_subStarts.2 ⟨hs0, h1.trans hs1, hs2.trans_le h2⟩

variable (A) in
/-- The left ends of the cut atoms. -/
def cutStarts (u : State) (x : X) : Finset ℕ := ((cutTicks u).map (A.start x)).toFinset

theorem mem_cutStarts {s : ℕ} : s ∈ cutStarts A u x ↔ ∃ p ∈ cutTicks u, A.start x p = s := by
  rw [cutStarts, List.mem_toFinset, List.mem_map]

/-- The left ends of the cut atoms, read from the cut atoms. -/
theorem cutStarts_eq : cutStarts A u x = ((cutAtoms A u x).map Prod.fst).toFinset := by
  rw [cutStarts, cutAtoms, List.map_map]
  rfl

/-- **The atom partition, as finsets**: the atoms of the subhost are the cut atoms and the
atoms of the children. -/
theorem subStarts_eq_cut_union (hu : valid A u x) :
    subStarts A x u =
      cutStarts A u x ∪ (cutChildren A u x).toFinset.biUnion (subStarts A x) := by
  ext s
  rw [mem_subStarts_iff hu, mem_union, mem_cutStarts, mem_biUnion]
  simp only [List.mem_toFinset]

/-- **The cut atoms and the atoms of the children are disjoint.** -/
theorem disjoint_cutStarts (hu : valid A u x) :
    Disjoint (cutStarts A u x) ((cutChildren A u x).toFinset.biUnion (subStarts A x)) := by
  refine disjoint_left.2 fun s hs hs' => ?_
  obtain ⟨p, hp, rfl⟩ := mem_cutStarts.1 hs
  obtain ⟨w, hw, hs⟩ := mem_biUnion.1 hs'
  exact cutStart_not_mem_child hu (List.mem_toFinset.1 hw) hp hs

/-! ## Profiles -/

section Profiles

variable {I S : Type} [Fintype I] [DecidableEq S] [Fintype X] [DecidableEq P]
  {read : X → I → S} {c : ℝ}

/-- **Locator calls at a public list of ticks of the subhost**: one call per tick, each of
profile at most `c √L`. -/
theorem hasProfile_mapLocate (hloc : A.HasLocator read c) (hc : 0 ≤ c) (u : State)
    (ts : List ℕ) (hts : ∀ p ∈ ts, u.1 ≤ p ∧ p < u.2) :
    HasProfile (fun x : {x // valid A u x} => read x.1) (fun x => ts.map (A.locate x.1))
      (fun _ => ts.length * c * Real.sqrt (rank u)) := by
  classical
  induction ts with
  | nil =>
    refine (HasProfile.const _ _ fun _ _ => rfl).mono fun _ => ?_
    simp
  | cons p ts ih =>
    rcases isEmpty_or_nonempty {x // valid A u x} with hY | ⟨⟨x₀, hx₀⟩⟩
    · exact hasProfile_of_isEmpty _ _ _
    have hp := hts p List.mem_cons_self
    have hstep := (hloc p (lo_le_of_valid hx₀ hp.1) (lt_hi_of_valid hx₀ hp.2)).comap
      (fun x : {x // valid A u x} => x.1)
    have hpair := hstep.pair (ih fun q hq => hts q (List.mem_cons_of_mem p hq))
    refine (hpair.ofKer (g := fun x => (p :: ts).map (A.locate x.1)) fun x y => ?_).mono
      fun x => ?_
    · simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq]
    · have hm : (A.mass x.1 p : ℝ) ≤ rank u := by exact_mod_cast mass_le_rank x.2 hp.1 hp.2
      have hsq := Real.sqrt_le_sqrt hm
      calc c * Real.sqrt (A.mass x.1 p) + ts.length * c * Real.sqrt (rank u)
          ≤ c * Real.sqrt (rank u) + ts.length * c * Real.sqrt (rank u) := by gcongr
        _ = (p :: ts).length * c * Real.sqrt (rank u) := by
          rw [List.length_cons]
          push_cast
          ring

/-- **The cut atoms**: 256 locator calls at public ticks of the subhost, each of mass at most
`L`, on the whole-atom inputs of `u`. -/
theorem hasProfile_cutAtoms (hloc : A.HasLocator read c) (hc : 0 ≤ c) (u : State) :
    HasProfile (fun x : {x // valid A u x} => read x.1) (fun x => cutAtoms A u x.1)
      (fun _ => 256 * c * Real.sqrt (rank u)) := by
  classical
  refine (hasProfile_mapLocate hloc hc u (cutTicks u) fun p hp => cutTicks_mem hp).mono
    fun _ => ?_
  have h : ((cutTicks u).length : ℝ) ≤ 256 := by exact_mod_cast length_cutTicks_le u
  have h0 : 0 ≤ c * Real.sqrt (rank u) := mul_nonneg hc (Real.sqrt_nonneg _)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right h h0

/-- **The cut atoms and the children**: the children are a function of the cut atoms, so the
pair has the profile of the cut atoms. -/
theorem hasProfile_cutChildren (hloc : A.HasLocator read c) (hc : 0 ≤ c) (u : State) :
    HasProfile (fun x : {x // valid A u x} => read x.1)
      (fun x => (cutAtoms A u x.1, cutChildren A u x.1))
      (fun _ => 256 * c * Real.sqrt (rank u)) := by
  classical
  refine (hasProfile_cutAtoms hloc hc u).ofKer fun x y => ⟨fun h => ?_, congrArg Prod.fst⟩
  simp only [cutChildren, h]

end Profiles

end MonoidProduct.HiddenAtoms.Chan
