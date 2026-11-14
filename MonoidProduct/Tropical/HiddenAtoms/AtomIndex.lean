import MonoidProduct.Tropical.HiddenAtoms.Utri.Defs
import MonoidProduct.Tropical.HiddenAtoms.Neighbors

set_option linter.style.header false

/-!
# The atoms of a hidden partition in order

The atoms of an input, sorted by their left ends, form an indexed word; this file relates the
neighbour walks of `Neighbors.lean` (across known boundaries, with sentinels past the host) to
the indices of that word.  The index of an atom is a semantic device only: no query reads it.

* `hostList A x`: the sorted left ends of all atoms of `x`; `payWord A x`: their payloads, an
  indexed word.
* `hostList_succ`, `stop_hostList_last`: consecutive left ends are consecutive boundaries, and
  the last atom ends at the host end.
* `nextB_iter_hostList`, `prevB_iter_hostList`: `j` steps right (left) from the `i`-th atom reach
  the `(i + j)`-th (`(i - j)`-th) atom, or the host end.
* `nbrAtom_hostList`: the base atom at offset `r - h` from the `i`-th atom is the
  `(i + r - h)`-th atom, and the sentinel exactly when that index is outside the word.
* `idxWindow Z h j`: the window of radius `h` of an indexed word around index `j`, with the
  sentinel `none` outside it; `payWin_nbrAtom`: the payloads of the neighbour window of the
  `i`-th atom are the window of the payload word around `i`.
* `locate_lo_payload`, `locate_last_payload`: the first and last payloads are the payloads of the
  atoms containing the two extreme ticks.
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open Finset MonoidProduct.HiddenAtoms.Partition

variable {X P : Type} {A : Partition X P} {x : X}

/-- **The sorted left ends of all atoms** of the input `x`. -/
abbrev hostList (A : Partition X P) (x : X) : List ℕ := atomList A x (A.lo, A.hi)

/-- **The payload word**: the payloads of the atoms of `x`, in order. -/
def payWord (A : Partition X P) (x : X) : Fin (hostList A x).length → P :=
  fun j => A.pay x (hostList A x)[j]

/-- **The window of radius `h`** of an indexed word around index `j`: offset `r` holds the entry
at index `j + r - h`, and the sentinel `none` when that index is outside `[0, m)`. -/
def idxWindow {m : ℕ} (Z : Fin m → P) (h j : ℕ) : Fin (2 * h + 1) → Option P :=
  fun r => if hr : h ≤ j + r ∧ j + r - h < m then some (Z ⟨j + r - h, hr.2⟩) else none

/-- The payloads of a window of located atoms. -/
def payWin {h : ℕ} (W : Fin (2 * h + 1) → Option (ℕ × ℕ × P)) : Fin (2 * h + 1) → Option P :=
  fun r => (W r).map fun t => t.2.2

theorem mem_hostList {s : ℕ} : s ∈ hostList A x ↔ s ∈ A.starts x := by
  rw [hostList, atomList, Finset.mem_sort, mem_subStarts]
  exact ⟨fun h => h.1, fun h => ⟨h, lo_le_of_mem (mem_starts.1 h).1, (mem_starts.1 h).2⟩⟩

theorem hostList_sortedLT : (hostList A x).SortedLT := sortedLT_sort _

/-- Two equal indices give the same entry. -/
private theorem ai_getElem_eq {l : List ℕ} {a b : ℕ} (hab : a = b) (ha : a < l.length) :
    l[a] = l[b]'(hab ▸ ha) := by
  subst hab
  rfl

private theorem ai_mem_bd {i : ℕ} (hi : i < (hostList A x).length) :
    (hostList A x)[i] ∈ A.bd x :=
  (mem_starts.1 (mem_hostList.1 (List.getElem_mem hi))).1

private theorem ai_lt_hi {i : ℕ} (hi : i < (hostList A x).length) :
    (hostList A x)[i] < A.hi :=
  (mem_starts.1 (mem_hostList.1 (List.getElem_mem hi))).2

theorem hostList_length_pos (h : A.lo < A.hi) : 0 < (hostList A x).length :=
  List.length_pos_of_mem (mem_hostList.2 (mem_starts.2 ⟨A.lo_mem x, h⟩))

theorem lo_lt_hi_of_length_pos (h : 0 < (hostList A x).length) : A.lo < A.hi :=
  (lo_le_of_mem (ai_mem_bd h)).trans_lt (ai_lt_hi h)

/-- The first atom starts at the host's left end. -/
theorem hostList_getElem_zero (h : 0 < (hostList A x).length) : (hostList A x)[0] = A.lo := by
  have hmem : A.lo ∈ hostList A x :=
    mem_hostList.2 (mem_starts.2 ⟨A.lo_mem x, lo_lt_hi_of_length_pos h⟩)
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
  refine le_antisymm ?_ (lo_le_of_mem (ai_mem_bd h))
  rw [← hjeq]
  exact hostList_sortedLT.getElem_le_getElem_iff.2 (Nat.zero_le j)

/-- Consecutive left ends of the sorted atom list are consecutive boundaries. -/
private theorem ai_getElem_succ {u : NeighborOr.State} {i : ℕ}
    (h : i + 1 < (atomList A x u).length) :
    (atomList A x u)[i + 1] = A.stop x (atomList A x u)[i] := by
  set l := atomList A x u
  have hsort : l.SortedLT := sortedLT_sort _
  have hi : l[i] ∈ NeighborOr.subStarts A x u := (Finset.mem_sort _).1 (List.getElem_mem _)
  have hi1 : l[i + 1] ∈ NeighborOr.subStarts A x u := (Finset.mem_sort _).1 (List.getElem_mem _)
  obtain ⟨hsi, hui, -⟩ := mem_subStarts.1 hi
  obtain ⟨hsi1, -, hi1u⟩ := mem_subStarts.1 hi1
  have hlt : l[i] < l[i + 1] := hsort.getElem_lt_getElem_iff.2 (by omega)
  have hsb := (mem_starts.1 hsi).2
  refine le_antisymm ?_ (stop_le (mem_starts.1 hsi1).1 hlt)
  by_contra hcon
  replace hcon : A.stop x l[i] < l[i + 1] := not_le.1 hcon
  have hmem : A.stop x l[i] ∈ l := (Finset.mem_sort _).2 (mem_subStarts.2
    ⟨mem_starts.2 ⟨(stop_mem hsb).1, hcon.trans (mem_starts.1 hsi1).2⟩,
      hui.trans (lt_stop hsb).le, hcon.trans hi1u⟩)
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
  have h1 : l[i] < l[j] := hjeq ▸ lt_stop hsb
  have h2 : l[j] < l[i + 1] := hjeq ▸ hcon
  have h1' := hsort.getElem_lt_getElem_iff.1 h1
  have h2' := hsort.getElem_lt_getElem_iff.1 h2
  omega

/-- **Consecutive left ends are consecutive boundaries.** -/
theorem hostList_succ {i : ℕ} (hi : i + 1 < (hostList A x).length) :
    (hostList A x)[i + 1] = A.stop x (hostList A x)[i] :=
  ai_getElem_succ hi

/-- **The last atom ends at the host end.** -/
theorem stop_hostList_last (h : 0 < (hostList A x).length) :
    A.stop x (hostList A x)[(hostList A x).length - 1] = A.hi := by
  set l := hostList A x with hl
  have hlast : l.length - 1 < l.length := by omega
  have hsb : l[l.length - 1] < A.hi := ai_lt_hi hlast
  refine le_antisymm stop_le_hi ?_
  by_contra hcon
  replace hcon : A.stop x l[l.length - 1] < A.hi := not_le.1 hcon
  have hmem : A.stop x l[l.length - 1] ∈ l :=
    mem_hostList.2 (mem_starts.2 ⟨(stop_mem hsb).1, hcon⟩)
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
  have h1 : l[l.length - 1] < l[j] := hjeq ▸ lt_stop hsb
  have h1' := hostList_sortedLT.getElem_lt_getElem_iff.1 h1
  omega

/-- **Walking right**: `j` steps from the `i`-th atom reach the `(i + j)`-th atom, or the host's
right end. -/
theorem nextB_iter_hostList {i : ℕ} (hi : i < (hostList A x).length) (j : ℕ) :
    (A.nextB x)^[j] (hostList A x)[i] =
      if h : i + j < (hostList A x).length then (hostList A x)[i + j] else A.hi := by
  induction j with
  | zero => simp [hi]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h1 : i + (j + 1) < (hostList A x).length
    · have h0 : i + j < (hostList A x).length := by omega
      rw [dite_eq_left h0, dite_eq_left h1, nextB, ← hostList_succ (by omega)]
      exact ai_getElem_eq (by omega) _
    · rw [dite_eq_right h1]
      by_cases h0 : i + j < (hostList A x).length
      · rw [dite_eq_left h0, nextB, ai_getElem_eq (show i + j = (hostList A x).length - 1 by omega),
          stop_hostList_last (by omega)]
      · rw [dite_eq_right h0, nextB_of_hi_le le_rfl]

/-- **Walking left**: `j` steps from the `i`-th atom reach the `(i - j)`-th atom (the first atom,
which starts at the host's left end, once `j ≥ i`). -/
theorem prevB_iter_hostList {i : ℕ} (hi : i < (hostList A x).length) (j : ℕ) :
    (A.prevB x)^[j] (hostList A x)[i] = (hostList A x)[i - j]'(by omega) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hij : i ≤ j
    · have h0 : 0 < (hostList A x).length := by omega
      rw [ai_getElem_eq (show i - j = 0 by omega), ai_getElem_eq (show i - (j + 1) = 0 by omega),
        hostList_getElem_zero h0, prevB_of_le_lo le_rfl]
    · have hk : i - (j + 1) + 1 < (hostList A x).length := by omega
      rw [ai_getElem_eq (show i - j = i - (j + 1) + 1 by omega), hostList_succ hk]
      exact prevB_nextB (ai_mem_bd (by omega)) (ai_lt_hi (by omega))

/-- **The neighbour at offset `r - h`** of the `i`-th atom is the `(i + r - h)`-th atom, and the
sentinel `none` exactly when that index lies outside the word. -/
theorem nbrAtom_hostList (h : ℕ) {i : ℕ} (hi : i < (hostList A x).length) (r : Fin (2 * h + 1)) :
    A.nbrAtom x h (hostList A x)[i] r =
      if hr : h ≤ i + r ∧ i + r - h < (hostList A x).length then
        some (A.locate x (hostList A x)[i + r - h]) else none := by
  unfold nbrAtom
  by_cases hrh : (r : ℕ) < h
  · rw [ite_eq_left hrh, prevB_iter_hostList hi, prevB_iter_hostList hi]
    by_cases hih : h ≤ i + r
    · have hlt : (hostList A x)[i - (h - r)]'(by omega) <
          (hostList A x)[i - (h - r - 1)]'(by omega) :=
        hostList_sortedLT.getElem_lt_getElem_iff.2 (by omega)
      rw [ite_eq_left hlt, dite_eq_left ⟨hih, by omega⟩,
        ai_getElem_eq (show i - (h - r) = i + r - h by omega)]
    · have hlt : ¬ (hostList A x)[i - (h - r)]'(by omega) <
          (hostList A x)[i - (h - r - 1)]'(by omega) := by
        rw [ai_getElem_eq (show i - (h - r) = i - (h - r - 1) by omega)]
        exact lt_irrefl _
      rw [ite_eq_right hlt, dite_eq_right (fun hc => hih hc.1)]
  · rw [ite_eq_right hrh, nextB_iter_hostList hi]
    by_cases hc : i + (r - h) < (hostList A x).length
    · rw [dite_eq_left hc, ite_eq_left (ai_lt_hi hc), dite_eq_left ⟨by omega, by omega⟩,
        ai_getElem_eq (show i + (r - h) = i + r - h by omega)]
    · rw [dite_eq_right hc, ite_eq_right (lt_irrefl _), dite_eq_right (by omega)]

/-- **The neighbour window of the `i`-th atom**, read through its payloads, is the window of
radius `h` of the payload word around index `i`. -/
theorem payWin_nbrAtom (h : ℕ) {i : ℕ} (hi : i < (hostList A x).length) :
    payWin (A.nbrAtom x h (hostList A x)[i]) = idxWindow (payWord A x) h i := by
  funext r
  unfold payWin idxWindow
  rw [nbrAtom_hostList h hi r]
  by_cases hr : h ≤ i + r ∧ i + r - h < (hostList A x).length
  · rw [dite_eq_left hr, dite_eq_left hr, Option.map_some, locate, payWord,
      start_of_mem (ai_mem_bd hr.2)]
    rfl
  · rw [dite_eq_right hr, dite_eq_right hr, Option.map_none]

/-- The first payload is the payload of the atom containing the host's left end. -/
theorem locate_lo_payload (h : 0 < (hostList A x).length) :
    (A.locate x A.lo).2.2 = payWord A x ⟨0, h⟩ := by
  rw [locate, payWord, start_of_mem (A.lo_mem x)]
  exact congrArg (A.pay x) (hostList_getElem_zero h).symm

/-- The last payload is the payload of the atom containing the host's last tick. -/
theorem locate_last_payload (h : 0 < (hostList A x).length) :
    (A.locate x (A.hi - 1)).2.2 = payWord A x ⟨(hostList A x).length - 1, by omega⟩ := by
  have hlast : (hostList A x).length - 1 < (hostList A x).length := by omega
  have hsb := ai_lt_hi hlast
  have hst : A.start x (A.hi - 1) = (hostList A x)[(hostList A x).length - 1] := by
    refine start_eq_of (ai_mem_bd hlast) (by omega) fun b hb hbp => ?_
    have hmem : b ∈ hostList A x := mem_hostList.2 (mem_starts.2 ⟨hb, by omega⟩)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    exact hostList_sortedLT.getElem_le_getElem_iff.2 (by omega)
  rw [locate, payWord, hst]
  rfl

theorem ofFn_payWord : List.ofFn (payWord A x) = (hostList A x).map (A.pay x) :=
  List.ofFn_getElem_eq_map _ _

end MonoidProduct.HiddenAtoms.Unitriangular
