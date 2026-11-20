/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.LevelZeroEvents
import MonoidProduct.Jones.LevelZeroTools

/-!
# The level-zero source sampler: construction

`square-root-products-and-optimization.tex`, Lemmas `ja:search` and `ja:level-one`, as a source
sampler at source level zero (`Lifting.SourcePrep k 0`), on a sub-host `[lo, hi]` of the
thinned dense host with eligible starts `E`:

* *Pivot* (`pivot`): marked search (`CappedQueryVerifiedSearch.search`) on the public list of
  eligible addresses for an active letter: only verified marks are returned, uniformly among the
  eligible active letters, and NONE is certain when there are none.
* *Successor* (`succ`): the geometric successor windows (`SuccessorWindows.successor`) on the
  host coordinates `[0, hi]`, started after the pivot: the next active letter of the host, or
  NONE.
* *Labels* (`ZLabel`): EMPTY when the pivot search returns NONE; after a pivot `i` and a returned
  successor `j`, the pair `(i, j)` with the two letters read by one query each; after a pivot
  and NONE, END `i` with its letter; FAIL only on impossible reads.  The kind of a pair is a
  target exactly when its two letters satisfy the bridge relation `bridgeR` (`zkind`).
* *Validity* (`zvalid`): EMPTY when no eligible letter is active; a pair when `lo ≤ i < j ≤ hi`,
  `i` is eligible, the two letters are the displayed ones and every letter strictly between is
  the identity; END when `lo ≤ i ≤ hi < N`, `i` is eligible, its letter is the displayed one and
  every later letter up to `hi` is the identity.  Each is an all-coordinates test on at most
  `|E|`, `j - i + 1` or `hi - i + 1` coordinates, with an exact dual of cost `16` times the root
  of that number (`hasDual_zvalid`).  Valid labels are sound (`zsound`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.LevelOne

open Finset QuantumQueryComplexity MonoidProduct.Infix MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.FixedHeight.CarrierThinning
open Continuation SourceDetector EligibleFinding Lifting Transfer DenseHost
open scoped BigOperators

variable {k N : ℕ}

/-! ### The pivot and its successor -/

/-- The public eligible coordinates. -/
def eligCoords (E : Finset ℕ) : Finset (Fin N) := univ.filter fun i : Fin N => i.val ∈ E

/-- The pivot search: a uniform verified eligible active letter, or NONE. -/
noncomputable def pivot (E : Finset ℕ) :
    Preparation (Fin N) (Option (Fin (k + 1))) (Option (Fin N)) :=
  if h : 0 < (eligCoords (N := N) E).card then
    ((CappedQueryVerifiedSearch.search h (fun _ a => a.isSome)).pullback
        (BaseFinder.publicCoordinate (eligCoords E))).relabel
      (Option.map (BaseFinder.publicCoordinate (eligCoords E)))
  else Preparation.pure none

/-- The host coordinates `[0, hi]` inside the word. -/
def hostEmb (hi : ℕ) (h : hi + 1 ≤ N) (z : Fin (hi + 1)) : Fin N := ⟨z.val, by omega⟩

/-- The successor search after the pivot `i`: the next active letter of `[i + 1, hi]`, or
NONE. -/
noncomputable def succ (hi : ℕ) (i : Fin N) :
    Preparation (Fin N) (Option (Fin (k + 1))) (Option (Fin N)) :=
  if h : i.val ≤ hi ∧ hi + 1 ≤ N then
    ((SuccessorWindows.successor (n := hi + 1) (fun _ (a : Option (Fin (k + 1))) => a.isSome)
        (i.val + 1) (by omega)).pullback (hostEmb hi h.2)).relabel
      (Option.map (hostEmb hi h.2))
  else Preparation.pure none

/-! ### Labels and the sampler -/

/-- The labels of the level-zero sampler. -/
inductive ZLabel (N k : ℕ) where
  /-- EMPTY: no eligible active letter. -/
  | empty
  /-- A pivot `i`, its successor `j` and their letters. -/
  | pair (i j : Fin N) (a b : Fin (k + 1))
  /-- END: a pivot `i` with no later active letter in the host, and its letter. -/
  | last (i : Fin N) (a : Fin (k + 1))
  /-- FAIL. -/
  | fail
  deriving DecidableEq, Fintype

/-- After a pivot `i`: the successor search, then the letters. -/
noncomputable def afterPivot (hi : ℕ) (i : Fin N) :
    Preparation (Fin N) (Option (Fin (k + 1))) (ZLabel N k) :=
  (succ hi i).bind fun o => match o with
    | none => (readLetter i).relabel fun a => match a with
      | some a => .last i a
      | none => .fail
    | some j => (readLetter i).bind fun a => (readLetter j).relabel fun b => match a, b with
      | some a, some b => .pair i j a b
      | _, _ => .fail

/-- **The level-zero sampler** on a host with right end `hi` and eligible starts `E`. -/
noncomputable def zsampler (hi : ℕ) (E : Finset ℕ) :
    Preparation (Fin N) (Option (Fin (k + 1))) (ZLabel N k) :=
  (pivot E).bind fun o => match o with
    | none => Preparation.pure .empty
    | some i => afterPivot hi i

/-! ### Kinds, validity and loads -/

open Classical in
/-- The kind of a label: a pair is a target exactly when its letters satisfy the bridge
relation. -/
noncomputable def zkind : ZLabel N k → SourceLabel
  | .empty => .empty
  | .pair i j a b => if bridgeR a b then .target ⟨i, i⟩ ⟨j, j⟩ else .split ⟨i, i⟩ ⟨j, j⟩
  | .last i _ => .last ⟨i, i⟩
  | .fail => .fail

/-- The total validity of a label on the host `[lo, hi]` with eligible starts `E`. -/
def zvalid (lo hi : ℕ) (E : Finset ℕ) :
    ZLabel N k → (Fin N → Option (Fin (k + 1))) → Bool
  | .empty, w => decide (∀ i : Fin N, i.val ∈ E → w i = none)
  | .pair i j a b, w => decide ((lo ≤ i.val ∧ i < j ∧ j.val ≤ hi ∧ i.val ∈ E) ∧
      (w i = some a ∧ w j = some b ∧ ∀ z : Fin N, i < z → z < j → w z = none))
  | .last i a, w => decide ((lo ≤ i.val ∧ i.val ≤ hi ∧ hi < N ∧ i.val ∈ E) ∧
      (w i = some a ∧ ∀ z : Fin N, i < z → z.val ≤ hi → w z = none))
  | .fail, _ => false

/-- The validity loads. -/
noncomputable def zvload (hi : ℕ) (E : Finset ℕ) : ZLabel N k → ℝ
  | .empty => 16 * Real.sqrt (eligCoords (N := N) E).card
  | .pair i j _ _ => 16 * Real.sqrt ((j.val - i.val + 1 : ℕ) : ℝ)
  | .last i _ => 16 * Real.sqrt ((hi - i.val + 1 : ℕ) : ℝ)
  | .fail => 0

/-- The validity loads are nonnegative. -/
theorem zvload_nonneg (hi : ℕ) (E : Finset ℕ) (o : ZLabel N k) : 0 ≤ zvload hi E o := by
  cases o <;> simp only [zvload] <;> positivity

/-- The `m` coordinates `i, i + 1, …` of the word. -/
private def ivEmb (i : Fin N) (m : ℕ) (h : i.val + m ≤ N) (z : Fin m) : Fin N :=
  ⟨i.val + z.val, by have := z.isLt; omega⟩

/-- An all-coordinates test on the `m` coordinates from `i` on has an exact dual of cost
`16 √m`. -/
private theorem hasDual_interval (i : Fin N) (m : ℕ) (h : i.val + m ≤ N)
    (q : Fin N → Option (Fin (k + 1)) → Bool) :
    HasDual (fun w : Fin N → Option (Fin (k + 1)) =>
        decide (∀ z : Fin N, i ≤ z → z.val < i.val + m → q z (w z) = true))
      (16 * Real.sqrt m) := by
  have he : Function.Injective (ivEmb i m h) := by
    intro a b hab
    have := congrArg Fin.val hab
    simp only [ivEmb] at this
    exact Fin.ext (by omega)
  apply (hasDual_allOn (ivEmb i m h) he fun z => q (ivEmb i m h z)).ofEq
  intro w
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro hall z hiz hzm
    have hiz' : i.val ≤ z.val := hiz
    have hz : ivEmb i m h ⟨z.val - i.val, by omega⟩ = z := Fin.ext (by simp [ivEmb]; omega)
    simpa [hz] using hall ⟨z.val - i.val, by omega⟩
  · intro hall z
    exact hall _ (show i.val ≤ i.val + z.val by omega) (by simp [ivEmb])

/-- A constantly false test has an exact dual of every nonnegative cost. -/
private theorem hasDual_false {f : (Fin N → Option (Fin (k + 1))) → Bool}
    (hf : ∀ w, f w = false) {c : ℝ} (hc : 0 ≤ c) : HasDual f c :=
  ((hasDual_const (f := fun _ : Fin N → Option (Fin (k + 1)) => false)
    (fun _ _ => rfl)).mono hc).ofEq fun w => (hf w).symm

/-- **Exact validity duals**: each validity predicate has an exact dual of cost its load. -/
theorem hasDual_zvalid (lo hi : ℕ) (E : Finset ℕ) (o : ZLabel N k) :
    HasDual (zvalid lo hi E o) (zvload hi E o) := by
  cases o with
  | empty =>
    apply (hasDual_allOn (BaseFinder.publicCoordinate (eligCoords (N := N) E))
      (BaseFinder.publicCoordinate_strictMono _).injective
      fun _ (c : Option (Fin (k + 1))) => decide (c = none)).ofEq
    intro w
    apply Bool.eq_iff_iff.mpr
    simp only [zvalid, decide_eq_true_eq]
    constructor
    · intro hall z hz
      obtain ⟨q, hq⟩ := BaseFinder.exists_publicCoordinate (eligCoords (N := N) E) z
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
      simpa [hq] using hall q
    · intro hall q
      have := BaseFinder.publicCoordinate_mem (eligCoords (N := N) E) q
      simp only [eligCoords, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact hall _ this
  | pair i j a b =>
    by_cases hs : lo ≤ i.val ∧ i < j ∧ j.val ≤ hi ∧ i.val ∈ E
    · have hij : i < j := hs.2.1
      have hij' : i.val < j.val := hij
      have hjN := j.isLt
      apply (hasDual_interval i (j.val - i.val + 1) (by omega) fun z c =>
        if z = i then decide (c = some a) else if z = j then decide (c = some b)
        else decide (c = none)).ofEq
      intro w
      apply Bool.eq_iff_iff.mpr
      simp only [zvalid, decide_eq_true_eq, hs, true_and]
      constructor
      · intro hall
        refine ⟨?_, ?_, ?_⟩
        · simpa using hall i le_rfl (by omega)
        · simpa [ne_of_gt hij] using hall j hij.le (by omega)
        · intro z hiz hzj
          have hzj' : z.val < j.val := hzj
          simpa [ne_of_gt hiz, ne_of_lt hzj] using hall z hiz.le (by omega)
      · rintro ⟨hwi, hwj, hgap⟩ z hiz hzm
        by_cases hzi : z = i
        · subst hzi
          simp [hwi]
        by_cases hzj : z = j
        · subst hzj
          simp [hzi, hwj]
        have hzj' : z < j := lt_of_le_of_ne (show z.val ≤ j.val by omega) hzj
        simp [hzi, hzj, hgap z (lt_of_le_of_ne hiz (Ne.symm hzi)) hzj']
    · exact hasDual_false (fun w => by simp [zvalid, hs]) (zvload_nonneg hi E _)
  | last i a =>
    by_cases hs : lo ≤ i.val ∧ i.val ≤ hi ∧ hi < N ∧ i.val ∈ E
    · have hihi : i.val ≤ hi := hs.2.1
      have hhiN : hi < N := hs.2.2.1
      apply (hasDual_interval i (hi - i.val + 1) (by omega) fun z c =>
        if z = i then decide (c = some a) else decide (c = none)).ofEq
      intro w
      apply Bool.eq_iff_iff.mpr
      simp only [zvalid, decide_eq_true_eq, hs, true_and]
      constructor
      · intro hall
        refine ⟨?_, ?_⟩
        · simpa using hall i le_rfl (by omega)
        · intro z hiz hzhi
          simpa [ne_of_gt hiz] using hall z hiz.le (by omega)
      · rintro ⟨hwi, hgap⟩ z hiz hzm
        by_cases hzi : z = i
        · subst hzi
          simp [hwi]
        simp [hzi, hgap z (lt_of_le_of_ne hiz (Ne.symm hzi)) (by omega)]
    · exact hasDual_false (fun w => by simp [zvalid, hs]) (zvload_nonneg hi E _)
  | fail => exact hasDual_false (fun _ => rfl) (zvload_nonneg hi E _)

/-- The validity duals. -/
noncomputable def zvalidDual (lo hi : ℕ) (E : Finset ℕ) (o : ZLabel N k) :
    BoolDual (zvalid lo hi E o) :=
  (BoolDual.ofHasDual (hasDual_zvalid lo hi E o)).choose

/-- The validity duals have the validity loads. -/
theorem zvalidDual_load (lo hi : ℕ) (E : Finset ℕ) (o : ZLabel N k)
    (w : Fin N → Option (Fin (k + 1))) : (zvalidDual lo hi E o).load w ≤ zvload hi E o :=
  (BoolDual.ofHasDual (hasDual_zvalid lo hi E o)).choose_spec w

/-- **Valid labels are sound** at source level zero. -/
theorem zsound {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ)
    (o : ZLabel N k) (w : Fin N → Option (Fin (k + 1))) (h : zvalid lo hi E o w = true) :
    (zkind o).Sound w 0 (subHost hB σ lo hi E) := by
  cases o with
  | empty =>
    have hw : ∀ i : Fin N, i.val ∈ E → w i = none := of_decide_eq_true h
    change (subHost hB σ lo hi E).sources w 0 = ∅
    rw [sources_zero, Finset.image_eq_empty, eligActive, Finset.filter_eq_empty_iff]
    rintro z hz ⟨hza, -, -⟩
    obtain ⟨hzN, hsome⟩ := (mem_activePositions w z).mp hza
    simp [hw ⟨z, hzN⟩ hz] at hsome
  | pair i j a b =>
    obtain ⟨⟨hlo, hij, hjhi, hE⟩, hwi, hwj, hgap⟩ := of_decide_eq_true h
    have hcons := consecutive_zero w hlo hij hjhi (by simp [hwi]) (by simp [hwj]) hgap
    have hbr := rankBridge_zero_iff w hij hwi hwj hgap
    simp only [zkind]
    split_ifs with hb
    · exact ⟨hcons, hE, hbr.mpr hb⟩
    · exact ⟨hcons, hE, fun h' => hb (hbr.mp h')⟩
  | last i a =>
    obtain ⟨⟨hlo, hihi, -, hE⟩, hwi, hgap⟩ := of_decide_eq_true h
    obtain ⟨hmem, hlast⟩ := last_zero w hlo hihi (by simp [hwi]) hgap
    exact ⟨hmem, hE, hlast⟩
  | fail => exact absurd h (by simp [zvalid])

/-- **The level-zero sampler as a source preparation** of the host. -/
noncomputable def zprep {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ)
    (E : Finset ℕ) : SourcePrep k 0 N (subHost hB σ lo hi E) where
  O := ZLabel N k
  P := zsampler hi E
  valid := zvalid lo hi E
  kind := zkind
  vload o _ := zvload hi E o
  validDual := zvalidDual lo hi E
  validDual_load := zvalidDual_load lo hi E
  sound := zsound hB σ lo hi E

end MonoidProduct.Jones.LevelOne
