import MonoidProduct.Dyck.FixedHeight.EligibleBaseFinderFirst

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Descending physical base scans preserve start eligibility

The same bounded pivot scan, in descending public address order, selects the
rightmost complete eligible reset. No word reversal or endpoint swap is used.
-/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2

/-- A successful descending scan dominates every successful pivot in its public list. -/
theorem cappedBaseSpec_pair_max {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (x : M2Word n) (xs : List (Fin n))
    (horder : xs.Pairwise (fun a b => b.val ≤ a.val))
    (i j : Fin n) (sign : Bool)
    (he : cappedBaseSpec J S hhi W x xs = .pair i j sign)
    (a : Fin n) (ha : a ∈ xs)
    (hp : (cappedAfterPivotSpec J S hhi W a x).isPair = true) : a.val ≤ i.val := by
  induction xs with
  | nil => simp at ha
  | cons z xs ih =>
      obtain ⟨hz, hxs⟩ := List.pairwise_cons.mp horder
      rw [cappedBaseSpec] at he
      split_ifs at he with hpair
      · have hi := cappedAfterPivotSpec_pair_start J S hhi W z i j sign x he
        subst i
        rcases List.mem_cons.mp ha with rfl | ha
        · exact le_refl _
        · exact hz a ha
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact False.elim (hpair hp)
        · exact ih hxs he ha

/-- Reversing the increasing public eligible list gives descending physical starts. -/
theorem cappedBaseList_reverse_pairwise {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) :
    (cappedBaseList J S hhi).reverse.Pairwise (fun a b => b.val ≤ a.val) := by
  rw [List.pairwise_reverse, cappedBaseList, List.pairwise_map]
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [List.length_finRange] at hi hj
  simp only [List.getElem_finRange]
  exact (finderList_strictMono J S.starts hhi hij).le

/-- Every host reset is found by the reversed bounded base scan on the volume event. -/
theorem cappedBaseSpec_reverse_positive {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (x : M2Word n)
    (hV : localClosedVolume x J S ≤ W) (hr : 0 < localResetCount x J S) :
    (cappedBaseSpec J S hhi W x (cappedBaseList J S hhi).reverse).isPair = true := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hr
  obtain ⟨hi, j, hj, hp, hs⟩ := mem_eligibleResets.mp hi
  let a : Fin n := ⟨i, (mem_eligible.mp hi).2.2.trans_le hhi⟩
  let c : Fin n := ⟨j, (mem_positions.mp hj).2.trans_le hhi⟩
  apply cappedBaseSpec_pair_of_mem J S hhi W x _ a
    (List.mem_reverse.mpr (mem_cappedBaseList J S hhi a hi))
  apply cappedAfterPivotSpec_of_reset J S hhi W x a c hi hj hp _ hV
  simpa only [← extendWord_fin x a, ← extendWord_fin x c] using hs

/-- The reversed public base scan returns a maximal eligible reset start at every scale. -/
theorem cappedBaseSpec_reverse_max {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (x : M2Word n)
    (hV : localClosedVolume x J S ≤ W) (i j : Fin n) (sign : Bool)
    (he : cappedBaseSpec J S hhi W x (cappedBaseList J S hhi).reverse = .pair i j sign)
    (a : ℕ) (ha : IsEligibleReset (extendWord x) J S.starts a) : a ≤ i.val := by
  obtain ⟨ha, z, hz, hpair, hs⟩ := ha
  let u : Fin n := ⟨a, (mem_eligible.mp ha).2.2.trans_le hhi⟩
  let v : Fin n := ⟨z, (mem_positions.mp hz).2.trans_le hhi⟩
  have hp := cappedAfterPivotSpec_of_reset J S hhi W x u v ha hz hpair
    (by simpa only [← extendWord_fin x u, ← extendWord_fin x v] using hs) hV
  exact cappedBaseSpec_pair_max J S hhi W x _
    (cappedBaseList_reverse_pairwise J S hhi) i j sign he u
    (List.mem_reverse.mpr (mem_cappedBaseList J S hhi u ha)) hp

end MonoidProduct.FixedHeight.CarrierBase
