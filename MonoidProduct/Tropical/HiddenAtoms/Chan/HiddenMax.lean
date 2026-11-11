import MonoidProduct.Tropical.HiddenAtoms.Chan.Hidden
import MonoidProduct.Tropical.HiddenAtoms.NeighborOr.Subhost

set_option linter.style.header false

/-!
# The hidden maximum

A complete instance of `opt:chan` on hidden atoms, assuming only the
containing-atom locator: for any public score `g` of an atom (its endpoints and
payload, values in `ℝ ∪ {-∞}`), the maximum of `g` over the atoms of the host
has clean cost `200 (10^7 + 1536) c √L` (`hasProfile_hiddenMax`).

* Threshold tests `τ < max g` are hidden neighbour ORs with vertex test
  `τ < g` and no edge test (`test_eq`, `hasProfile_target_valid`).
* The crossing value is the maximum over the located cut atoms (`maxCross`).
* `maxG_dec`: the atoms of a subhost are the cut atoms and the atoms of the cut
  children (`subStarts_eq_cut_union`), so the maximum decomposes.
-/

namespace MonoidProduct.HiddenAtoms.Chan

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.Tropical.ExactHistory
open MonoidProduct.HiddenAtoms.NeighborOr

variable {X P : Type} {A : Partition X P}

variable (A) in
/-- The maximum of a score over the atoms of a subhost. -/
noncomputable def maxG (g : ℕ × ℕ × P → Trop) (u : State) (x : X) : Trop :=
  (subStarts A x u).sup fun s => g (A.locate x s)

variable (A) in
/-- The crossing value: the maximum of the score over the cut atoms. -/
noncomputable def maxCross (g : ℕ × ℕ × P → Trop) (u : State) (x : X) : Trop :=
  ((cutAtoms A u x).map g).foldr max ⊥

theorem foldr_max_eq_sup {α : Type} [DecidableEq α] (l : List α) (f : α → Trop) (t : Trop) :
    l.foldr (fun w m => max (f w) m) t = max t (l.toFinset.sup f) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons, ih, List.toFinset_cons, Finset.sup_insert]
    simp only [max_left_comm]

theorem foldr_map_max_eq_sup {α : Type} [DecidableEq α] (l : List α) (f : α → Trop) :
    (l.map f).foldr max ⊥ = l.toFinset.sup f := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, List.toFinset_cons, Finset.sup_insert]

theorem sup_toFinset_map {α β : Type} [DecidableEq α] [DecidableEq β] (l : List α) (h : α → β)
    (f : β → Trop) : (l.map h).toFinset.sup f = l.toFinset.sup (fun a => f (h a)) := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.toFinset_cons, List.toFinset_cons, Finset.sup_insert,
      Finset.sup_insert, ih]

/-- **The vertex test of the neighbour OR is a threshold test of the maximum.** -/
theorem test_eq (g : ℕ × ℕ × P → Trop) (τ : Trop) (u : State) (x : X) :
    decide (τ < maxG A g u x) = target A (fun w => decide (τ < g w)) (fun _ _ => false) u x := by
  classical
  simp only [target, maxG]
  refine Bool.eq_iff_iff.2 ?_
  simp only [decide_eq_true_eq, Finset.lt_sup_iff, Hit, Bool.false_eq_true, and_false, or_false]

/-- **The maximum decomposes over the cut atoms and the cut children.** -/
theorem maxG_dec (g : ℕ × ℕ × P → Trop) {u : State} {x : X} (hu : valid A u x) :
    maxG A g u x = (cutChildren A u x).foldr (fun w m => max (maxG A g w x) m)
      (maxCross A g u x) := by
  classical
  rw [foldr_max_eq_sup, maxCross, foldr_map_max_eq_sup]
  unfold maxG
  rw [subStarts_eq_cut_union hu, Finset.sup_union, Finset.sup_biUnion]
  congr 1
  rw [cutStarts, cutAtoms, sup_toFinset_map, sup_toFinset_map]
  refine Finset.sup_congr rfl fun p hp => ?_
  have hp' := cutTicks_mem (List.mem_toFinset.1 hp)
  have hlo : A.lo ≤ p := (lo_le_of_mem hu.2.1).trans hp'.1
  have hhi : p < A.hi := hp'.2.trans_le (le_hi_of_mem hu.2.2)
  have hloc : A.locate x (A.start x p) = A.locate x p := by
    simp only [locate, start_of_mem (start_mem hlo), stop_start hhi]
  rw [hloc]

variable {I S : Type} [Fintype I] [DecidableEq S] [Fintype X] [DecidableEq P]

/-- **The hidden maximum**: assuming only the locator, the maximum of any public
score over the atoms of the host has clean cost `200 (10^7 + 1536) c √L`. -/
theorem hasProfile_hiddenMax {read : X → I → S} {c : ℝ} (hloc : A.HasLocator read c)
    (hc : 0 ≤ c) (g : ℕ × ℕ × P → Trop) :
    HasProfile read (maxG A g (A.lo, A.hi))
      (fun _ => 200 * (10 ^ 7 * c + 2 * (512 + 256) * c) *
        Real.sqrt ((A.hi - A.lo : ℕ) : ℝ)) := by
  refine hasProfile_hiddenOpt hloc hc (maxG A g) (maxCross A g) (by norm_num) (by norm_num)
    (fun u x hu => maxG_dec g hu) (fun u => ?_) (fun u τ => ?_)
  · have : DecidableEq I := Classical.decEq I
    have : DecidableEq {x // valid A u x} := Classical.decEq _
    refine ((hasProfile_cutAtoms hloc hc u).output (fun x => maxCross A g u x.1)
      fun x y hxy => by simp only [maxCross, hxy]).mono fun _ => le_of_eq (by ring)
  · have : DecidableEq I := Classical.decEq I
    have : DecidableEq {x // valid A u x} := Classical.decEq _
    refine ((hasProfile_target_valid hloc hc (fun w => decide (τ < g w)) (fun _ _ => false)
      u).ofKer fun x y => ?_).mono fun _ => le_of_eq (by ring)
    rw [test_eq, test_eq]

end MonoidProduct.HiddenAtoms.Chan
