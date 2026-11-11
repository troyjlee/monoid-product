/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.StackMatching
import MonoidProduct.Jones.Noncrossing

/-!
# Noncrossing closure of Jones stacking

The two cyclic boundaries are placed consecutively. Gluing the middle
columns from left to right always joins adjacent remaining vertices. The
noncrossing-partition gluing lemma therefore applies at every step.
-/

namespace MonoidProduct.Jones
namespace StackPlanarity
open Diagram BoundaryConnectivity

variable {n : ℕ}

private inductive Full (n : ℕ)
  | first : Endpoint n → Full n
  | second : Endpoint n → Full n

private def coord : Full n → ℕ
  | .first u => (boundary u).val
  | .second u => 2 * n + (boundary u).val

private theorem coord_injective : Function.Injective (@coord n) := by
  intro a b h
  cases a with
  | first u =>
    cases b with
    | first v =>
      congr 1
      exact boundary_injective (Fin.ext h)
    | second v =>
      have hu := (boundary u).isLt
      change (boundary u).val = 2 * n + (boundary v).val at h
      omega
  | second u =>
    cases b with
    | first v =>
      have hv := (boundary v).isLt
      change 2 * n + (boundary u).val = (boundary v).val at h
      omega
    | second v =>
      congr 1
      apply boundary_injective
      apply Fin.ext
      change 2 * n + (boundary u).val = 2 * n + (boundary v).val at h
      omega

private instance : LinearOrder (Full n) := LinearOrder.lift' coord coord_injective

private def initial (d e : Diagram n) : Full n → Full n → Prop
  | .first u, .first v => d.Connected u v
  | .second u, .second v => e.Connected u v
  | _, _ => False

private theorem initial_equivalence (d e : Diagram n) : Equivalence (initial d e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    cases a <;> exact Or.inl rfl
  · intro a b h
    cases a <;> cases b
    · exact (d.connected_equivalence).symm h
    · exact False.elim h
    · exact False.elim h
    · exact (e.connected_equivalence).symm h
  · intro a b c hab hbc
    cases a <;> cases b <;> cases c
    · exact (d.connected_equivalence).trans hab hbc
    · exact False.elim hbc
    · exact False.elim hab
    · exact False.elim hab
    · exact False.elim hab
    · exact False.elim hab
    · exact False.elim hbc
    · exact (e.connected_equivalence).trans hab hbc

private theorem connected_not_interlacing (d : Diagram n) (a b c f : Endpoint n)
    (hab : (boundary a).val < (boundary b).val)
    (hbc : (boundary b).val < (boundary c).val)
    (hcf : (boundary c).val < (boundary f).val)
    (hac : d.Connected a c) (hbf : d.Connected b f) : False := by
  rcases hac with rfl | hac
  · omega
  rcases hbf with rfl | hbf
  · omega
  change d.mate (boundary a) = boundary c at hac
  change d.mate (boundary b) = boundary f at hbf
  have h := (d.noncrossing (boundary a) (boundary b) hab (by rw [hac]; exact hbc)).2
  rw [hac, hbf] at h
  exact (not_lt_of_ge hcf.le) h

private theorem initial_noncrossing (d e : Diagram n) :
    NoncrossingOn Set.univ (initial d e) := by
  intro a _ b _ c _ f _ hab hbc hcf hac hbf
  change coord a < coord b at hab
  change coord b < coord c at hbc
  change coord c < coord f at hcf
  cases a with
  | first u =>
    cases c with
    | second w => exact False.elim hac
    | first w =>
      cases b with
      | first v =>
        cases f with
        | second z => exact False.elim hbf
        | first z => exact False.elim (connected_not_interlacing d u v w z hab hbc hcf hac hbf)
      | second v =>
        have hw := (boundary w).isLt
        change 2 * n + (boundary v).val < (boundary w).val at hbc
        omega
  | second u =>
    cases c with
    | first w => exact False.elim hac
    | second w =>
      cases b with
      | first v =>
        have hv := (boundary v).isLt
        change 2 * n + (boundary u).val < (boundary v).val at hab
        omega
      | second v =>
        cases f with
        | first z => exact False.elim hbf
        | second z =>
          simp only [coord, Nat.add_lt_add_iff_left] at hab hbc hcf
          exact False.elim (connected_not_interlacing e u v w z hab hbc hcf hac hbf)

private def leftGlue (i : Fin n) : Full n := .first (.inr i)
private def rightGlue (i : Fin n) : Full n := .second (.inl i)

private def live (k : ℕ) : Set (Full n)
  | .first u => (boundary u).val < 2 * n - k
  | .second u => k ≤ (boundary u).val

private theorem live_mono {j k : ℕ} (hjk : j ≤ k) :
    (live k : Set (Full n)) ⊆ live j := by
  intro a h
  cases a with
  | first u =>
    change (boundary u).val < 2 * n - k at h
    change (boundary u).val < 2 * n - j
    omega
  | second u =>
    change k ≤ (boundary u).val at h
    change j ≤ (boundary u).val
    omega

private theorem glue_live (i : Fin n) : leftGlue i ∈ live i.val ∧ rightGlue i ∈ live i.val := by
  change (lower i).val < 2 * n - i.val ∧ i.val ≤ i.val
  simp only [lower_val]
  omega

private theorem glue_adjacent (i : Fin n) : AdjacentOn (live i.val) (leftGlue i) (rightGlue i) := by
  constructor
  · change (lower i).val < 2 * n + (upper i).val
    have hi := (lower i).isLt
    omega
  · intro z hz haz hzb
    cases z with
    | first u =>
      change (boundary u).val < 2 * n - i.val at hz
      change (lower i).val < (boundary u).val at haz
      simp only [lower_val] at haz
      omega
    | second u =>
      change i.val ≤ (boundary u).val at hz
      change 2 * n + (boundary u).val < 2 * n + (upper i).val at hzb
      simp only [upper_val] at hzb
      omega

private def stages (d e : Diagram n) : ℕ → Full n → Full n → Prop
  | 0 => initial d e
  | k + 1 => if hk : k < n then
      Merge (stages d e k) (leftGlue ⟨k, hk⟩) (rightGlue ⟨k, hk⟩)
    else stages d e k

private theorem partial_equivalence (d e : Diagram n) (k : ℕ) :
    Equivalence (stages d e k) := by
  induction k with
  | zero => exact initial_equivalence d e
  | succ k ih =>
    simp only [stages]
    split
    · exact merge_equivalence ih _ _
    · exact ih

private theorem partial_noncrossing (d e : Diagram n) (k : ℕ) :
    NoncrossingOn (live k) (stages d e k) := by
  induction k with
  | zero => exact noncrossing_mono (initial_noncrossing d e) (Set.subset_univ _)
  | succ k ih =>
    by_cases hk : k < n
    · simp only [stages, dite_eq_left hk]
      apply noncrossing_mono (merge_noncrossing (partial_equivalence d e k) ih
        (glue_live ⟨k, hk⟩).1 (glue_live ⟨k, hk⟩).2 (glue_adjacent ⟨k, hk⟩))
      exact live_mono (by omega)
    · simp only [stages, dite_eq_right hk]
      exact noncrossing_mono ih (live_mono (by omega))

private theorem stages_step (d e : Diagram n) (k : ℕ) {a b : Full n}
    (h : stages d e k a b) : stages d e (k + 1) a b := by
  simp only [stages]
  split
  · exact Or.inl h
  · exact h

private theorem stages_mono (d e : Diagram n) {j k : ℕ} (hjk : j ≤ k)
    {a b : Full n} (h : stages d e j a b) : stages d e k a b := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact h
  | succ k ih =>
    by_cases hj : j ≤ k
    · exact stages_step d e k (ih hj)
    · have : j = k + 1 := by omega
      subst j
      exact h

private theorem glue_related (d e : Diagram n) (i : Fin n) :
    stages d e n (leftGlue i) (rightGlue i) := by
  apply stages_mono d e (j := i.val + 1) (by omega)
  simp only [stages, dite_eq_left i.isLt]
  exact Or.inr ⟨Or.inl ((partial_equivalence d e i.val).refl _),
    Or.inr ((partial_equivalence d e i.val).refl _)⟩

private def project : Full n → StackVertex n
  | .first u => firstBoundary u
  | .second u => secondBoundary u

private def outer : Endpoint n → Full n
  | .inl i => .first (.inl i)
  | .inr i => .second (.inr i)

private def lift : StackVertex n → Full n
  | .top i => .first (.inl i)
  | .middle i => .first (.inr i)
  | .bottom i => .second (.inr i)

private theorem project_outer (u : Endpoint n) : project (outer u) = outerBoundary u := by
  cases u <;> rfl

private theorem lift_outer (u : Endpoint n) : lift (outerBoundary u) = outer u := by
  cases u <;> rfl

private theorem initial_project (d e : Diagram n) {a b : Full n}
    (h : initial d e a b) : StackConnected d e (project a) (project b) := by
  cases a with
  | first u =>
    cases b with
    | first v =>
      rcases h with rfl | h
      · exact .refl _
      · exact .rel _ _ (.first u v h)
    | second v => exact False.elim h
  | second u =>
    cases b with
    | first v => exact False.elim h
    | second v =>
      rcases h with rfl | h
      · exact .refl _
      · exact .rel _ _ (.second u v h)

private theorem stages_project (d e : Diagram n) (k : ℕ) {a b : Full n}
    (h : stages d e k a b) : StackConnected d e (project a) (project b) := by
  induction k generalizing a b with
  | zero => exact initial_project d e h
  | succ k ih =>
    by_cases hk : k < n
    · simp only [stages, dite_eq_left hk] at h
      rcases h with h | ⟨ha, hb⟩
      · exact ih h
      · have hA : StackConnected d e (project a) (.middle ⟨k, hk⟩) := by
          rcases ha with h | h <;> exact ih h
        have hB : StackConnected d e (project b) (.middle ⟨k, hk⟩) := by
          rcases hb with h | h <;> exact ih h
        exact .trans _ _ _ hA (.symm _ _ hB)
    · simp only [stages, dite_eq_right hk] at h
      exact ih h

private theorem lift_project (d e : Diagram n) (a : Full n) :
    stages d e n (lift (project a)) a := by
  rcases a with (i | i) | (i | i)
  · exact (partial_equivalence d e n).refl _
  · exact (partial_equivalence d e n).refl _
  · exact glue_related d e i
  · exact (partial_equivalence d e n).refl _

private theorem lift_relation (d e : Diagram n) {a b : Full n}
    (h : stages d e n a b) : stages d e n (lift (project a)) (lift (project b)) :=
  (partial_equivalence d e n).trans (lift_project d e a)
    ((partial_equivalence d e n).trans h ((partial_equivalence d e n).symm (lift_project d e b)))

private theorem lift_path (d e : Diagram n) {a b : StackVertex n}
    (h : StackConnected d e a b) : stages d e n (lift a) (lift b) := by
  induction h with
  | rel a b h =>
    cases h with
    | first u v h =>
      apply lift_relation d e (a := .first u) (b := .first v)
      exact stages_mono d e (j := 0) (Nat.zero_le n) (Or.inr h)
    | second u v h =>
      apply lift_relation d e (a := .second u) (b := .second v)
      exact stages_mono d e (j := 0) (Nat.zero_le n) (Or.inr h)
  | refl => exact (partial_equivalence d e n).refl _
  | symm a b _ ih => exact (partial_equivalence d e n).symm ih
  | trans a b c _ _ ih₁ ih₂ => exact (partial_equivalence d e n).trans ih₁ ih₂

private theorem stacked_iff_final (d e : Diagram n) (u v : Endpoint n) :
    Stacked d e u v ↔ stages d e n (outer u) (outer v) := by
  constructor
  · intro h
    simpa only [lift_outer] using lift_path d e h
  · intro h
    simpa only [project_outer, Stacked] using stages_project d e n h

private theorem outer_live (u : Endpoint n) : outer u ∈ live n := by
  cases u with
  | inl i =>
    change i.val < 2 * n - n
    omega
  | inr i => exact lower_ge i

private theorem outer_lt {u v : Endpoint n} (h : boundary u < boundary v) : outer u < outer v := by
  cases u with
  | inl i =>
    cases v with
    | inl j => exact h
    | inr j =>
      change i.val < 2 * n + (lower j).val
      omega
  | inr i =>
    cases v with
    | inl j =>
      have hl := lower_ge i
      change (lower i).val < j.val at h
      omega
    | inr j =>
      change 2 * n + (lower i).val < 2 * n + (lower j).val
      exact Nat.add_lt_add_left h _

private theorem boundary_decoded (v : Fin (2 * n)) :
    boundary (boundaryEquiv.symm v) = v := boundaryEquiv.apply_symm_apply v

private theorem boundary_relation (d e : Diagram n) (a b : Fin (2 * n)) :
    Stacked d e (boundaryEquiv.symm a) (boundaryEquiv.symm b) ↔
      a = b ∨ stackBoundaryMate d e a = b := by
  rw [stacked_iff_eq_or_stackMate]
  constructor
  · rintro (h | h)
    · exact Or.inl (boundaryEquiv.symm.injective h)
    · right
      change boundary (stackMate d e (boundaryEquiv.symm a)) = b
      rw [h, boundary_decoded]
  · rintro (rfl | h)
    · exact Or.inl rfl
    · right
      apply boundary_injective
      rw [boundary_decoded]
      exact h

private theorem matching_noncrossing (d e : Diagram n) :
    NoncrossingOn Set.univ (fun a b => a = b ∨ stackBoundaryMate d e a = b) := by
  intro a _ b _ c _ f _ hab hbc hcf hac hbf
  apply (boundary_relation d e a b).1
  apply (stacked_iff_final d e _ _).2
  apply partial_noncrossing d e n
    (outer (boundaryEquiv.symm a)) (outer_live _)
    (outer (boundaryEquiv.symm b)) (outer_live _)
    (outer (boundaryEquiv.symm c)) (outer_live _)
    (outer (boundaryEquiv.symm f)) (outer_live _)
  · apply outer_lt
    simpa only [boundary_decoded] using hab
  · apply outer_lt
    simpa only [boundary_decoded] using hbc
  · apply outer_lt
    simpa only [boundary_decoded] using hcf
  · exact (stacked_iff_final d e _ _).1 ((boundary_relation d e a c).2 hac)
  · exact (stacked_iff_final d e _ _).1 ((boundary_relation d e b f).2 hbf)

end StackPlanarity

namespace Diagram

variable {n : ℕ}

/-- Noncrossing is preserved by actual diagram stacking. The proof glues
adjacent remaining boundary vertices in order and uses the exact graph-path
interpretation of the extracted mate map. -/
theorem stackBoundaryMate_noncrossing (d e : Diagram n) (a b : Fin (2 * n))
    (hab : a < b) (hba : b < stackBoundaryMate d e a) :
    a < stackBoundaryMate d e b ∧ stackBoundaryMate d e b < stackBoundaryMate d e a := by
  let m := stackBoundaryMate d e
  have hm := stackBoundaryMate_involutive d e
  have hN := StackPlanarity.matching_noncrossing d e
  constructor
  · by_contra h
    rcases lt_or_eq_of_le (le_of_not_gt h) with hlt | heq
    · have hrel := hN (m b) (Set.mem_univ _) a (Set.mem_univ _)
        b (Set.mem_univ _) (m a) (Set.mem_univ _) hlt hab hba (Or.inr (hm b)) (Or.inr rfl)
      rcases hrel with heq | heq
      · exact (ne_of_lt hlt) heq
      · rw [hm b] at heq
        exact (ne_of_lt hab) heq.symm
    · have hh := congrArg m heq
      dsimp only [m] at hh
      rw [hm b] at hh
      exact (ne_of_lt hba) hh
  · by_contra h
    rcases lt_or_eq_of_le (le_of_not_gt h) with hlt | heq
    · have hrel := hN a (Set.mem_univ _) b (Set.mem_univ _)
        (m a) (Set.mem_univ _) (m b) (Set.mem_univ _) hab hba hlt (Or.inr rfl) (Or.inr rfl)
      rcases hrel with heq | heq
      · exact (ne_of_lt hab) heq
      · exact (ne_of_lt hba) heq.symm
    · have hh := congrArg m heq
      dsimp only [m] at hh
      rw [hm a, hm b] at hh
      exact (ne_of_lt hab) hh

/-- Concrete Jones multiplication: stack the first diagram above the second
and discard closed internal components. All three diagram invariants are
proved from the actual finite connectivity construction. -/
noncomputable def stack (d e : Diagram n) : Diagram n where
  mate := stackBoundaryMate d e
  involutive := stackBoundaryMate_involutive d e
  no_fixed := stackBoundaryMate_no_fixed d e
  noncrossing := stackBoundaryMate_noncrossing d e

/-- The mate map of the stacked diagram is the exact boundary connectivity map. -/
theorem stack_mate (d e : Diagram n) : (stack d e).mate = stackBoundaryMate d e := rfl

/-- Stacking the identity below a diagram leaves the diagram unchanged. -/
theorem stack_identity_right (d : Diagram n) : stack d (identity n) = d := by
  apply Diagram.ext
  exact stackBoundaryMate_identity_right d

/-- Stacking the identity above a diagram leaves the diagram unchanged. -/
theorem stack_identity_left (d : Diagram n) : stack (identity n) d = d := by
  apply Diagram.ext
  exact stackBoundaryMate_identity_left d

/-- The stacked diagram has exactly the external connectivity of the actual
three-row stack, including paths of length zero. -/
theorem stack_connected_iff (d e : Diagram n) (u v : Endpoint n) :
    (stack d e).Connected u v ↔ Stacked d e u v := by
  rw [stacked_iff_eq_or_stackMate]
  change (u = v ∨ stackBoundaryMate d e (boundary u) = boundary v) ↔ _
  rw [stackBoundaryMate_boundary, boundary_injective.eq_iff]

/-- A concrete diagram is determined by its row-labelled connectivity relation. -/
theorem eq_of_connected_iff {d e : Diagram n}
    (h : ∀ u v : Endpoint n, d.Connected u v ↔ e.Connected u v) : d = e := by
  apply Diagram.ext
  funext x
  obtain ⟨u, rfl⟩ := boundary_surjective x
  have hd : d.Connected u (d.rowMate u) := Or.inr ((d.rowMate_eq_iff_paired _ _).1 rfl)
  rcases (h _ _).1 hd with hu | he
  · exact False.elim (d.rowMate_no_fixed u hu.symm)
  · exact (d.boundary_rowMate u).symm.trans he.symm

end Diagram
end MonoidProduct.Jones
