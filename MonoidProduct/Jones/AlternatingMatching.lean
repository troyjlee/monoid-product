/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Boundary matching from two involutions

The first involution pairs string endpoints and has no fixed points. The
second identifies glued endpoints; its fixed points are external endpoints.
This finite alternating graph retains parallel edges in separate colors.
-/

namespace MonoidProduct.Jones.AlternatingMatching
open Function

variable {α : Type*} [Finite α] (s t : α → α)
variable (hs : Involutive s) (ht : Involutive t)

/-- One forward alternating step: glue first, then follow a string. -/
def step : α → α := s ∘ t

include hs ht

omit [Finite α] in
private theorem step_injective : Injective (step s t) := hs.injective.comp ht.injective

omit [Finite α] in
private theorem reflection_t (a : α) : step s t (t (step s t a)) = t a := by
  dsimp only [step, comp_apply]
  rw [ht, hs]

omit [Finite α] in
private theorem reflection_s (a : α) : step s t (s (step s t a)) = s a := by
  dsimp only [step, comp_apply]
  rw [hs, ht]

omit hs ht [Finite α] in
private theorem reflected_iterate (r f : α → α)
    (h : ∀ a, f (r (f a)) = r a) (k : ℕ) (a : α) :
    f^[k] (r (f^[k] a)) = r a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply, iterate_succ_apply']
    rw [h]
    exact ih

private theorem period_pos (x : α) : 0 < minimalPeriod (step s t) x :=
  minimalPeriod_pos_of_mem_periodicPts ((step_injective s t hs ht).mem_periodicPts x)

omit [Finite α] in
private theorem fixed_t_iff_periodic (x : α) (hx : t x = x) (k : ℕ) :
    t ((step s t)^[k] x) = (step s t)^[k] x ↔
      (step s t)^[2 * k] x = x := by
  have hr := reflected_iterate t (step s t) (reflection_t s t hs ht) k x
  rw [hx] at hr
  constructor
  · intro h
    rw [h, ← iterate_add_apply, ← two_mul] at hr
    exact hr
  · intro h
    apply (step_injective s t hs ht).iterate k
    rw [hr, ← iterate_add_apply, ← two_mul, h]

/-- The alternating orbit of any external endpoint has even length. The
fixed-point-free string involution rules out the midpoint of an odd cycle. -/
theorem period_even (hfree : ∀ a, s a ≠ a) (x : α) (hx : t x = x) :
    Even (minimalPeriod (step s t) x) := by
  let f := step s t
  let p := minimalPeriod f x
  have hp : 0 < p := period_pos s t hs ht x
  have hperiod : f^[p] x = x := iterate_minimalPeriod (f := f) (x := x)
  by_contra heven
  change ¬Even p at heven
  have hodd : p % 2 = 1 := by
    have := Nat.mod_lt p (by omega : 0 < 2)
    rw [Nat.even_iff] at heven
    omega
  let k := p / 2 + 1
  have hk : 2 * k = p + 1 := by omega
  have hpow : f^[2 * k] x = f x := by
    rw [hk, iterate_succ_apply', hperiod]
  have hr := reflected_iterate s f (reflection_s s t hs ht) k x
  have hsx : s x = f x := by simp [f, step, hx]
  have hfix : s (f^[k] x) = f^[k] x := by
    apply (step_injective s t hs ht).iterate k
    rw [hr, ← iterate_add_apply, ← two_mul, hpow, hsx]
  exact hfree _ hfix

private def InOrbit (x y : α) : Prop := ∃ k : ℕ, (step s t)^[k] x = y

private theorem orbit_step_iff (x y : α) :
    InOrbit s t x (step s t y) ↔ InOrbit s t x y := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      have hp := period_pos s t hs ht x
      refine ⟨minimalPeriod (step s t) x - 1, ?_⟩
      apply step_injective s t hs ht
      rw [← iterate_succ_apply' (step s t) (minimalPeriod (step s t) x - 1) x,
        Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), iterate_minimalPeriod]
      exact hk
    | succ k =>
      refine ⟨k, (step_injective s t hs ht) ?_⟩
      simpa only [iterate_succ_apply'] using hk
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, iterate_succ_apply' _ _ _⟩

private theorem orbit_t (x : α) (hx : t x = x) {y : α} (hy : InOrbit s t x y) :
    InOrbit s t x (t y) := by
  obtain ⟨k, rfl⟩ := hy
  induction k with
  | zero => exact ⟨0, by simp only [iterate_zero_apply, hx]⟩
  | succ k ih =>
    apply (orbit_step_iff s t hs ht x _).1
    rw [iterate_succ_apply', reflection_t s t hs ht]
    exact ih

private theorem orbit_s (x : α) (hx : t x = x) {y : α} (hy : InOrbit s t x y) :
    InOrbit s t x (s y) := by
  have h := (orbit_step_iff s t hs ht x (t y)).2 (orbit_t s t hs ht x hx hy)
  simpa only [step, comp_apply, ht y] using h

/-- The two colors of edges: string pairing or gluing identification. -/
def Edge (a b : α) : Prop := s a = b ∨ t a = b

/-- Connectivity in the finite, two-colored alternating graph. -/
def Connected (a b : α) : Prop := Relation.EqvGen (Edge s t) a b

private theorem connected_in_orbit (x : α) (hx : t x = x) {y : α}
    (h : Connected s t x y) : InOrbit s t x y := by
  have hmem : ∀ a b, Connected s t a b → (InOrbit s t x a ↔ InOrbit s t x b) := by
    intro a b hab
    induction hab with
    | rel a b h =>
      rcases h with h | h
      · subst b
        exact ⟨orbit_s s t hs ht x hx, fun h => by
          simpa only [hs a] using orbit_s s t hs ht x hx h⟩
      · subst b
        exact ⟨orbit_t s t hs ht x hx, fun h => by
          simpa only [ht a] using orbit_t s t hs ht x hx h⟩
    | refl => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (hmem x y h).1 ⟨0, rfl⟩

omit hs ht [Finite α] in
private theorem iterate_connected (x : α) (k : ℕ) :
    Connected s t x ((step s t)^[k] x) := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    rw [iterate_succ_apply']
    exact .trans _ _ _ ih (.trans _ _ _ (.rel _ _ (Or.inr rfl))
      (.rel _ _ (Or.inl rfl)))

private theorem fixed_t_orbit_index (x : α) (hx : t x = x) {k : ℕ}
    (hk : k < minimalPeriod (step s t) x)
    (hfixed : t ((step s t)^[k] x) = (step s t)^[k] x) :
    k = 0 ∨ 2 * k = minimalPeriod (step s t) x := by
  have hdiv : minimalPeriod (step s t) x ∣ 2 * k :=
    (isPeriodicPt_iff_minimalPeriod_dvd).1
      ((fixed_t_iff_periodic s t hs ht x hx k).1 hfixed)
  by_cases hz : k = 0
  · exact Or.inl hz
  · right
    obtain ⟨q, hq⟩ := hdiv
    have hp := period_pos s t hs ht x
    have hqpos : 0 < q := by
      by_contra hn
      have hqz : q = 0 := by omega
      rw [hqz, Nat.mul_zero] at hq
      omega
    have hqsmall : q < 2 := by nlinarith
    have : q = 1 := by omega
    simpa [this] using hq

/-- Each external endpoint has exactly one distinct external endpoint in its
connected component. Interior cycles have no external endpoints and therefore
cannot absorb a path started at the boundary. -/
theorem existsUnique_boundary_partner (hfree : ∀ a, s a ≠ a)
    (x : α) (hx : t x = x) :
    ∃! y, y ≠ x ∧ t y = y ∧ Connected s t x y := by
  let f := step s t
  let p := minimalPeriod f x
  have hp : 0 < p := period_pos s t hs ht x
  obtain ⟨k, hk⟩ := period_even s t hs ht hfree x hx
  have hpk : p = 2 * k := by simpa only [two_mul] using hk
  have hkpos : 0 < k := by omega
  have hklt : k < p := by omega
  refine ⟨f^[k] x, ⟨?_, ?_, iterate_connected s t x k⟩, ?_⟩
  · intro heq
    have heq' : f^[k] x = f^[0] x := heq
    have := (iterate_eq_iterate_iff_of_lt_minimalPeriod hklt hp).1 heq'
    omega
  · apply (fixed_t_iff_periodic s t hs ht x hx k).2
    rw [← hpk]
    exact iterate_minimalPeriod (f := f) (x := x)
  · intro y hy
    obtain ⟨j, hj⟩ := connected_in_orbit s t hs ht x hx hy.2.2
    let i := j % p
    have hi : i < p := Nat.mod_lt j hp
    have hiy : f^[i] x = y := (iterate_mod_minimalPeriod_eq).trans hj
    have hf : t (f^[i] x) = f^[i] x := by rw [hiy]; exact hy.2.1
    rcases fixed_t_orbit_index s t hs ht x hx hi hf with hz | heq
    · have : y = x := by rw [← hiy, hz]; rfl
      exact False.elim (hy.1 this)
    · have hik : i = k := by omega
      rw [← hiy, hik]

end MonoidProduct.Jones.AlternatingMatching
