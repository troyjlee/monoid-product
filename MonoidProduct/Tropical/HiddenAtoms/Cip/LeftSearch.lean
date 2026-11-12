import MonoidProduct.Tropical.HiddenAtoms.Cip.Search
import MonoidProduct.Tropical.HiddenAtoms.Reflect

set_option linter.style.header false

/-!
# Hidden colored inversion: the left extension of a band

`hid:cip` (`square-root-products-and-optimization.tex`, "Canonical compatible
bands"): after the maximal right extension `[s, v)`, hold `v` fixed and extend left
as far as compatibility allows, to `bandL a v x`.  Compatibility ignores the atom
order, so this is the radius search of the reflected partition (`Partition.reflect`,
ticks `p ↦ N - p`, `N = lo + hi`) from the tick `N - v`, with the accepted prefix of
mass `v - s` and right end `N - a`; the records of the reflected atoms are those of
the original atoms (`rrec`).  The reflected partition reads the original physical
input and its locator has the same coefficient (`HasLocator.reflect`).

* `rrec_reflect_locate`: the reflected atom of `t` carries the record of `t`.
* `compat_reflect`: compatibility of reflected intervals.
* `rprom_of_lprom`: the promise of a left search is a reflected radius promise.
* `rad_reflect`: the reflected radius end is `N - bandL a v x`.
* `ovR_reflect`: the reflected overshoot charge is `ovL a v x`.
* `lout_eq_of_rout_eq`: the reflected search result determines `lout`.
* `hasProfile_lsearch`: the left search has clean cost `cr c (√(v - w) + ovL)`,
  `w = bandL a v x`; the reflected overshoot charge is `ovL`.
* `lsearch_det`: the transcript determines the band's left end and the left guard
  (`lout`).
-/

namespace MonoidProduct.HiddenAtoms.Cip

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.Tropical.ExactHistory
open MonoidProduct.HiddenAtoms.NeighborOr (State valid rank subStarts)
open MonoidProduct.ColoredInversion (CRecord)

variable {X P : Type} (A : Partition X P) (rec : ℕ × ℕ × P → CRecord ℝ)

/-- The records of the reflected partition: a reflected atom `[N - t, N - s)` carries
the record of the original atom `[s, t)`. -/
def rrec : ℕ × ℕ × P → CRecord ℝ := fun w => rec (A.lo + A.hi - w.2.1, A.lo + A.hi - w.1, w.2.2)

/-- **The left search transcript** for the band ending at `v` from the compatible
prefix `[s, v)`, with left end `a`. -/
noncomputable def lsearch (s v a : ℕ) (x : X) : (Trop × Trop) × List (Entry P) :=
  rsearch A.reflect (rrec A rec) (A.lo + A.hi - v) (v - s) (A.lo + A.hi - a) x

/-- **The promise of a left search**: `s`, `v`, `a` are boundaries, `a ≤ s < v`, and
`[s, v)` is compatible. -/
def LProm (s v a : ℕ) (x : X) : Prop :=
  s ∈ A.bd x ∧ v ∈ A.bd x ∧ a ∈ A.bd x ∧ a ≤ s ∧ s < v ∧ Compat A rec x s v

noncomputable instance (s v a : ℕ) : DecidablePred (LProm A rec s v a) := Classical.decPred _

variable {A rec}

/-! ## Translation to the reflected partition -/

/-- **The record identity**: the reflected atom `[N - stop x t, N - t)` carries the
record of the atom starting at `t`. -/
theorem rrec_reflect_locate {x : X} {t : ℕ} (ht : t ∈ A.starts x) :
    rrec A rec (A.reflect.locate x (A.lo + A.hi - A.stop x t)) = rec (A.locate x t) := by
  obtain ⟨htb, hth⟩ := mem_starts.1 ht
  have hle : A.stop x t ≤ A.hi := stop_le_hi
  rw [reflect_locate_of_mem_starts ht]
  simp only [rrec, locate, start_of_mem htb]
  rw [show A.lo + A.hi - (A.lo + A.hi - t) = t by omega,
    show A.lo + A.hi - (A.lo + A.hi - A.stop x t) = A.stop x t by omega]

/-- **Compatibility of reflected intervals**: for boundaries `p ≤ q`, the reflected
interval `[N - q, N - p)` is compatible exactly when `[p, q)` is. -/
theorem compat_reflect {x : X} {p q : ℕ} (hp : p ∈ A.bd x) (hq : q ∈ A.bd x) (hpq : p ≤ q) :
    Compat A.reflect (rrec A rec) x (A.lo + A.hi - q) (A.lo + A.hi - p) ↔
      Compat A rec x p q := by
  unfold Compat
  rw [reflect_subStarts (show valid A (p, q) x from ⟨hpq, hp, hq⟩)]
  simp only [forall_mem_image]
  refine forall₂_congr fun t ht => forall₂_congr fun t' ht' => ?_
  rw [rrec_reflect_locate (mem_filter.1 ht).1, rrec_reflect_locate (mem_filter.1 ht').1]

/-- The promise of a left search is a promise of the reflected radius search. -/
theorem rprom_of_lprom {s v a : ℕ} {x : X} (h : LProm A rec s v a x) :
    RProm A.reflect (rrec A rec) (A.lo + A.hi - v) (v - s) (A.lo + A.hi - a) x := by
  obtain ⟨hs, hv, ha, has, hsv, hc⟩ := h
  have hvN := le_hi_of_mem hv
  have hsN : A.lo + A.hi - v + (v - s) = A.lo + A.hi - s := by omega
  refine ⟨sub_mem_reflect_bd hv, hsN ▸ sub_mem_reflect_bd hs, sub_mem_reflect_bd ha, by omega,
    by omega, ?_⟩
  rw [hsN]
  exact (compat_reflect hs hv hsv.le).2 hc

/-- Under the promise, the band's left end lies at or below `s`. -/
theorem bandL_le_of_lprom {s v a : ℕ} {x : X} (h : LProm A rec s v a x) :
    bandL A rec a v x ≤ s :=
  bandL_le h.1 h.2.2.2.1 h.2.2.2.2.1.le h.2.2.2.2.2

/-- **The reflected radius end** is the mirror image of the band's left end. -/
theorem rad_reflect {s v a : ℕ} {x : X} (h : LProm A rec s v a x) :
    rad A.reflect (rrec A rec) (A.lo + A.hi - a) x (A.lo + A.hi - v) =
      A.lo + A.hi - bandL A rec a v x := by
  have hws := bandL_le_of_lprom h
  obtain ⟨-, hv, ha, has, hsv, -⟩ := h
  have hvN := le_hi_of_mem hv
  obtain ⟨haw, hwv, hw, hwc⟩ := bandL_spec (rec := rec) hv (has.trans hsv.le)
  obtain ⟨h1, h2, h3, h4⟩ := rad_spec (A := A.reflect) (rec := rrec A rec) (x := x)
    (sub_mem_reflect_bd hv) (sub_mem_reflect_bd ha) (by omega)
  obtain ⟨h5, h6⟩ := mem_reflect_bd.1 h3
  apply le_antisymm
  · have h4' : Compat A.reflect (rrec A rec) x (A.lo + A.hi - v)
        (A.lo + A.hi - (A.lo + A.hi -
          rad A.reflect (rrec A rec) (A.lo + A.hi - a) x (A.lo + A.hi - v))) := by
      rwa [show A.lo + A.hi - (A.lo + A.hi -
        rad A.reflect (rrec A rec) (A.lo + A.hi - a) x (A.lo + A.hi - v)) =
          rad A.reflect (rrec A rec) (A.lo + A.hi - a) x (A.lo + A.hi - v) by omega]
    have := bandL_le (a := a) h6 (by omega) (by omega) ((compat_reflect h6 hv (by omega)).1 h4')
    omega
  · exact le_rad (sub_mem_reflect_bd hw) (by omega) (by omega) ((compat_reflect hw hv hwv).2 hwc)

/-- **The reflected overshoot charge** is the left overshoot charge. -/
theorem ovR_reflect {s v a : ℕ} {x : X} (h : LProm A rec s v a x) :
    ovR A.reflect (rrec A rec) (A.lo + A.hi - a) x (A.lo + A.hi - v) = ovL A rec a v x := by
  have hr := rad_reflect h
  have hws := bandL_le_of_lprom h
  obtain ⟨-, hv, ha, has, hsv, -⟩ := h
  have hvN := le_hi_of_mem hv
  have haL := lo_le_of_mem ha
  have haw := (bandL_spec (rec := rec) hv (has.trans hsv.le)).1
  unfold ovR ovL
  rw [hr]
  by_cases hlt : a < bandL A rec a v x
  · have hq : A.lo + A.hi - 1 - min (A.lo + A.hi - v +
        2 * (A.lo + A.hi - bandL A rec a v x - (A.lo + A.hi - v)) - 1) (A.lo + A.hi - a - 1) =
        max (v - 2 * (v - bandL A rec a v x)) a := by
      rw [min_def, max_def]
      split_ifs <;> omega
    rw [ite_eq_left (by omega), ite_eq_left hlt, reflect_mass (by rw [min_def]; split_ifs <;> omega)
      (by rw [min_def]; split_ifs <;> omega), hq]
  · rw [ite_eq_right (by omega), ite_eq_right hlt]

/-- **The guard translation**: the reflected search result determines the left search
result. -/
theorem lout_eq_of_rout_eq {s v a : ℕ} {x y : X} (hx : LProm A rec s v a x)
    (hy : LProm A rec s v a y)
    (h : rout A.reflect (rrec A rec) (A.lo + A.hi - a) x (A.lo + A.hi - v) =
      rout A.reflect (rrec A rec) (A.lo + A.hi - a) y (A.lo + A.hi - v)) :
    lout A rec a v x = lout A rec a v y := by
  have hrx := rad_reflect hx
  have hry := rad_reflect hy
  obtain ⟨-, hv, ha, has, hsv, -⟩ := hx
  obtain ⟨-, hv', ha', -, -, -⟩ := hy
  have hvN := le_hi_of_mem hv
  have haL := lo_le_of_mem ha
  have hwx := (bandL_spec (rec := rec) hv (has.trans hsv.le)).2.1
  have hwy := (bandL_spec (rec := rec) hv' (has.trans hsv.le)).2.1
  unfold rout at h
  rw [hrx, hry] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hw : bandL A rec a v x = bandL A rec a v y := by omega
  unfold lout
  rw [← hw] at h2 ⊢
  by_cases hlt : a < bandL A rec a v x
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), Option.some.injEq,
      reflect_locate (by omega) (by omega), reflect_locate (by omega) (by omega),
      show A.lo + A.hi - 1 - (A.lo + A.hi - bandL A rec a v x) = bandL A rec a v x - 1 by omega]
      at h2
    rw [ite_eq_left hlt, ite_eq_left hlt]
    simp only [Prod.mk.injEq] at h2
    obtain ⟨h3, h4, h5⟩ := h2
    have := stop_le_hi (A := A) (x := x) (p := bandL A rec a v x - 1)
    have := stop_le_hi (A := A) (x := y) (p := bandL A rec a v x - 1)
    have := start_le_self (A := A) (x := x) (p := bandL A rec a v x - 1)
    have := start_le_self (A := A) (x := y) (p := bandL A rec a v x - 1)
    have e1 : A.stop x (bandL A rec a v x - 1) = A.stop y (bandL A rec a v x - 1) := by omega
    have e2 : A.start x (bandL A rec a v x - 1) = A.start y (bandL A rec a v x - 1) := by omega
    simp only [locate]
    rw [h5, e1, e2]
  · rw [ite_eq_right hlt, ite_eq_right hlt]

variable {I S : Type} [Fintype I] [DecidableEq S] [Fintype X] [DecidableEq P]

/-- **The left search** has clean cost `cr c (√(v - bandL a v x) + ovL a v x)`. -/
theorem hasProfile_lsearch {read : X → I → S} {c : ℝ} (hloc : A.HasLocator read c) (hc : 0 ≤ c)
    (s v a : ℕ) :
    HasProfile (fun x : {x // LProm A rec s v a x} => read x.1) (fun x => lsearch A rec s v a x.1)
      (fun x => cr * c * (Real.sqrt ((v - bandL A rec a v x.1 : ℕ) : ℝ) + ovL A rec a v x.1)) := by
  classical
  refine ((hasProfile_rsearch hloc.reflect hc (A.lo + A.hi - v) (v - s) (A.lo + A.hi - a)).comap
    fun x : {x // LProm A rec s v a x} =>
      (⟨x.1, rprom_of_lprom x.2⟩ :
        {x // RProm A.reflect (rrec A rec) (A.lo + A.hi - v) (v - s) (A.lo + A.hi - a) x})).mono
    fun x => le_of_eq ?_
  dsimp only
  have hws := bandL_le_of_lprom x.2
  have hvN := le_hi_of_mem x.2.2.1
  rw [rad_reflect x.2, ovR_reflect x.2,
    show A.lo + A.hi - bandL A rec a v x.1 - (A.lo + A.hi - v) = v - bandL A rec a v x.1 by
      have := x.2.2.2.2.2.1
      omega]

omit [Fintype X] [DecidableEq P] in
/-- **The transcript determines the band's left end and the left guard.** -/
theorem lsearch_det {s v a : ℕ} {x y : X} (hx : LProm A rec s v a x) (hy : LProm A rec s v a y)
    (h : lsearch A rec s v a x = lsearch A rec s v a y) : lout A rec a v x = lout A rec a v y :=
  lout_eq_of_rout_eq hx hy (rsearch_det (rprom_of_lprom hx) (rprom_of_lprom hy) h)

end MonoidProduct.HiddenAtoms.Cip
