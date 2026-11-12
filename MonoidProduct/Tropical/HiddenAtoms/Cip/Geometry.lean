import MonoidProduct.Tropical.HiddenAtoms.Cip.Semantics
import MonoidProduct.Tropical.HiddenAtoms.NeighborOr.Preparation

set_option linter.style.header false

/-!
# Hidden colored inversion: the potential

The potential `Φ = ∑ d_s √R_s` of `hid:cip` (`square-root-products-and-optimization.tex`,
`hid:phi`, `hid:phibounds`, `hid:weightedloss`).

* `phi_nonneg`, `phi_le` (`Φ ≤ L^{3/2}`), `pow_le_phi` (`∑ d^{3/2} ≤ Φ`).
* `phi_restrict`: restriction to whole-atom subintervals can only decrease the
  retained radii, so the potentials of the two children of an erasure add up to at
  most the parent potential.
* `phi_loss`: the weighted potential loss of a guarded band of mass `d`,
  `Φ ≤ Φ_- + Φ_+ + 2 d √L`.  Right-child radii are unchanged; a left atom whose
  prefix enters the band stops before the band's right end (the blue left guard and
  a red value of the band below it are incompatible), and the upper-endpoint Riemann
  sum of `u^{-1/2}` bounds the left loss by `d √L`; the band's own atoms contribute
  at most `d √L`.
* `band_contract`, `band_large`: a band containing a middle-quarter pivot leaves
  children of mass at most `3L/4`, and of mass at least `L/4` when `8 d ≤ L`.
-/

namespace MonoidProduct.HiddenAtoms.Cip

open Finset MonoidProduct.HiddenAtoms.Partition
open MonoidProduct.HiddenAtoms.NeighborOr (State valid rank subStarts qLen pivot mem_subStarts)
open MonoidProduct.ColoredInversion (CRecord)

variable {X P : Type} {A : Partition X P} {rec : ℕ × ℕ × P → CRecord ℝ} {x : X} {u : State}

/-! ## Whole-atom pieces of a subhost -/

open Classical in
/-- The radius end is at most the right end. -/
theorem rad_le (b s : ℕ) : rad A rec b x s ≤ b :=
  Finset.sup_le fun _ he => (mem_filter.1 he).2.2.1

/-- The radius of an atom of the subhost is at most the subhost mass. -/
theorem rad_sub_le {s : ℕ} (hs : s ∈ subStarts A x u) : rad A rec u.2 x s - s ≤ rank u := by
  have h1 := (mem_subStarts.1 hs).2.1
  have h2 := rad_le (A := A) (rec := rec) (x := x) u.2 s
  unfold rank
  omega

theorem subStarts_mono {a b : ℕ} (ha : u.1 ≤ a) (hb : b ≤ u.2) :
    subStarts A x (a, b) ⊆ subStarts A x u := fun t ht => by
  obtain ⟨h0, h1, h2⟩ := mem_subStarts.1 ht
  exact mem_subStarts.2 ⟨h0, ha.trans h1, lt_of_lt_of_le h2 hb⟩

theorem disjoint_subStarts {a m m' b : ℕ} (h : m ≤ m') :
    Disjoint (subStarts A x (a, m)) (subStarts A x (m', b)) :=
  disjoint_left.2 fun t ht ht' => by
    have h1 := (mem_subStarts.1 ht).2.2
    have h2 := (mem_subStarts.1 ht').2.1
    dsimp only at h1 h2
    omega

theorem subStarts_append {m : ℕ} (h1 : u.1 ≤ m) (h2 : m ≤ u.2) :
    subStarts A x u = subStarts A x (u.1, m) ∪ subStarts A x (m, u.2) := by
  ext t
  simp only [mem_union, mem_subStarts]
  constructor
  · rintro ⟨h0, ht1, ht2⟩
    by_cases htm : t < m
    · exact Or.inl ⟨h0, ht1, htm⟩
    · exact Or.inr ⟨h0, not_lt.1 htm, ht2⟩
  · rintro (⟨h0, ht1, ht2⟩ | ⟨h0, ht1, ht2⟩)
    · exact ⟨h0, ht1, ht2.trans_le h2⟩
    · exact ⟨h0, h1.trans ht1, ht2⟩

theorem sum_subStarts_append {M : Type*} [AddCommMonoid M] (f : ℕ → M) {m : ℕ}
    (h1 : u.1 ≤ m) (h2 : m ≤ u.2) :
    ∑ t ∈ subStarts A x u, f t =
      ∑ t ∈ subStarts A x (u.1, m), f t + ∑ t ∈ subStarts A x (m, u.2), f t := by
  rw [subStarts_append h1 h2, sum_union (disjoint_subStarts le_rfl)]

/-- **Ticks against atoms**: a sum over the ticks of a subhost is the sum over its atoms
of the sums over their ticks. -/
theorem sum_Ico_fiber (hv : valid A u x) (G : ℕ → ℝ) :
    ∑ p ∈ Ico u.1 u.2, G p = ∑ s ∈ subStarts A x u, ∑ p ∈ Ico s (A.stop x s), G p := by
  have hlo := lo_le_of_mem hv.2.1
  have hhi := le_hi_of_mem hv.2.2
  have hmaps : ∀ p ∈ Ico u.1 u.2, A.start x p ∈ subStarts A x u := by
    intro p hp
    rw [mem_Ico] at hp
    refine mem_filter.2 ⟨mem_starts.2 ⟨start_mem (hlo.trans hp.1), ?_⟩, le_start hv.2.1 hp.1, ?_⟩
    · exact start_le_self.trans_lt (hp.2.trans_le hhi)
    · exact start_le_self.trans_lt hp.2
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨hs0, hs1, hs2⟩ := mem_filter.1 hs
  have hst := stop_le (p := s) hv.2.2 hs2
  have hfib : {p ∈ Ico u.1 u.2 | A.start x p = s} = Ico s (A.stop x s) := by
    ext p
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact (start_eq_iff hs0).1 ⟨⟨hlo.trans h1, h2.trans_le hhi⟩, h3⟩
    · intro hp
      exact ⟨⟨hs1.trans hp.1, hp.2.trans_le hst⟩, ((start_eq_iff hs0).2 hp).2⟩
  rw [hfib]

/-- **Telescoping over the atoms** of a subhost. -/
theorem sum_subStarts_telescope (hv : valid A u x) (F : ℕ → ℝ) :
    ∑ t ∈ subStarts A x u, (F (A.stop x t) - F t) = F u.2 - F u.1 := by
  rw [← sum_Ico_sub F hv.1, sum_Ico_fiber hv]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨⟨-, hth⟩, -, -⟩ := mem_subStarts.1 ht
  rw [sum_Ico_sub F (lt_stop hth).le]

/-- The polynomial core of the left loss bound. -/
theorem key_ineq {p q r : ℝ} (hpq : p ≤ q) (hqr : q ≤ r) :
    (q ^ 2 - p ^ 2) * (r - q) ≤ (r ^ 2 - q ^ 2) * (q - p) := by
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hpq) (sub_nonneg.2 hqr))
    (sub_nonneg.2 (hpq.trans hqr))]

/-- `(b - a) (√c - √b) ≤ (c - b) (√b - √a)` for `0 ≤ a ≤ b ≤ c`. -/
theorem sqrt_loss {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    (b - a) * (Real.sqrt c - Real.sqrt b) ≤ (c - b) * (Real.sqrt b - Real.sqrt a) := by
  have h := key_ineq (Real.sqrt_le_sqrt hab) (Real.sqrt_le_sqrt hbc)
  rwa [Real.sq_sqrt ha, Real.sq_sqrt (ha.trans hab), Real.sq_sqrt ((ha.trans hab).trans hbc)]
    at h

/-! ## The potential -/

theorem phi_nonneg (u : State) : 0 ≤ phi A rec x u :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

theorem phi_le (hu : valid A u x) : phi A rec x u ≤ (rank u : ℝ) * Real.sqrt (rank u) := by
  calc phi A rec x u ≤ ∑ s ∈ subStarts A x u, (A.mass x s : ℝ) * Real.sqrt (rank u) :=
        sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by exact_mod_cast rad_sub_le hs)) (Nat.cast_nonneg _)
    _ = (rank u : ℝ) * Real.sqrt (rank u) := by
        rw [← sum_mul, ← Nat.cast_sum, NeighborOr.sum_mass_subStarts hu]

theorem pow_le_phi (hu : valid A u x) :
    ∑ s ∈ subStarts A x u, (A.mass x s : ℝ) * Real.sqrt (A.mass x s) ≤ phi A rec x u := by
  refine sum_le_sum fun s hs =>
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Nat.cast_nonneg _)
  obtain ⟨⟨hsb, -⟩, -, hs2⟩ := mem_subStarts.1 hs
  have h := stop_le_rad (rec := rec) hsb hu.2.2 hs2
  rw [mass_of_mem hsb]
  exact_mod_cast Nat.sub_le_sub_right h s

/-- **Restriction monotonicity** of the potential. -/
theorem phi_restrict (hu : valid A u x) {w v : ℕ} (hw : w ∈ A.bd x)
    (haw : u.1 ≤ w) (hwv : w ≤ v) (hvb : v ≤ u.2) :
    phi A rec x (u.1, w) + phi A rec x (v, u.2) ≤ phi A rec x u := by
  set f : ℕ → ℝ := fun t => (A.mass x t : ℝ) * Real.sqrt ((rad A rec u.2 x t - t : ℕ) : ℝ)
  have hphi : phi A rec x u = ∑ t ∈ subStarts A x u, f t := rfl
  have hR : phi A rec x (v, u.2) = ∑ t ∈ subStarts A x (v, u.2), f t := rfl
  have hL : phi A rec x (u.1, w) ≤ ∑ t ∈ subStarts A x (u.1, w), f t := by
    refine sum_le_sum fun t ht =>
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Nat.cast_nonneg _)
    obtain ⟨⟨htb, -⟩, -, ht2⟩ := mem_subStarts.1 ht
    dsimp only at ht2 ⊢
    rw [rad_cap htb hw hu.2.2 ht2 (hwv.trans hvb)]
    exact_mod_cast Nat.sub_le_sub_right (min_le_left _ _) t
  have h1 := sum_subStarts_append (A := A) (x := x) f haw (hwv.trans hvb)
  have h2 := sum_subStarts_append (A := A) (x := x) (u := (w, u.2)) f hwv hvb
  dsimp only at h2
  have hB : 0 ≤ ∑ t ∈ subStarts A x (w, v), f t :=
    sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  linarith

/-- **The weighted potential loss** of an erased band (`hid:weightedloss`). -/
theorem phi_loss (hu : valid A u x) {s : ℕ} (hs : s ∈ subStarts A x u) {w v : ℕ}
    (h : classify A rec u x s = .erase w v) :
    phi A rec x u - 2 * ((v - w : ℕ) : ℝ) * Real.sqrt (rank u) ≤
      phi A rec x (u.1, w) + phi A rec x (v, u.2) := by
  obtain ⟨-, -, haw, hws, hsv, hvb, hwb, hvb', -, -⟩ := classify_erase hu hs h
  obtain ⟨⟨-, hsh⟩, -, -⟩ := mem_subStarts.1 hs
  have hwv : w ≤ v := hws.trans ((lt_stop hsh).le.trans hsv)
  set f : ℕ → ℝ := fun t => (A.mass x t : ℝ) * Real.sqrt ((rad A rec u.2 x t - t : ℕ) : ℝ)
    with hf
  have hphi : phi A rec x u = ∑ t ∈ subStarts A x u, f t := rfl
  have hR : phi A rec x (v, u.2) = ∑ t ∈ subStarts A x (v, u.2), f t := rfl
  have h1 := sum_subStarts_append (A := A) (x := x) f haw (hwv.trans hvb)
  have h2 := sum_subStarts_append (A := A) (x := x) (u := (w, u.2)) f hwv hvb
  dsimp only at h2
  -- the band: each radius is at most `L`, and the band has mass `v - w`
  have hband : ∑ t ∈ subStarts A x (w, v), f t ≤ ((v - w : ℕ) : ℝ) * Real.sqrt (rank u) := by
    calc ∑ t ∈ subStarts A x (w, v), f t ≤
          ∑ t ∈ subStarts A x (w, v), (A.mass x t : ℝ) * Real.sqrt (rank u) :=
          sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (by exact_mod_cast rad_sub_le (subStarts_mono haw hvb ht)))
            (Nat.cast_nonneg _)
      _ = ((v - w : ℕ) : ℝ) * Real.sqrt (rank u) := by
          rw [← sum_mul, ← Nat.cast_sum, NeighborOr.sum_mass_subStarts ⟨hwv, hwb, hvb'⟩]
          rfl
  -- a left atom whose prefix enters the band stops by `v`: the blue left guard and a red
  -- value of the band below it are incompatible
  have hA : ∀ t ∈ subStarts A x (u.1, w), rad A rec u.2 x t ≤ v := by
    intro t ht
    obtain ⟨⟨htb, -⟩, ht1, ht2⟩ := mem_subStarts.1 ht
    dsimp only at ht1 ht2
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨β, hβ, s', hs', α, hα, hαβ⟩ := left_guard_blue hu hs h (ht1.trans_lt ht2)
    obtain ⟨-, -, -, hct⟩ := rad_spec (rec := rec) htb hu.2.2 (ht2.trans_le (hwv.trans hvb))
    have hlo : A.lo ≤ w - 1 := (lo_le_of_mem htb).trans (by omega)
    have hg1 : t ≤ A.start x (w - 1) := le_start htb (by omega)
    have hg2 : A.start x (w - 1) ≤ w - 1 := start_le_self
    have hwh := le_hi_of_mem hwb
    have hg : A.start x (w - 1) ∈ subStarts A x (t, rad A rec u.2 x t) :=
      mem_subStarts.2 ⟨⟨start_mem hlo, by omega⟩, hg1, by dsimp only; omega⟩
    obtain ⟨hs'0, hs'1, hs'2⟩ := mem_subStarts.1 hs'
    dsimp only at hs'1 hs'2
    have hs'' : s' ∈ subStarts A x (t, rad A rec u.2 x t) :=
      mem_subStarts.2 ⟨hs'0, by dsimp only; omega, by dsimp only; omega⟩
    exact absurd (hct s' hs'' _ hg α β hα hβ) (not_le.2 hαβ)
  -- the loss of a left atom is at most `(v - w) (√(w - t) - √(w - stop t))`
  have hterm : ∀ t ∈ subStarts A x (u.1, w), f t ≤
      (A.mass x t : ℝ) * Real.sqrt ((rad A rec w x t - t : ℕ) : ℝ) +
        ((v - w : ℕ) : ℝ) *
          (Real.sqrt ((w - t : ℕ) : ℝ) - Real.sqrt ((w - A.stop x t : ℕ) : ℝ)) := by
    intro t ht
    have hAt := hA t ht
    obtain ⟨⟨htb, hth⟩, -, ht2⟩ := mem_subStarts.1 ht
    dsimp only at ht2
    have hst : A.stop x t ≤ w := stop_le hwb ht2
    have hts : t < A.stop x t := lt_stop hth
    have hcap := rad_cap (rec := rec) htb hwb hu.2.2 ht2 (hwv.trans hvb)
    have hmono : Real.sqrt ((w - A.stop x t : ℕ) : ℝ) ≤ Real.sqrt ((w - t : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : w - A.stop x t ≤ w - t))
    simp only [hf]
    rcases le_or_gt (rad A rec u.2 x t) w with hle | hgt
    · rw [hcap, min_eq_left hle]
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (v - w)) (sub_nonneg.2 hmono)
      linarith
    · rw [hcap, min_eq_right hgt.le]
      have hr : Real.sqrt ((rad A rec u.2 x t - t : ℕ) : ℝ) ≤ Real.sqrt ((v - t : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : rad A rec u.2 x t - t ≤ v - t))
      have hl := sqrt_loss (b := ((w - t : ℕ) : ℝ)) (c := ((v - t : ℕ) : ℝ))
        (Nat.cast_nonneg (α := ℝ) (w - A.stop x t))
        (by exact_mod_cast (by omega : w - A.stop x t ≤ w - t))
        (by exact_mod_cast (by omega : w - t ≤ v - t))
      have e1 : ((w - t : ℕ) : ℝ) - ((w - A.stop x t : ℕ) : ℝ) = (A.mass x t : ℝ) := by
        rw [mass_of_mem htb, (by omega : w - t = (w - A.stop x t) + (A.stop x t - t)),
          Nat.cast_add]
        ring
      have e2 : ((v - t : ℕ) : ℝ) - ((w - t : ℕ) : ℝ) = ((v - w : ℕ) : ℝ) := by
        rw [(by omega : v - t = (v - w) + (w - t)), Nat.cast_add]
        ring
      rw [e1, e2] at hl
      have := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) (A.mass x t))
      linarith
  -- summing the left losses telescopes to `(v - w) √(w - a) ≤ (v - w) √L`
  have hleft : ∑ t ∈ subStarts A x (u.1, w), f t ≤
      phi A rec x (u.1, w) + ((v - w : ℕ) : ℝ) * Real.sqrt (rank u) := by
    have htel := sum_subStarts_telescope (A := A) (x := x) (u := (u.1, w)) ⟨haw, hu.2.1, hwb⟩
      (fun q => -Real.sqrt ((w - q : ℕ) : ℝ))
    simp only [neg_sub_neg, Nat.sub_self, Nat.cast_zero, Real.sqrt_zero, sub_zero] at htel
    calc ∑ t ∈ subStarts A x (u.1, w), f t ≤ ∑ t ∈ subStarts A x (u.1, w),
          ((A.mass x t : ℝ) * Real.sqrt ((rad A rec w x t - t : ℕ) : ℝ) +
            ((v - w : ℕ) : ℝ) *
              (Real.sqrt ((w - t : ℕ) : ℝ) - Real.sqrt ((w - A.stop x t : ℕ) : ℝ))) :=
          sum_le_sum hterm
      _ = phi A rec x (u.1, w) + ((v - w : ℕ) : ℝ) * Real.sqrt ((w - u.1 : ℕ) : ℝ) := by
          rw [sum_add_distrib, ← mul_sum, htel]
          rfl
      _ ≤ phi A rec x (u.1, w) + ((v - w : ℕ) : ℝ) * Real.sqrt (rank u) := by
          gcongr
          unfold rank
          omega
  linarith

/-- A band containing a middle-quarter pivot leaves children of mass at most `3L/4`. -/
theorem band_contract (hu : valid A u x) (r : Fin (qLen u)) {w v : ℕ}
    (h : primary A rec u r x = .erase w v) :
    4 * (w - u.1) ≤ 3 * rank u ∧ 4 * (u.2 - v) ≤ 3 * rank u := by
  obtain ⟨-, -, haw, hws, hsv, hvb, -⟩ := classify_erase hu (NeighborOr.start_pivot_mem hu r) h
  obtain ⟨-, hp2⟩ := NeighborOr.pivot_mem_geom u r
  have hhi := NeighborOr.lt_hi_of_valid hu hp2
  have hsp : A.start x (pivot u r) ≤ pivot u r := start_le_self
  have hpt : pivot u r < A.stop x (pivot u r) := lt_stop hhi
  rw [stop_start hhi] at hsv
  have hr : (r : ℕ) < (u.2 - u.1) / 4 := r.2
  have hpe := NeighborOr.pivot_eq u r
  simp only [rank]
  omega

/-- A band of mass at most `L/8` containing a middle-quarter pivot leaves children of
mass at least `L/4`. -/
theorem band_large (hu : valid A u x) (r : Fin (qLen u)) {w v : ℕ}
    (h : primary A rec u r x = .erase w v) (hd : 8 * (v - w) ≤ rank u) :
    rank u ≤ 4 * (w - u.1) ∧ rank u ≤ 4 * (u.2 - v) := by
  obtain ⟨-, -, haw, hws, hsv, hvb, -⟩ := classify_erase hu (NeighborOr.start_pivot_mem hu r) h
  obtain ⟨-, hp2⟩ := NeighborOr.pivot_mem_geom u r
  have hhi := NeighborOr.lt_hi_of_valid hu hp2
  have hsp : A.start x (pivot u r) ≤ pivot u r := start_le_self
  have hpt : pivot u r < A.stop x (pivot u r) := lt_stop hhi
  rw [stop_start hhi] at hsv
  have hr : (r : ℕ) < (u.2 - u.1) / 4 := r.2
  have hpe := NeighborOr.pivot_eq u r
  simp only [rank] at hd ⊢
  omega

end MonoidProduct.HiddenAtoms.Cip
