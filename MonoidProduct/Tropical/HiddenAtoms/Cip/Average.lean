import MonoidProduct.Tropical.HiddenAtoms.Cip.Geometry

set_option linter.style.header false

/-!
# Hidden colored inversion: averages over a uniform physical point

The averaging estimates of `hid:cip` (`square-root-products-and-optimization.tex`,
`hid:radiusaverage`, `hid:bandaverage`).

* `sum_Ico_start`: a sum over the ticks of a subhost of a function of the containing
  atom is the mass-weighted sum over its atoms; `sample_expect'`: the same for one
  public uniform tick.
* `band_average`: `∑ d_s √(band mass) ≤ (3/2) Φ`.  The radius end is nondecreasing;
  the atoms with a common radius end `v` form an initial segment of the band ending
  at `v`, so their radii dominate an upper-endpoint Riemann sum of `√u`.
* `ovR_average`, `ovL_average`: the overshoot charges.  An overshoot atom of mass
  larger than the searched mass is charged only by starting atoms inside an interval
  of mass at most twice its own mass beside it, so the charges sum to at most
  `2 ∑ d^{3/2}` plus the radius (band) terms.
* Helpers: `sum_mass_le_of_window` (packing of atoms in a window), `sum_charge_le`
  (the charging bound), `riemann_band` (the upper-endpoint Riemann sum of `√u`),
  `band_fiber` (one plateau of the radius end is the set of atoms of `[w, e)`).
-/

namespace MonoidProduct.HiddenAtoms.Cip

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.Tropical
open MonoidProduct.Tropical.PublicCellSeeds
open MonoidProduct.HiddenAtoms.NeighborOr (State valid rank subStarts qLen pivot mem_subStarts
  sampleTick)
open MonoidProduct.ColoredInversion (CRecord)

variable {X P : Type} {A : Partition X P} {rec : ℕ × ℕ × P → CRecord ℝ} {x : X} {u : State}

/-- **Tick sums**: a sum over the ticks of a subhost of a function of the containing
atom is the mass-weighted sum over the atoms. -/
theorem sum_Ico_start (hu : valid A u x) (g : ℕ → ℝ) :
    ∑ p ∈ Ico u.1 u.2, g (A.start x p) = ∑ s ∈ subStarts A x u, (A.mass x s : ℝ) * g s := by
  have hmaps : ∀ p ∈ Ico u.1 u.2, A.start x p ∈ subStarts A x u := fun p hp =>
    NeighborOr.start_mem_subStarts hu (mem_Ico.1 hp).1 (mem_Ico.1 hp).2
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨⟨hsb, -⟩, hs1, hs2⟩ := mem_subStarts.1 hs
  have hfib : {p ∈ Ico u.1 u.2 | A.start x p = s} = Ico s (A.stop x s) := by
    ext p
    rw [mem_filter, mem_Ico, mem_Ico]
    constructor
    · rintro ⟨⟨-, hp2⟩, rfl⟩
      have hhi := NeighborOr.lt_hi_of_valid hu hp2
      exact ⟨start_le_self, by rw [stop_start hhi]; exact lt_stop hhi⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨hs1.trans h1, h2.trans_le (NeighborOr.stop_le' hu hs2)⟩, ?_⟩
      rw [start_eq_start (lo_le_of_mem hsb) (by rw [start_of_mem hsb]; exact h1) h2,
        start_of_mem hsb]
  rw [sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], sum_const, hfib, Nat.card_Ico,
    nsmul_eq_mul, mass_of_mem hsb]

/-- **One public uniform tick** of a child `[lo, lo + m)`. -/
theorem sample_expect' {N lo m : ℕ} (hv : valid A (lo, lo + m) x) (hm : 0 < m) (hmN : m ≤ N)
    (g : ℕ → ℝ) :
    ∑ σ : Seed N, weight _ σ * g (A.start x (sampleTick σ lo m)) =
      (∑ s ∈ subStarts A x (lo, lo + m), (A.mass x s : ℝ) * g s) / m := by
  simp only [NeighborOr.sampleTick_eq _ hm hmN]
  rw [cell_mean hm hmN (fun i => g (A.start x (lo + i))), ← sum_Ico_start hv g,
    Fin.sum_univ_eq_sum_range (fun i => g (A.start x (lo + i))) m, sum_Ico_eq_sum_range]
  simp

/-! ## Packing and charging -/

/-- **Packing**: atoms of a subhost lying inside a window of `L` ticks have total mass
at most `L`. -/
theorem sum_mass_le_of_window (hu : valid A u x) {S : Finset ℕ} (hS : S ⊆ subStarts A x u)
    (lo L : ℕ) (h : ∀ s ∈ S, lo ≤ s ∧ A.stop x s ≤ lo + L) :
    ∑ s ∈ S, (A.mass x s : ℝ) ≤ L := by
  classical
  have h1 := sum_Ico_start hu fun s => if s ∈ S then (1 : ℝ) else 0
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul,
    filter_mem_eq_inter, inter_eq_right.2 hS] at h1
  have hsub : {p ∈ Ico u.1 u.2 | A.start x p ∈ S} ⊆ Ico lo (lo + L) := fun p hp => by
    obtain ⟨hp, hpS⟩ := mem_filter.1 hp
    have hhi := NeighborOr.lt_hi_of_valid hu (mem_Ico.1 hp).2
    obtain ⟨h2, h3⟩ := h _ hpS
    rw [stop_start hhi] at h3
    exact mem_Ico.2 ⟨h2.trans start_le_self, (lt_stop hhi).trans_le h3⟩
  have hcard := card_le_card hsub
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hcard
  rw [← h1]
  exact_mod_cast hcard

/-- **Charging**: if every charged atom lies in a window of twice the mass of the atom
it charges, the charges `d_s √(d_{h s})` add up to at most `2 ∑ d^{3/2}`. -/
theorem sum_charge_le (hu : valid A u x) {T : Finset ℕ} (hT : T ⊆ subStarts A x u)
    (h lo : ℕ → ℕ) (hh : ∀ s ∈ T, h s ∈ subStarts A x u)
    (hlo : ∀ s ∈ T, lo (h s) ≤ s ∧ A.stop x s ≤ lo (h s) + 2 * A.mass x (h s)) :
    ∑ s ∈ T, (A.mass x s : ℝ) * Real.sqrt (A.mass x (h s)) ≤
      2 * ∑ t ∈ subStarts A x u, (A.mass x t : ℝ) * Real.sqrt (A.mass x t) := by
  rw [← sum_fiberwise_of_maps_to hh, mul_sum]
  refine sum_le_sum fun t _ => ?_
  have hpack := sum_mass_le_of_window hu (S := {s ∈ T | h s = t}) (filter_subset _ _ |>.trans hT)
    (lo t) (2 * A.mass x t) fun s hs => by
      obtain ⟨hs', rfl⟩ := mem_filter.1 hs
      exact hlo s hs'
  calc ∑ s ∈ T with h s = t, (A.mass x s : ℝ) * Real.sqrt (A.mass x (h s))
        = (∑ s ∈ T with h s = t, (A.mass x s : ℝ)) * Real.sqrt (A.mass x t) := by
          rw [sum_mul]
          exact sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2]
    _ ≤ ((2 * A.mass x t : ℕ) : ℝ) * Real.sqrt (A.mass x t) :=
        mul_le_mul_of_nonneg_right hpack (Real.sqrt_nonneg _)
    _ = 2 * ((A.mass x t : ℝ) * Real.sqrt (A.mass x t)) := by push_cast; ring

/-! ## Riemann sums of `√u` -/

/-- One step of the Riemann sum: `(2/3)(y^{3/2} - x^{3/2}) ≤ (y - x) √y`. -/
theorem riemann_step {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    2 * (y * Real.sqrt y - x * Real.sqrt x) ≤ 3 * (y - x) * Real.sqrt y := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ x = a ^ 2 := ⟨Real.sqrt x, Real.sqrt_nonneg x,
    (Real.sq_sqrt hx).symm⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 ≤ b ∧ y = b ^ 2 := ⟨Real.sqrt y, Real.sqrt_nonneg y,
    (Real.sq_sqrt (hx.trans hxy)).symm⟩
  rw [Real.sqrt_sq ha, Real.sqrt_sq hb]
  have hab : a ≤ b := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hab))
    (add_nonneg hb (mul_nonneg zero_le_two ha))]

/-- `(y - x) √y ≤ y^{3/2} - x^{3/2}`. -/
theorem riemann_chord {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y - x) * Real.sqrt y ≤ y * Real.sqrt y - x * Real.sqrt x := by
  nlinarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) hx]

/-- **The upper-endpoint Riemann sum**: for `w + k ≤ v`,
`(2/3)((v - w)^{3/2} - (v - w - k)^{3/2}) ≤ ∑_{q ∈ [w, w + k)} √(v - q)`. -/
theorem riemann_aux (w v : ℕ) : ∀ k, w + k ≤ v →
    2 * (((v - w : ℕ) : ℝ) * Real.sqrt ((v - w : ℕ) : ℝ) -
        ((v - (w + k) : ℕ) : ℝ) * Real.sqrt ((v - (w + k) : ℕ) : ℝ)) ≤
      3 * ∑ q ∈ Ico w (w + k), Real.sqrt ((v - q : ℕ) : ℝ)
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := riemann_aux w v k (by omega)
    rw [← add_assoc, sum_Ico_succ_top (Nat.le_add_right w k)]
    have hxy : ((v - (w + k) : ℕ) : ℝ) = ((v - (w + k + 1) : ℕ) : ℝ) + 1 := by
      rw [← Nat.cast_add_one, Nat.cast_inj]
      omega
    have hstep := riemann_step (Nat.cast_nonneg (v - (w + k + 1)))
      (le_of_lt (lt_of_lt_of_eq (lt_add_one _) hxy.symm))
    have h1 : ((v - (w + k) : ℕ) : ℝ) - ((v - (w + k + 1) : ℕ) : ℝ) = 1 := by
      rw [hxy]; ring
    rw [h1, mul_one] at hstep
    linarith

/-- **The band Riemann bound**: for `w ≤ e ≤ v`,
`(e - w) √(v - w) ≤ (3/2) ∑_{q ∈ [w, e)} √(v - q)`. -/
theorem riemann_band {w e v : ℕ} (hwe : w ≤ e) (hev : e ≤ v) :
    ((e - w : ℕ) : ℝ) * Real.sqrt ((v - w : ℕ) : ℝ) ≤
      3 / 2 * ∑ q ∈ Ico w e, Real.sqrt ((v - q : ℕ) : ℝ) := by
  have h := riemann_aux w v (e - w) (by omega)
  rw [Nat.add_sub_cancel' hwe] at h
  have hc : ((e - w : ℕ) : ℝ) = ((v - w : ℕ) : ℝ) - ((v - e : ℕ) : ℝ) := by
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, Nat.cast_inj]
    omega
  have hle : ((v - e : ℕ) : ℝ) ≤ ((v - w : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
  have h2 := riemann_chord (Nat.cast_nonneg (v - e)) hle
  rw [hc]
  linarith

/-! ## Plateaus of the radius end -/

/-- **One plateau of the radius end**: the atoms with radius end `v` are exactly the
atoms of `[w, e)`, for the band end `w = bandL a v` and the end `e ≤ v` of the last of
them (the atom starting at `w` has radius end `v` by monotonicity), so the
upper-endpoint Riemann sum gives `∑ d_s √(v - w) ≤ (3/2) ∑ d_s √(v - s)` over them. -/
theorem band_fiber (hu : valid A u x) (v : ℕ) :
    ∑ s ∈ subStarts A x u with rad A rec u.2 x s = v, (A.mass x s : ℝ) *
        Real.sqrt ((rad A rec u.2 x s - bandL A rec u.1 (rad A rec u.2 x s) x : ℕ) : ℝ) ≤
      3 / 2 * ∑ s ∈ subStarts A x u with rad A rec u.2 x s = v,
        (A.mass x s : ℝ) * Real.sqrt ((rad A rec u.2 x s - s : ℕ) : ℝ) := by
  obtain ⟨F, hF⟩ : ∃ F, F = {s ∈ subStarts A x u | rad A rec u.2 x s = v} := ⟨_, rfl⟩
  have hmemF : ∀ s, s ∈ F ↔ s ∈ subStarts A x u ∧ rad A rec u.2 x s = v := fun s => by
    rw [hF, mem_filter]
  rw [← hF]
  have hL : ∑ s ∈ F, (A.mass x s : ℝ) *
      Real.sqrt ((rad A rec u.2 x s - bandL A rec u.1 (rad A rec u.2 x s) x : ℕ) : ℝ) =
      ∑ s ∈ F, (A.mass x s : ℝ) * Real.sqrt ((v - bandL A rec u.1 v x : ℕ) : ℝ) :=
    sum_congr rfl fun s hs => by rw [((hmemF s).1 hs).2]
  have hR : ∑ s ∈ F, (A.mass x s : ℝ) * Real.sqrt ((rad A rec u.2 x s - s : ℕ) : ℝ) =
      ∑ s ∈ F, (A.mass x s : ℝ) * Real.sqrt ((v - s : ℕ) : ℝ) :=
    sum_congr rfl fun s hs => by rw [((hmemF s).1 hs).2]
  rw [hL, hR]
  rcases F.eq_empty_or_nonempty with hFe | hne
  · simp [hFe]
  have hs₁ : F.max' hne ∈ F := max'_mem F hne
  obtain ⟨hs₁u, hv₁⟩ := (hmemF _).1 hs₁
  obtain ⟨⟨hs₁b, hs₁h⟩, ha₁, hb₁⟩ := mem_subStarts.1 hs₁u
  obtain ⟨hsv, hvb, hvbd, -⟩ := rad_spec (rec := rec) hs₁b hu.2.2 hb₁
  rw [hv₁] at hsv hvb hvbd
  obtain ⟨haw, -, hwbd, hcw⟩ := bandL_spec (rec := rec) hvbd (ha₁.trans hsv.le)
  have he := stop_le_rad (rec := rec) hs₁b hu.2.2 hb₁
  rw [hv₁] at he
  obtain ⟨hebd, hse⟩ := stop_mem (x := x) hs₁h
  have hwF : ∀ s ∈ F, bandL A rec u.1 v x ≤ s := fun s hs => by
    obtain ⟨hsu, hsv'⟩ := (hmemF s).1 hs
    obtain ⟨⟨hsb, -⟩, has, hsb'⟩ := mem_subStarts.1 hsu
    obtain ⟨hlt, -, -, hc⟩ := rad_spec (rec := rec) hsb hu.2.2 hsb'
    rw [hsv'] at hlt hc
    exact bandL_le hsb has hlt.le hc
  have hw₁ := hwF _ hs₁
  have hFeq : F = subStarts A x (bandL A rec u.1 v x, A.stop x (F.max' hne)) := by
    ext s
    rw [hmemF, mem_subStarts (u := (bandL A rec u.1 v x, A.stop x (F.max' hne)))]
    constructor
    · rintro ⟨hsu, hsv'⟩
      exact ⟨(mem_subStarts.1 hsu).1, hwF s ((hmemF s).2 ⟨hsu, hsv'⟩),
        (le_max' F s ((hmemF s).2 ⟨hsu, hsv'⟩)).trans_lt hse⟩
    · rintro ⟨⟨hsb, hsh⟩, hws, hse'⟩
      have hss₁ : s ≤ F.max' hne := by
        by_contra hlt
        exact absurd (stop_le hsb (not_le.1 hlt)) (not_le.2 hse')
      have hsb' : s < u.2 := hse'.trans_le (he.trans hvb)
      refine ⟨mem_subStarts.2 ⟨⟨hsb, hsh⟩, haw.trans hws, hsb'⟩, le_antisymm ?_ ?_⟩
      · rw [← hv₁]
        exact rad_mono hsb hs₁b hu.2.2 hss₁ hb₁
      · exact (le_rad hvbd (hws.trans_lt (hse'.trans_le he)) hvb hcw).trans
          (rad_mono hwbd hsb hu.2.2 hws hsb')
  have hval : valid A (bandL A rec u.1 v x, A.stop x (F.max' hne)) x :=
    ⟨hw₁.trans hse.le, hwbd, hebd⟩
  rw [hFeq, ← sum_mul, ← Nat.cast_sum, NeighborOr.sum_mass_subStarts hval,
    ← sum_Ico_start hval (fun s => Real.sqrt ((v - s : ℕ) : ℝ))]
  refine (riemann_band (hw₁.trans hse.le) he).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => ?_) (by norm_num))
  exact Real.sqrt_le_sqrt (Nat.cast_le.2 (Nat.sub_le_sub_left start_le_self v))

/-- **The band average** (`hid:bandaverage`). -/
theorem band_average (hu : valid A u x) :
    ∑ s ∈ subStarts A x u, (A.mass x s : ℝ) *
        Real.sqrt ((rad A rec u.2 x s - bandL A rec u.1 (rad A rec u.2 x s) x : ℕ) : ℝ) ≤
      3 / 2 * phi A rec x u := by
  have hmaps : ∀ s ∈ subStarts A x u,
      rad A rec u.2 x s ∈ (subStarts A x u).image (rad A rec u.2 x) :=
    fun s hs => mem_image_of_mem _ hs
  rw [phi, ← sum_fiberwise_of_maps_to hmaps, ← sum_fiberwise_of_maps_to hmaps, mul_sum]
  exact sum_le_sum fun v _ => band_fiber hu v

/-- **The right overshoot average.** -/
theorem ovR_average (hu : valid A u x) :
    ∑ s ∈ subStarts A x u, (A.mass x s : ℝ) * ovR A rec u.2 x s ≤ 3 * phi A rec x u := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℕ, ∀ s, q s = min (s + 2 * (rad A rec u.2 x s - s) - 1) (u.2 - 1) :=
    ⟨_, fun _ => rfl⟩
  -- the probe tick lies at or after the radius end, inside the subhost
  have hfact : ∀ s ∈ subStarts A x u, rad A rec u.2 x s < u.2 →
      s < rad A rec u.2 x s ∧ rad A rec u.2 x s ≤ A.start x (q s) ∧
        A.stop x s ≤ rad A rec u.2 x s ∧ A.start x (q s) ∈ subStarts A x u ∧
        A.mass x (A.start x (q s)) = A.mass x (q s) ∧ A.start x (q s) ≤ q s := by
    intro s hs hlt
    obtain ⟨⟨hsb, -⟩, has, hsb'⟩ := mem_subStarts.1 hs
    obtain ⟨hsv, -, hvbd, -⟩ := rad_spec (rec := rec) hsb hu.2.2 hsb'
    have hq1 : rad A rec u.2 x s ≤ q s := by rw [hq s]; omega
    have hq2 : q s < u.2 := by rw [hq s]; omega
    have hq0 : u.1 ≤ q s := by omega
    exact ⟨hsv, le_start hvbd hq1, stop_le_rad hsb hu.2.2 hsb',
      NeighborOr.start_mem_subStarts hu hq0 hq2,
      NeighborOr.mass_start_eq (NeighborOr.lo_le_of_valid hu hq0)
        (NeighborOr.lt_hi_of_valid hu hq2), start_le_self⟩
  have hpt : ∀ s ∈ subStarts A x u, ovR A rec u.2 x s ≤
      Real.sqrt ((rad A rec u.2 x s - s : ℕ) : ℝ) +
        if rad A rec u.2 x s < u.2 ∧ rad A rec u.2 x s - s < A.mass x (q s) then
          Real.sqrt (A.mass x (A.start x (q s))) else 0 := by
    intro s hs
    unfold ovR
    rw [← hq s]
    split_ifs with h1 h2 h2
    · rw [(hfact s hs h1).2.2.2.2.1]
      linarith [Real.sqrt_nonneg ((rad A rec u.2 x s - s : ℕ) : ℝ)]
    · rw [add_zero]
      exact Real.sqrt_le_sqrt (Nat.cast_le.2 (not_lt.1 fun h => h2 ⟨h1, h⟩))
    · exact absurd h2.1 h1
    · rw [add_zero]
      exact Real.sqrt_nonneg _
  have hT := sum_charge_le hu (T := {s ∈ subStarts A x u |
      rad A rec u.2 x s < u.2 ∧ rad A rec u.2 x s - s < A.mass x (q s)}) (filter_subset _ _)
    (fun s => A.start x (q s)) (fun t => t + 1 - 2 * A.mass x t)
    (fun s hs => (hfact s (mem_filter.1 hs).1 (mem_filter.1 hs).2.1).2.2.2.1) fun s hs => by
      obtain ⟨hs, hlt, hbig⟩ := mem_filter.1 hs
      obtain ⟨hsv, hvh, hsv', -, hm, hhq⟩ := hfact s hs hlt
      have hqs := hq s
      rw [← hm] at hbig
      omega
  calc ∑ s ∈ subStarts A x u, (A.mass x s : ℝ) * ovR A rec u.2 x s
      ≤ ∑ s ∈ subStarts A x u, ((A.mass x s : ℝ) * Real.sqrt ((rad A rec u.2 x s - s : ℕ) : ℝ) +
          if rad A rec u.2 x s < u.2 ∧ rad A rec u.2 x s - s < A.mass x (q s) then
            (A.mass x s : ℝ) * Real.sqrt (A.mass x (A.start x (q s))) else 0) :=
        sum_le_sum fun s hs => (mul_le_mul_of_nonneg_left (hpt s hs) (Nat.cast_nonneg _)).trans_eq
          (by rw [mul_add, mul_ite, mul_zero])
    _ = phi A rec x u + ∑ s ∈ subStarts A x u with
          (rad A rec u.2 x s < u.2 ∧ rad A rec u.2 x s - s < A.mass x (q s)),
          (A.mass x s : ℝ) * Real.sqrt (A.mass x (A.start x (q s))) := by
        rw [sum_add_distrib, sum_filter, phi]
    _ ≤ 3 * phi A rec x u := by linarith [pow_le_phi (rec := rec) hu]

/-- **The left overshoot average.** -/
theorem ovL_average (hu : valid A u x) :
    ∑ s ∈ subStarts A x u, (A.mass x s : ℝ) * ovL A rec u.1 (rad A rec u.2 x s) x ≤
      4 * phi A rec x u := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℕ, ∀ s, q s = max (rad A rec u.2 x s -
      2 * (rad A rec u.2 x s - bandL A rec u.1 (rad A rec u.2 x s) x)) u.1 := ⟨_, fun _ => rfl⟩
  -- the probe tick lies before the band, inside the subhost
  have hfact : ∀ s ∈ subStarts A x u, u.1 < bandL A rec u.1 (rad A rec u.2 x s) x →
      s < rad A rec u.2 x s ∧ bandL A rec u.1 (rad A rec u.2 x s) x ≤ s ∧
        A.stop x s ≤ rad A rec u.2 x s ∧ A.start x (q s) ∈ subStarts A x u ∧
        A.mass x (A.start x (q s)) = A.mass x (q s) ∧
        A.stop x (A.start x (q s)) ≤ bandL A rec u.1 (rad A rec u.2 x s) x ∧
        q s < A.stop x (A.start x (q s)) := by
    intro s hs hlt
    obtain ⟨⟨hsb, -⟩, has, hsb'⟩ := mem_subStarts.1 hs
    obtain ⟨hsv, hvb, hvbd, hc⟩ := rad_spec (rec := rec) hsb hu.2.2 hsb'
    obtain ⟨-, -, hwbd, -⟩ := bandL_spec (rec := rec) hvbd (has.trans hsv.le)
    have hws : bandL A rec u.1 (rad A rec u.2 x s) x ≤ s := bandL_le hsb has hsv.le hc
    have hq1 : q s < bandL A rec u.1 (rad A rec u.2 x s) x := by rw [hq s]; omega
    have hq0 : u.1 ≤ q s := by rw [hq s]; omega
    have hq2 : q s < u.2 := by omega
    have hhi := NeighborOr.lt_hi_of_valid hu hq2
    rw [stop_start hhi]
    exact ⟨hsv, hws, stop_le_rad hsb hu.2.2 hsb', NeighborOr.start_mem_subStarts hu hq0 hq2,
      NeighborOr.mass_start_eq (NeighborOr.lo_le_of_valid hu hq0) hhi, stop_le hwbd hq1,
      lt_stop hhi⟩
  have hpt : ∀ s ∈ subStarts A x u, ovL A rec u.1 (rad A rec u.2 x s) x ≤
      Real.sqrt ((rad A rec u.2 x s - bandL A rec u.1 (rad A rec u.2 x s) x : ℕ) : ℝ) +
        if u.1 < bandL A rec u.1 (rad A rec u.2 x s) x ∧
            rad A rec u.2 x s - bandL A rec u.1 (rad A rec u.2 x s) x < A.mass x (q s) then
          Real.sqrt (A.mass x (A.start x (q s))) else 0 := by
    intro s hs
    unfold ovL
    rw [← hq s]
    split_ifs with h1 h2 h2
    · rw [(hfact s hs h1).2.2.2.2.1]
      linarith [Real.sqrt_nonneg
        ((rad A rec u.2 x s - bandL A rec u.1 (rad A rec u.2 x s) x : ℕ) : ℝ)]
    · rw [add_zero]
      exact Real.sqrt_le_sqrt (Nat.cast_le.2 (not_lt.1 fun h => h2 ⟨h1, h⟩))
    · exact absurd h2.1 h1
    · rw [add_zero]
      exact Real.sqrt_nonneg _
  have hT := sum_charge_le hu (T := {s ∈ subStarts A x u |
      u.1 < bandL A rec u.1 (rad A rec u.2 x s) x ∧
        rad A rec u.2 x s - bandL A rec u.1 (rad A rec u.2 x s) x < A.mass x (q s)})
    (filter_subset _ _) (fun s => A.start x (q s)) (fun t => A.stop x t)
    (fun s hs => (hfact s (mem_filter.1 hs).1 (mem_filter.1 hs).2.1).2.2.2.1) fun s hs => by
      obtain ⟨hs, hlt, hbig⟩ := mem_filter.1 hs
      obtain ⟨hsv, hws, hsv', -, hm, hstop, hqstop⟩ := hfact s hs hlt
      have hqs := hq s
      rw [← hm] at hbig
      omega
  calc ∑ s ∈ subStarts A x u, (A.mass x s : ℝ) * ovL A rec u.1 (rad A rec u.2 x s) x
      ≤ ∑ s ∈ subStarts A x u, ((A.mass x s : ℝ) *
          Real.sqrt ((rad A rec u.2 x s - bandL A rec u.1 (rad A rec u.2 x s) x : ℕ) : ℝ) +
          if u.1 < bandL A rec u.1 (rad A rec u.2 x s) x ∧
              rad A rec u.2 x s - bandL A rec u.1 (rad A rec u.2 x s) x < A.mass x (q s) then
            (A.mass x s : ℝ) * Real.sqrt (A.mass x (A.start x (q s))) else 0) :=
        sum_le_sum fun s hs => (mul_le_mul_of_nonneg_left (hpt s hs) (Nat.cast_nonneg _)).trans_eq
          (by rw [mul_add, mul_ite, mul_zero])
    _ = ∑ s ∈ subStarts A x u, (A.mass x s : ℝ) *
          Real.sqrt ((rad A rec u.2 x s - bandL A rec u.1 (rad A rec u.2 x s) x : ℕ) : ℝ) +
        ∑ s ∈ subStarts A x u with (u.1 < bandL A rec u.1 (rad A rec u.2 x s) x ∧
            rad A rec u.2 x s - bandL A rec u.1 (rad A rec u.2 x s) x < A.mass x (q s)),
          (A.mass x s : ℝ) * Real.sqrt (A.mass x (A.start x (q s))) := by
        rw [sum_add_distrib, sum_filter]
    _ ≤ 4 * phi A rec x u := by
        linarith [pow_le_phi (rec := rec) hu, band_average (rec := rec) hu,
          phi_nonneg (A := A) (rec := rec) (x := x) u]

end MonoidProduct.HiddenAtoms.Cip
