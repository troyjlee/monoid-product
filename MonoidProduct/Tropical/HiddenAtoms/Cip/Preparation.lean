import MonoidProduct.Tropical.HiddenAtoms.Cip.Ledger

set_option linter.style.header false

/-!
# Hidden colored inversion: the preparation ledger

The expected exact-history load of one non-base round of `hid:cip`
(`square-root-products-and-optimization.tex`) is `O(c Φ / L)`
(`hid:radiusaverage`, `hid:bandaverage`), paid by the saving `κ c Φ / (10 L)`.

* Primary: summing over the pivots a function of the pivot atom is at most its
  mass-weighted sum over the atoms (`NeighborOr.sum_pivot_le`); with
  `∑ d^{3/2} ≤ Φ`, the radius terms `Φ`, the overshoot averages and the band
  average, the expected primary load is at most `10 (1 + 9.5 cr) c Φ / L`
  (`sum_pcost_le`).
* Auxiliary: in a child of mass `M` the expected sample load is at most
  `(1 + 4 cr) c Φ_child / M` (`scost_mean_le`); after a small erasure both children
  have mass at least `L/4` and `Φ_- + Φ_+ ≤ Φ`; after a large erasure the bound
  `Φ_child / M ≤ √M ≤ √L ≤ 3 √d` (`d` the band mass) is averaged by the band average
  (`aux_mean_le`).
* `preparation`: the total `(108 + 487 cr) c Φ / L` is paid by `κ c Φ / (10 L)`,
  `κ = 10^4 (1 + cr)`.
* `base_le_budget`: twice the cost of locating every tick of a subhost of mass at
  most `16` fits in the budget.
-/

namespace MonoidProduct.HiddenAtoms.Cip

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.Tropical
open MonoidProduct.Tropical.PublicCellSeeds
open MonoidProduct.HiddenAtoms.NeighborOr (State valid rank subStarts qLen pivot sampleTick)
open MonoidProduct.ColoredInversion (CRecord)

variable {X P : Type} {A : Partition X P} {rec : ℕ × ℕ × P → CRecord ℝ} {x : X} {u : State}

/-! ## Nonnegativity -/

theorem ovL_nonneg (a v : ℕ) : 0 ≤ ovL A rec a v x := by
  unfold ovL
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

variable (A rec) in
/-- The square root of the mass of the compatible band of the atom starting at `s`. -/
noncomputable def bandRoot (x : X) (u : State) (s : ℕ) : ℝ :=
  Real.sqrt ((rad A rec u.2 x s - bandL A rec u.1 (rad A rec u.2 x s) x : ℕ) : ℝ)

theorem bandRoot_nonneg (s : ℕ) : 0 ≤ bandRoot A rec x u s := Real.sqrt_nonneg _

theorem pcost_nonneg {c : ℝ} (hc : 0 ≤ c) (s : ℕ) : 0 ≤ pcost A rec c u x s := by
  have hk : 0 ≤ cr * c := mul_nonneg cr_pos.le hc
  have h1 := mul_nonneg hc (Real.sqrt_nonneg (A.mass x s : ℝ))
  have h2 := mul_nonneg hk (add_nonneg (Real.sqrt_nonneg ((rad A rec u.2 x s - s : ℕ) : ℝ))
    (ovR_nonneg (A := A) (rec := rec) u.2 x s))
  have h3 := mul_nonneg hk (add_nonneg (bandRoot_nonneg (A := A) (rec := rec) (x := x) (u := u) s)
    (ovL_nonneg (A := A) (rec := rec) (x := x) u.1 (rad A rec u.2 x s)))
  unfold bandRoot at h3
  unfold pcost
  linarith

/-! ## The primary load -/

/-- **The mass-weighted primary load**: `∑ d_s pcost(s) ≤ 2 c (1 + 9.5 cr) Φ`. -/
theorem sum_pcost_le (hu : valid A u x) {c : ℝ} (hc : 0 ≤ c) :
    ∑ s ∈ subStarts A x u, (A.mass x s : ℝ) * pcost A rec c u x s ≤
      2 * c * (1 + 19 / 2 * cr) * phi A rec x u := by
  have e : ∀ s, (A.mass x s : ℝ) * pcost A rec c u x s =
      2 * c * ((A.mass x s : ℝ) * Real.sqrt (A.mass x s)) +
      2 * (cr * c) * ((A.mass x s : ℝ) * Real.sqrt ((rad A rec u.2 x s - s : ℕ) : ℝ)) +
      2 * (cr * c) * ((A.mass x s : ℝ) * ovR A rec u.2 x s) +
      2 * (cr * c) * ((A.mass x s : ℝ) * bandRoot A rec x u s) +
      2 * (cr * c) * ((A.mass x s : ℝ) * ovL A rec u.1 (rad A rec u.2 x s) x) := by
    intro s
    unfold pcost bandRoot
    ring
  rw [sum_congr rfl fun s _ => e s]
  simp only [sum_add_distrib, ← mul_sum]
  have hk : 0 ≤ 2 * (cr * c) := by have := cr_pos; positivity
  have hc2 : 0 ≤ 2 * c := by positivity
  have h1 := mul_le_mul_of_nonneg_left (pow_le_phi (rec := rec) hu) hc2
  have h2 : ∑ s ∈ subStarts A x u, (A.mass x s : ℝ) *
      Real.sqrt ((rad A rec u.2 x s - s : ℕ) : ℝ) = phi A rec x u := rfl
  have h3 := mul_le_mul_of_nonneg_left (ovR_average (rec := rec) hu) hk
  have h4 := mul_le_mul_of_nonneg_left (band_average (rec := rec) hu) hk
  have h5 := mul_le_mul_of_nonneg_left (ovL_average (rec := rec) hu) hk
  simp only [bandRoot]
  rw [h2]
  linarith

/-! ## The auxiliary load -/

/-- **One child sample**: in a nonempty child `[lo, lo + m)` the expected sample load is
at most `(1 + 4 cr) c Φ_child / m`. -/
theorem scost_mean_le {N lo m : ℕ} (hv : valid A (lo, lo + m) x) (hm : 0 < m) (hmN : m ≤ N)
    {c : ℝ} (hc : 0 ≤ c) :
    ∑ σ : Seed N, weight _ σ * scost A rec c lo m σ x ≤
      (1 + 4 * cr) * c * (phi A rec x (lo, lo + m) / m) := by
  set g : ℕ → ℝ := fun s => c * Real.sqrt (A.mass x s) +
    cr * c * (Real.sqrt ((rad A rec (lo + m) x s - s : ℕ) : ℝ) + ovR A rec (lo + m) x s)
    with hg
  have hpt : ∀ σ : Seed N, scost A rec c lo m σ x = g (A.start x (sampleTick σ lo m)) := by
    intro σ
    obtain ⟨h1, h2⟩ := NeighborOr.sampleTick_mem σ (lo := lo) hm
    simp only [hg]
    rw [NeighborOr.mass_start (NeighborOr.lo_le_of_valid hv h1)
      (NeighborOr.lt_hi_of_valid hv h2)]
    rfl
  rw [sum_congr rfl fun σ _ => by rw [hpt σ], sample_expect' hv hm hmN g, ← mul_div_assoc]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine div_le_div_of_nonneg_right ?_ hm'.le
  have hk : 0 ≤ cr * c := mul_nonneg cr_pos.le hc
  have h1 := mul_le_mul_of_nonneg_left (pow_le_phi (rec := rec) hv) hc
  have h2 : ∑ s ∈ subStarts A x (lo, lo + m), (A.mass x s : ℝ) *
      Real.sqrt ((rad A rec (lo + m) x s - s : ℕ) : ℝ) = phi A rec x (lo, lo + m) := rfl
  have h3 := ovR_average (rec := rec) hv
  dsimp only at h3
  have h3' := mul_le_mul_of_nonneg_left h3 hk
  have hsum : ∑ s ∈ subStarts A x (lo, lo + m), (A.mass x s : ℝ) * g s =
      c * ∑ s ∈ subStarts A x (lo, lo + m), (A.mass x s : ℝ) * Real.sqrt (A.mass x s) +
        cr * c * ∑ s ∈ subStarts A x (lo, lo + m), (A.mass x s : ℝ) *
          Real.sqrt ((rad A rec (lo + m) x s - s : ℕ) : ℝ) +
        cr * c * ∑ s ∈ subStarts A x (lo, lo + m), (A.mass x s : ℝ) *
          ovR A rec (lo + m) x s := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by simp only [hg]; ring
  rw [hsum, h2]
  linarith

/-- **One child**: the expected sample load of a child (zero when it is empty) is at
most `(1 + 4 cr) c √L`, and at most `4 (1 + 4 cr) c Φ_child / L` when `L ≤ 4 m`. -/
theorem child_mean_le {N lo m : ℕ} (hv : valid A (lo, lo + m) x) (hmN : m ≤ N) {c L : ℝ}
    (hc : 0 ≤ c) (hL : 0 < L) (hmL : (m : ℝ) ≤ L) (b : Prop) [Decidable b] (hb : b → 0 < m) :
    ∑ σ : Seed N, weight _ σ * (if b then scost A rec c lo m σ x else 0) ≤
        (1 + 4 * cr) * c * Real.sqrt L ∧
      (L ≤ 4 * m → ∑ σ : Seed N, weight _ σ * (if b then scost A rec c lo m σ x else 0) ≤
        4 * ((1 + 4 * cr) * c) * (phi A rec x (lo, lo + m) / L)) := by
  have hK : 0 ≤ (1 + 4 * cr) * c := mul_nonneg (by linarith [cr_pos]) hc
  have hΦ := phi_nonneg (A := A) (rec := rec) (x := x) (lo, lo + m)
  by_cases hb' : b
  · simp only [hb', ↓reduceIte]
    have h := scost_mean_le (rec := rec) hv (hb hb') hmN hc
    have hr : rank (lo, lo + m) = m := by
      unfold rank
      exact Nat.add_sub_cancel_left lo m
    have hle := phi_le (rec := rec) hv
    rw [hr] at hle
    have ht := NeighborOr.child_term_le hK hΦ hle hL hmL
    exact ⟨h.trans ht.2.1, fun h4 => h.trans (ht.2.2 h4)⟩
  · simp only [hb', ↓reduceIte, mul_zero, sum_const_zero]
    exact ⟨mul_nonneg hK (Real.sqrt_nonneg _), fun _ =>
      mul_nonneg (mul_nonneg (by norm_num) hK) (div_nonneg hΦ hL.le)⟩

theorem acost_of_term {c : ℝ} {r : Fin (qLen u)} {t : Seed (rank u) × Seed (rank u)} {b : Bool}
    (h : primary A rec u r x = .term b) : acost A rec c u r t x = 0 := by
  unfold acost
  rw [h]

theorem acost_of_erase {c : ℝ} {r : Fin (qLen u)} {t : Seed (rank u) × Seed (rank u)} {w v : ℕ}
    (h : primary A rec u r x = .erase w v) :
    acost A rec c u r t x =
      2 * ((if u.1 < w then scost A rec c u.1 (w - u.1) t.1 x else 0) +
        (if v < u.2 then scost A rec c v (u.2 - v) t.2 x else 0)) := by
  unfold acost
  rw [h]

/-- **The expected auxiliary load at a pivot** is at most `8 (1 + 4 cr) c Φ / L` after a
small erasure and `12 (1 + 4 cr) c √d` after a large one, `d` the band mass. -/
theorem aux_mean_le (hx : valid A u x) (h17 : 17 ≤ rank u) {c : ℝ} (hc : 0 ≤ c)
    (r : Fin (qLen u)) :
    ∑ t : Seed (rank u) × Seed (rank u), weight _ t * acost A rec c u r t x ≤
      8 * ((1 + 4 * cr) * c) * (phi A rec x u / rank u) +
        12 * ((1 + 4 * cr) * c) * bandRoot A rec x u (A.start x (pivot u r)) := by
  have hK : 0 ≤ (1 + 4 * cr) * c := mul_nonneg (by linarith [cr_pos]) hc
  have hL : (0 : ℝ) < rank u := by exact_mod_cast (by omega : 0 < rank u)
  have hΦ := phi_nonneg (A := A) (rec := rec) (x := x) u
  have hB := bandRoot_nonneg (A := A) (rec := rec) (x := x) (u := u) (A.start x (pivot u r))
  have hs := NeighborOr.start_pivot_mem hx r
  have h0 : 0 ≤ 8 * ((1 + 4 * cr) * c) * (phi A rec x u / rank u) +
      12 * ((1 + 4 * cr) * c) * bandRoot A rec x u (A.start x (pivot u r)) := by
    have := div_nonneg hΦ hL.le
    positivity
  rcases hp : primary A rec u r x with b | ⟨w, v⟩
  · simp only [acost_of_term hp, mul_zero, sum_const_zero]
    exact h0
  obtain ⟨hv, hw, haw, hws, hsv, hvb, hwb, hvb', -, -⟩ := classify_erase hx hs hp
  obtain ⟨⟨-, hsh⟩, -, -⟩ := NeighborOr.mem_subStarts.1 hs
  have hwv : w ≤ v := hws.trans ((lt_stop hsh).le.trans hsv)
  simp only [acost_of_erase hp]
  have e : ∑ t : Seed (rank u) × Seed (rank u), weight _ t *
      (2 * ((if u.1 < w then scost A rec c u.1 (w - u.1) t.1 x else 0) +
        (if v < u.2 then scost A rec c v (u.2 - v) t.2 x else 0))) =
      2 * (∑ σ : Seed (rank u), weight _ σ *
          (if u.1 < w then scost A rec c u.1 (w - u.1) σ x else 0) +
        ∑ σ : Seed (rank u), weight _ σ *
          (if v < u.2 then scost A rec c v (u.2 - v) σ x else 0)) := by
    rw [← NeighborOr.expect_fst (T := Seed (rank u))
        (fun σ => if u.1 < w then scost A rec c u.1 (w - u.1) σ x else 0),
      ← NeighborOr.expect_snd (R := Seed (rank u))
        (fun σ => if v < u.2 then scost A rec c v (u.2 - v) σ x else 0),
      ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun t _ => by ring
  rw [e]
  have hv1 : valid A (u.1, u.1 + (w - u.1)) x := by
    rw [Nat.add_sub_cancel' haw]
    exact ⟨haw, hx.2.1, hwb⟩
  have hv2 : valid A (v, v + (u.2 - v)) x := by
    rw [Nat.add_sub_cancel' hvb]
    exact ⟨hvb, hvb', hx.2.2⟩
  have hm1 : w - u.1 ≤ rank u := by unfold rank; omega
  have hm2 : u.2 - v ≤ rank u := by unfold rank; omega
  have c1 := child_mean_le (rec := rec) hv1 hm1 hc hL (by exact_mod_cast hm1) (u.1 < w)
    (fun h => by omega)
  have c2 := child_mean_le (rec := rec) hv2 hm2 hc hL (by exact_mod_cast hm2) (v < u.2)
    (fun h => by omega)
  rw [Nat.add_sub_cancel' haw] at c1
  rw [Nat.add_sub_cancel' hvb] at c2
  by_cases hd : 8 * (v - w) ≤ rank u
  · -- a small erasure: both children have mass at least `L / 4`
    obtain ⟨hl1, hl2⟩ := band_large hx r hp hd
    have e1 := c1.2 (by exact_mod_cast hl1)
    have e2 := c2.2 (by exact_mod_cast hl2)
    have hres := phi_restrict (rec := rec) hx hwb haw hwv hvb
    have hsum : 4 * ((1 + 4 * cr) * c) * (phi A rec x (u.1, w) / rank u) +
        4 * ((1 + 4 * cr) * c) * (phi A rec x (v, u.2) / rank u) ≤
          4 * ((1 + 4 * cr) * c) * (phi A rec x u / rank u) := by
      rw [← mul_add, ← add_div]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hres hL.le) (by linarith)
    nlinarith
  · -- a large erasure: `√L ≤ 3 √d`
    have h9 : (rank u : ℝ) ≤ 9 * ((v - w : ℕ) : ℝ) := by
      exact_mod_cast (by omega : rank u ≤ 9 * (v - w))
    have hband : bandRoot A rec x u (A.start x (pivot u r)) = Real.sqrt ((v - w : ℕ) : ℝ) := by
      unfold bandRoot
      rw [hw, hv]
    have hroot : Real.sqrt (rank u) ≤ 3 * Real.sqrt ((v - w : ℕ) : ℝ) := by
      calc Real.sqrt (rank u) ≤ Real.sqrt (9 * ((v - w : ℕ) : ℝ)) := Real.sqrt_le_sqrt h9
        _ = 3 * Real.sqrt ((v - w : ℕ) : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    rw [hband] at h0 ⊢
    have e1 := c1.1
    have e2 := c2.1
    have hq := mul_le_mul_of_nonneg_left hroot hK
    have h8 : 0 ≤ 8 * ((1 + 4 * cr) * c) * (phi A rec x u / rank u) := by
      have := div_nonneg hΦ hL.le
      positivity
    nlinarith

/-! ## The expected preparation -/

/-- **The preparation ledger**: the expected primary and auxiliary load of a round is
paid by the saving `κ c Φ / (10 L)`. -/
theorem preparation (hx : valid A u x) (h17 : 17 ≤ rank u) {c : ℝ} (hc : 0 ≤ c) :
    ∑ r : Fin (qLen u), weight _ r * (pcost A rec c u x (A.start x (pivot u r)) +
      ∑ t : Seed (rank u) × Seed (rank u), weight _ t * acost A rec c u r t x) ≤
    ∑ r : Fin (qLen u), weight _ r * (kap * c * phi A rec x u / rank u / 10) := by
  have hq0 : 0 < qLen u := NeighborOr.qLen_pos h17
  have : Nonempty (Fin (qLen u)) := ⟨⟨0, hq0⟩⟩
  have hL : (0 : ℝ) < rank u := by exact_mod_cast (by omega : 0 < rank u)
  have hq : (0 : ℝ) < qLen u := by exact_mod_cast hq0
  have hq5 : (rank u : ℝ) ≤ 5 * qLen u := by exact_mod_cast NeighborOr.qLen_ge h17
  have hΦ := phi_nonneg (A := A) (rec := rec) (x := x) u
  have hcr := cr_pos
  have hK : 0 ≤ (1 + 4 * cr) * c := mul_nonneg (by linarith) hc
  rw [← sum_mul, weight_sum, one_mul]
  let G : ℕ → ℝ := fun s => pcost A rec c u x s + 12 * ((1 + 4 * cr) * c) * bandRoot A rec x u s
  have hpt : ∀ r : Fin (qLen u), pcost A rec c u x (A.start x (pivot u r)) +
      ∑ t : Seed (rank u) × Seed (rank u), weight _ t * acost A rec c u r t x ≤
        G (A.start x (pivot u r)) + 8 * ((1 + 4 * cr) * c) * (phi A rec x u / rank u) := by
    intro r
    have h := aux_mean_le (rec := rec) hx h17 hc r
    simp only [G]
    linarith
  have hG : ∑ r : Fin (qLen u), G (A.start x (pivot u r)) ≤
      (2 * c * (1 + 19 / 2 * cr) + 18 * ((1 + 4 * cr) * c)) * phi A rec x u := by
    refine (NeighborOr.sum_pivot_le hx G fun s _ => ?_).trans ?_
    · exact add_nonneg (pcost_nonneg hc s) (mul_nonneg (by positivity) (bandRoot_nonneg s))
    · have e : ∑ s ∈ subStarts A x u, (A.mass x s : ℝ) * G s =
          ∑ s ∈ subStarts A x u, (A.mass x s : ℝ) * pcost A rec c u x s +
            12 * ((1 + 4 * cr) * c) * ∑ s ∈ subStarts A x u,
              (A.mass x s : ℝ) * bandRoot A rec x u s := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun s _ => by simp only [G]; ring
      have h1 := sum_pcost_le (rec := rec) hx hc
      have h2 := band_average (rec := rec) hx
      have h2' : ∑ s ∈ subStarts A x u, (A.mass x s : ℝ) * bandRoot A rec x u s ≤
          3 / 2 * phi A rec x u := h2
      have h3 := mul_le_mul_of_nonneg_left h2' (by positivity : 0 ≤ 12 * ((1 + 4 * cr) * c))
      rw [e]
      nlinarith
  set M := (2 * c * (1 + 19 / 2 * cr) + 18 * ((1 + 4 * cr) * c)) * phi A rec x u with hM
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) hΦ
  calc ∑ r : Fin (qLen u), weight _ r * (pcost A rec c u x (A.start x (pivot u r)) +
        ∑ t : Seed (rank u) × Seed (rank u), weight _ t * acost A rec c u r t x)
      ≤ ∑ r : Fin (qLen u), weight _ r *
          (G (A.start x (pivot u r)) + 8 * ((1 + 4 * cr) * c) * (phi A rec x u / rank u)) :=
        sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hpt r) (weight_nonneg _ r)
    _ = (∑ r : Fin (qLen u), G (A.start x (pivot u r))) / qLen u +
          8 * ((1 + 4 * cr) * c) * (phi A rec x u / rank u) := by
        rw [weighted_sum_eq, Fintype.card_fin, sum_add_distrib, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, add_div]
        field_simp
    _ ≤ M / qLen u + 8 * ((1 + 4 * cr) * c) * (phi A rec x u / rank u) := by
        gcongr
    _ ≤ kap * c * phi A rec x u / rank u / 10 := by
        have h1 : M / qLen u ≤ 5 * M / rank u := by
          rw [div_le_div_iff₀ hq hL]
          nlinarith
        have h2 : 8 * ((1 + 4 * cr) * c) * (phi A rec x u / rank u) =
            8 * ((1 + 4 * cr) * c) * phi A rec x u / rank u := by ring
        have h3 : kap * c * phi A rec x u / rank u / 10 =
            1000 * (1 + cr) * c * phi A rec x u / rank u := by
          unfold kap
          ring
        have h4 : 5 * M + 8 * ((1 + 4 * cr) * c) * phi A rec x u ≤
            1000 * (1 + cr) * c * phi A rec x u := by
          rw [hM]
          nlinarith [mul_nonneg hc hΦ, mul_nonneg (mul_nonneg hcr.le hc) hΦ]
        have h5 : 5 * M / rank u + 8 * ((1 + 4 * cr) * c) * phi A rec x u / rank u ≤
            1000 * (1 + cr) * c * phi A rec x u / rank u := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right h4 hL.le
        linarith

/-! ## The base case -/

/-- **The base budget**: twice the cost `L · c √L` of locating every tick of a subhost
of mass `0 < L ≤ 16` is at most its budget `B (10000 √L - Φ / L)`, `B = κ c`. -/
theorem base_le_budget {c : ℝ} (hc : 0 ≤ c) {L : ℕ} (hL0 : 0 < L) (hL : L ≤ 16) {Φ : ℝ}
    (hΦ : Φ ≤ L * Real.sqrt L) :
    2 * (L * (c * Real.sqrt L)) ≤ ReciprocalWeightBudget.budget (kap * c) L Φ := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  have hp : Φ / L ≤ Real.sqrt L := (div_le_iff₀ hLr).2 (by linarith)
  have hL16 : (L : ℝ) ≤ 16 := by exact_mod_cast hL
  have hs := Real.sqrt_nonneg (L : ℝ)
  have h1 := mul_le_mul_of_nonneg_left hp hc
  have h2 := mul_nonneg hc hs
  have h3 : (L : ℝ) * (c * Real.sqrt L) ≤ 16 * (c * Real.sqrt L) :=
    mul_le_mul_of_nonneg_right hL16 h2
  have h4 : 0 ≤ c * (10000 * Real.sqrt L - Φ / L) := by nlinarith
  have h5 : 0 ≤ cr * (c * (10000 * Real.sqrt L - Φ / L)) := mul_nonneg cr_pos.le h4
  unfold ReciprocalWeightBudget.budget kap
  nlinarith

end MonoidProduct.HiddenAtoms.Cip
