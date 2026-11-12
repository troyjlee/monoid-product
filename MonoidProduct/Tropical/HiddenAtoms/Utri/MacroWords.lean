import MonoidProduct.Tropical.HiddenAtoms.Utri.MacroPayload

set_option linter.style.header false

/-!
# Correctness and size of the paid capped source words

The geometric part of the payload in `hid:macro-locator` of
`square-root-products-and-optimization.tex`, for pure letters of width `k + 4`.  `q` is the last
hull of the inputs considered, `p` a host tick, and `lft`, `rgt` the incident boundaries of the
macro-atom of `p` (as `round_correct` provides them).

* `payload_eq`: the payload is the capped source word of the macro-atom of `p`.  The paid spans
  are the actual hull spans (`winSpan_hull`), so the clamps are inactive; the gaps contain no
  whole hull, since a hull inside one would have its midpoint strictly between two consecutive
  macro boundaries; and the center window `[nhi H_{i-1}, nhi H_i)` of the source is the gap
  followed by the word of `H_i` (`nhi_le_center_iff`, `center_lt_nlo_iff`).
* `payCost_le` (`hid:macro-profile`): `payCost ≤ 200 a √D_i` for `a ≥ 4 κ`: the incident hulls
  have length at most `2 D_i`, the gap reach `nhi (right) - nlo (left)` is at most `2 D_i`, and the
  tail after `q` is shorter than `D_i` (`hid:midpoint-separation`).
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.HiddenAtoms.NeighborOr
open MonoidProduct.Tropical.CappedProduct

variable {k D : ℕ} {X P : Type} {A : Partition X P} {L : ℕ × ℕ × P → TMat (k + 4)} {τ : ℝ}
  {q : DyadicNode D} {x : X}

/-- A center-assigned word whose window ends are characterized by two ticks is the left-end
product between them. -/
private theorem mw_cprod_eq {a b : ℝ} {g₁ g₂ : ℕ}
    (ha : ∀ s ∈ A.starts x, a ≤ A.center x s ↔ g₁ ≤ s)
    (hb : ∀ s ∈ A.starts x, A.center x s < b ↔ s < g₂) :
    cprod A L a b x = hprod A L (g₁, g₂) x := by
  have h : cStarts A x a b = subStarts A x (g₁, g₂) := by
    ext s
    rw [mem_cStarts, mem_subStarts]
    constructor
    · rintro ⟨hs, h1, h2⟩
      exact ⟨hs, (ha s hs).1 h1, (hb s hs).1 h2⟩
    · rintro ⟨hs, h1, h2⟩
      exact ⟨hs, (ha s hs).2 h1, (hb s hs).2 h2⟩
  rw [cprod, h]
  rfl

/-- **The span of a hull**: its paid span is its actual whole-atom span `[f, e)`, which
contains its midpoint; its word is the left-end product of the span, and an atom is centered
at or after the hull's right end exactly when it starts at or after `e`. -/
private theorem mw_hull (hL : ∀ w, IsPure (L w)) {u : DyadicNode D} (hu : IsHull A L τ x u) :
    ∃ f e : ℕ, nodeSpan A u x = some (f, e) ∧ f ∈ A.starts x ∧
      (nlo A u : ℝ) ≤ A.center x f ∧ e ∈ A.bd x ∧ f < nmid A u ∧ nmid A u < e ∧
      nprod A L u x = hprod A L (f, e) x ∧
      ∀ s ∈ A.starts x, (nhi A u : ℝ) ≤ A.center x s ↔ e ≤ s := by
  have hne := hull_nonempty hL hu
  obtain ⟨-, h1, h2, -⟩ := hull_span hL hu hne
  have hmin := mem_cStarts.1 ((nStarts A x u).min'_mem hne)
  have hmax := mem_cStarts.1 ((nStarts A x u).max'_mem hne)
  exact ⟨_, _, winSpan_hull hL hu hne, hmin.1, hmin.2.1, (stop_mem (mem_starts.1 hmax.1).2).1,
    h1, h2, cprod_eq_hprod_span L hne, fun s hs => nhi_le_center_iff hne hs⟩

/-- **The left end of the gap**: `srcLeft` is a boundary at or after the host's left end;
an atom is centered at or after the source's left end exactly when it starts at or after
`srcLeft`; and a hull starting at or after `srcLeft` has its midpoint after the left macro
boundary. -/
private theorem mw_left (hL : ∀ w, IsPure (L w)) {lft : Option (DyadicNode D)}
    (hlv : ∀ v, lft = some v → v ∈ preHulls A L τ q x) :
    srcLeft A lft x ∈ A.bd x ∧ A.lo ≤ srcLeft A lft x ∧
      (∀ s ∈ A.starts x,
        ((lft.elim A.lo (nhi A) : ℕ) : ℝ) ≤ A.center x s ↔ srcLeft A lft x ≤ s) ∧
      ∀ u : DyadicNode D, IsHull A L τ x u → srcLeft A lft x ≤ nlo A u →
        lft.elim A.lo (nmid A) < nmid A u := by
  rcases lft with _ | v
  · refine ⟨A.lo_mem x, le_rfl, fun s hs => ?_, fun u hu h => h.trans_lt (nlo_lt_nmid hL hu).1⟩
    have h1 := lo_le_of_mem (mem_starts.1 hs).1
    have h2 := start_lt_center hs
    have h3 : (A.lo : ℝ) ≤ s := by exact_mod_cast h1
    exact ⟨fun _ => h1, fun _ => by simp only [Option.elim]; linarith⟩
  · have hv := (mem_preHulls.1 (hlv v rfl)).1
    obtain ⟨f, e, hspan, -, -, he, -, hme, -, hce⟩ := mw_hull hL hv
    have hsl : srcLeft A (some v) x = e := by
      simp only [srcLeft, hspan, Option.map_some, Option.getD_some]
      exact max_eq_right ((nlo_lt_nmid hL hv).1.trans hme).le
    rw [hsl]
    exact ⟨he, lo_le_of_mem he, hce,
      fun u hu h => hme.trans_le (h.trans (nlo_lt_nmid hL hu).1.le)⟩

/-- **No hull has its midpoint strictly between** the left macro boundary and the midpoint of
the right hull (of `q` for the last macro-atom): it would be a hull left of `q` whose midpoint
is a macro boundary strictly inside the macro-atom of `p`. -/
private theorem mw_between (hL : ∀ w, IsPure (L w)) (hq : IsLastHull A L τ x q) {p : ℕ}
    {lft rgt : Option (DyadicNode D)}
    (hl : (macroPart A L τ q).start x p = lft.elim A.lo (nmid A))
    (hr : (macroPart A L τ q).stop x p = rgt.elim A.hi (nmid A))
    (hrw : ∀ w, rgt = some w → w ∈ preHulls A L τ q x) {u : DyadicNode D}
    (hu : IsHull A L τ x u) (h1 : lft.elim A.lo (nmid A) < nmid A u)
    (h2 : nmid A u < nmid A (rgt.getD q)) : False := by
  have hu' : u ∈ preHulls A L τ q x := by
    rw [mem_preHulls_iff hq]
    refine ⟨hu, fun h => ?_⟩
    rw [h] at h2
    rcases rgt with _ | w
    · exact lt_irrefl _ h2
    · exact lt_asymm h2 (nmid_lt_nmid_of_mem_preHulls (hrw w rfl))
  have h3 : nmid A u < (macroPart A L τ q).stop x p := by
    rw [hr]
    rcases rgt with _ | w
    · exact h2.trans (nmid_lt_hi hL hq.1)
    · exact h2
  exact not_mem_of_lt_of_lt (A := macroPart A L τ q) (p := p) (nmid_mem_mbd hL hu')
    (hl ▸ h1) h3

/-- **The payload is the capped source word** of the macro-atom of `p`, when `lft` and `rgt`
are its incident boundaries on an input whose last hull is `q`. -/
theorem payload_eq (hL : ∀ w, IsPure (L w)) (hq : IsLastHull A L τ x q)
    (hD : A.hi ≤ A.lo + 2 ^ D) {p : ℕ} (hp' : p < A.hi)
    {lft rgt : Option (DyadicNode D)}
    (hl : (macroPart A L τ q).start x p = lft.elim A.lo (nmid A))
    (hr : (macroPart A L τ q).stop x p = rgt.elim A.hi (nmid A))
    (hlv : ∀ v, lft = some v → v ∈ preHulls A L τ q x)
    (hrw : ∀ w, rgt = some w → w ∈ preHulls A L τ q x) :
    payload A L τ q lft rgt x = cap τ (source A L τ q x ((macroPart A L τ q).start x p)) := by
  have hU : ∀ u : State, IsUtri (hprod A L u x) := fun u =>
    isUtri_hprod (fun w => (hL w).toIsUtri) u x
  have hlt : lft.elim A.lo (nmid A) < rgt.elim A.hi (nmid A) := by
    rw [← hl, ← hr]
    exact start_le_self.trans_lt (lt_stop hp')
  have hsl : srcEnd A L τ q x (lft.elim A.lo (nmid A)) = lft.elim A.lo (nhi A) := by
    rcases lft with _ | v
    · exact srcEnd_lo hL
    · exact srcEnd_nmid (hlv v rfl)
  have hstop : (macroBase A L τ q).stop x ((macroPart A L τ q).start x p) =
      rgt.elim A.hi (nmid A) := by
    rw [← macroPart_stop, stop_start (A := macroPart A L τ q) hp', hr]
  have hsr : srcEnd A L τ q x (rgt.elim A.hi (nmid A)) = rgt.elim A.hi (nhi A) := by
    rcases rgt with _ | w
    · exact srcEnd_hi hL hq.1
    · exact srcEnd_nmid (hrw w rfl)
  rw [source, hstop, hl, hsl, hsr]
  obtain ⟨hg, hglo, hgc, hgmid⟩ := mw_left hL hlv
  rcases rgt with _ | w
  · -- the last macro-atom: the gap up to `q`, the word of `q`, and the tail
    obtain ⟨f, e, hspan, hf, hfc, he, hfm, hme, hqw, -⟩ := mw_hull hL hq.1
    have hlq : lft.elim A.lo (nhi A) ≤ nlo A q := by
      rcases lft with _ | v
      · exact Nat.le_add_right _ _
      · exact (mem_preHulls.1 (hlv v rfl)).2
    have hgf : srcLeft A lft x ≤ f := (hgc f hf).1 (le_trans (by exact_mod_cast hlq) hfc)
    have hmq := nlo_lt_nmid hL hq.1
    have hehi : e ≤ A.hi := le_hi_of_mem he
    have hgr : gapRight A q lft none x = f := by
      simp only [gapRight, Option.getD_none, hspan, Option.map_some, Option.getD_some]
      rw [min_eq_right (hfm.trans hmq.2).le, max_eq_right hgf]
    have htl : tailLeft A q x = e := by
      simp only [tailLeft, hspan, Option.map_some, Option.getD_some]
      rw [max_eq_right (hmq.1.trans hme).le, min_eq_right hehi]
    have hfe : f ≤ e := (hfm.trans hme).le
    have hG1 := gapCap_eq hL hg (mem_starts.1 hf).1 hglo hgf ((mem_starts.1 hf).2.le.trans hD)
      fun u hu h => mw_between hL hq hl hr hrw hu (hgmid u hu h.1)
        (((nlo_lt_nmid hL hu).2.trans_le h.2).trans hfm)
    have hG2 := gapCap_eq hL he (A.hi_mem x) (lo_le_of_mem he) hehi hD fun u hu h =>
      absurd (hq.2 u hu) (not_le.2 ((hmq.1.trans hme).trans_le h.1))
    simp only [payload, hgr, htl, hG1, hG2, hullCap_eq hL hq.1, Option.getD_some, hqw,
      Option.elim_none]
    rw [mw_cprod_eq hgc fun s hs => ⟨fun _ => (mem_starts.1 hs).2, fun _ =>
        (center_lt_stop hs).trans_le (Nat.cast_le.2 stop_le_hi)⟩,
      hprod_split L (u := (srcLeft A lft x, A.hi)) hgf ((mem_starts.1 hf).2.le) x,
      hprod_split L (u := (f, A.hi)) hfe hehi x, ← tmul_assoc, mul, mul,
      ← cap_tmul τ (hU _) (hU _), ← cap_tmul τ ((hU _).tmul (hU _)) (hU _)]
  · -- an inner macro-atom: the gap up to the right hull and its word
    have hw := (mem_preHulls.1 (hrw w rfl)).1
    obtain ⟨f, e, hspan, hf, hfc, he, hfm, hme, hww, hce⟩ := mw_hull hL hw
    have hlw : lft.elim A.lo (nhi A) ≤ nlo A w := by
      rcases lft with _ | v
      · exact Nat.le_add_right _ _
      · exact nhi_le_nlo_of_nmid_lt (mem_preHulls.1 (hlv v rfl)).1 hw hlt
    have hgf : srcLeft A lft x ≤ f := (hgc f hf).1 (le_trans (by exact_mod_cast hlw) hfc)
    have hmw := nlo_lt_nmid hL hw
    have hgr : gapRight A q lft (some w) x = f := by
      simp only [gapRight, Option.getD_some, hspan, Option.map_some]
      rw [min_eq_right (hfm.trans hmw.2).le, max_eq_right hgf]
    have hG1 := gapCap_eq hL hg (mem_starts.1 hf).1 hglo hgf ((mem_starts.1 hf).2.le.trans hD)
      fun u hu h => mw_between hL hq hl hr hrw hu (hgmid u hu h.1)
        (((nlo_lt_nmid hL hu).2.trans_le h.2).trans hfm)
    simp only [payload, hgr, hG1, hullCap_eq hL hw, Option.getD_some, hww, Option.elim_some]
    rw [mw_cprod_eq hgc fun s hs => by rw [← not_le, hce s hs, not_le],
      hprod_split L (u := (srcLeft A lft x, e)) hgf (hfm.trans hme).le x, mul,
      ← cap_tmul τ (hU _) (hU _)]

/-- **The payload costs `O(√D_i)`** at the incident boundaries of the macro-atom of `p`
(`hid:macro-profile`). -/
theorem payCost_le (hL : ∀ w, IsPure (L w)) (hq : IsLastHull A L τ x q) {p : ℕ}
    (hp' : p < A.hi) {lft rgt : Option (DyadicNode D)}
    (hl : (macroPart A L τ q).start x p = lft.elim A.lo (nmid A))
    (hr : (macroPart A L τ q).stop x p = rgt.elim A.hi (nmid A))
    (hlv : ∀ v, lft = some v → v ∈ preHulls A L τ q x)
    (hrw : ∀ w, rgt = some w → w ∈ preHulls A L τ q x)
    {a κ : ℝ} (ha : 0 ≤ a) (hκa : 4 * κ ≤ a) :
    payCost A q a κ lft rgt ≤ 200 * a * Real.sqrt ((macroPart A L τ q).mass x p) := by
  have hlt : lft.elim A.lo (nmid A) < rgt.elim A.hi (nmid A) := by
    rw [← hl, ← hr]
    exact start_le_self.trans_lt (lt_stop hp')
  have hmass : (macroPart A L τ q).mass x p =
      rgt.elim A.hi (nmid A) - lft.elim A.lo (nmid A) := by
    rw [mass, hl, hr]
  -- the right hull `w'` (`q` for the last macro-atom)
  have hw : IsHull A L τ x (rgt.getD q) := by
    rcases rgt with _ | w
    · exact hq.1
    · exact (mem_preHulls.1 (hrw w rfl)).1
  have e1 := two_mul_nmid (A := A) (rgt.getD q) (hull_height_pos hL hw)
  have e2 := nhi_eq (A := A) (rgt.getD q)
  have hmR : nmid A (rgt.getD q) ≤ rgt.elim A.hi (nmid A) := by
    rcases rgt with _ | w
    · exact (nmid_lt_hi hL hq.1).le
    · exact le_rfl
  -- the left hull (the host's left end for the first macro-atom)
  have hleft : 2 * lft.elim A.lo (nmid A) = 2 * lft.elim A.lo (nlo A) + lft.elim 0 len ∧
      lft.elim A.lo (nhi A) = lft.elim A.lo (nlo A) + lft.elim 0 len ∧
      lft.elim A.lo (nhi A) ≤ nlo A (rgt.getD q) := by
    rcases lft with _ | v
    · exact ⟨by simp, by simp, Nat.le_add_right _ _⟩
    · have hv := (mem_preHulls.1 (hlv v rfl)).1
      refine ⟨two_mul_nmid v (hull_height_pos hL hv), nhi_eq v, ?_⟩
      rcases rgt with _ | w
      · exact (mem_preHulls.1 (hlv v rfl)).2
      · exact nhi_le_nlo_of_nmid_lt hv hw hlt
  have hN1 : lft.elim 0 len ≤ 2 * (macroPart A L τ q).mass x p := by
    rw [hmass]
    omega
  have hN2 : len (rgt.getD q) ≤ 2 * (macroPart A L τ q).mass x p := by
    rw [hmass]
    omega
  have hN3 : nhi A (rgt.getD q) - lft.elim A.lo (nlo A) ≤ 2 * (macroPart A L τ q).mass x p := by
    rw [hmass]
    omega
  -- the real bounds
  set m := (macroPart A L τ q).mass x p with hm
  have hS := Real.sqrt_nonneg (m : ℝ)
  have hsq : ∀ n : ℕ, n ≤ 2 * m → Real.sqrt n ≤ Real.sqrt 2 * Real.sqrt m := fun n hn => by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hT1 : lft.elim 0 (fun v => Real.sqrt (len v)) ≤ Real.sqrt 2 * Real.sqrt m := by
    rcases lft with _ | v
    · simp only [Option.elim_none]
      positivity
    · exact hsq _ hN1
  have hT1' : 0 ≤ lft.elim 0 (fun v => Real.sqrt (len v)) := by
    rcases lft with _ | v
    · simp only [Option.elim_none, le_refl]
    · exact Real.sqrt_nonneg _
  have hT4 : rgt.elim (32 * a * Real.sqrt ((A.hi - nlo A q : ℕ) : ℝ)) (fun _ => 0) ≤
      32 * a * Real.sqrt m := by
    rcases rgt with _ | w
    · simp only [Option.elim_none, Option.getD_none] at hmass hleft ⊢
      have : A.hi - nlo A q ≤ m := by omega
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast this))
        (by positivity)
    · simp only [Option.elim_some]
      positivity
  have h2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hk1 : 4 * κ * lft.elim 0 (fun v => Real.sqrt (len v)) ≤
      a * (Real.sqrt 2 * Real.sqrt m) :=
    (mul_le_mul_of_nonneg_right hκa hT1').trans (mul_le_mul_of_nonneg_left hT1 ha)
  have hk2 : 4 * κ * Real.sqrt (len (rgt.getD q)) ≤ a * (Real.sqrt 2 * Real.sqrt m) :=
    (mul_le_mul_of_nonneg_right hκa (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hsq _ hN2) ha)
  have hk3 := mul_le_mul_of_nonneg_left (hsq _ hN3) (by positivity : (0 : ℝ) ≤ 32 * a)
  have hk4 := mul_le_mul_of_nonneg_left (hsq _ hN2) (by positivity : (0 : ℝ) ≤ 6 * a)
  have h5 : a * (Real.sqrt 2 * Real.sqrt m) ≤ 3 / 2 * (a * Real.sqrt m) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right h2 (mul_nonneg ha hS)
  have haS := mul_nonneg ha hS
  unfold payCost
  linarith

end MonoidProduct.HiddenAtoms.Unitriangular
