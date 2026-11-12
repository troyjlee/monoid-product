import MonoidProduct.Tropical.HiddenAtoms.Utri.MacroSearch

set_option linter.style.header false

/-!
# Correctness and termination of the doubling search

The geometric part of `hid:macro-locator` of `square-root-products-and-optimization.tex`, for
pure letters of width `k + 4`.  `q` is the last hull of the inputs considered
(`IsLastHull`), and `p` a host tick.

* `round_correct`: a decisive round names the macro-atom of `p`: its ends are the macro
  boundaries around `p`, and the found hulls lie left of `q`.  An omitted hull between the two
  returned boundaries would be shorter than their distance, hence than `2R`, by disjointness of
  hulls (or the host end, or `q`), and would contradict nearestness.
* `done_of_mass_le`: once `2^r` reaches the mass `D_i` of the macro-atom of `p`, the round is
  decisive: both boundaries lie within `D_i` of `p`, and each incident hull has length at most
  `2 D_i` (`hid:midpoint-separation`).
* `done_firstDone`: the last round of the search is decisive; `two_pow_firstDone_le`:
  `2^firstDone ≤ 2 D_i`, so the search runs to the macro-atom's scale only.
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.HiddenAtoms.NeighborOr

variable {k D : ℕ} {X P : Type} {A : Partition X P} {L : ℕ × ℕ × P → TMat (k + 4)} {τ : ℝ}
  {q : DyadicNode D} {x : X}

/-- The exact geometry of a hull: midpoint, right end, left end in the host, midpoint below the
host's right end. -/
private theorem mr_geom (hL : ∀ w, IsPure (L w)) {u : DyadicNode D} (hu : IsHull A L τ x u) :
    2 * nmid A u = 2 * nlo A u + len u ∧ nhi A u = nlo A u + len u ∧ A.lo ≤ nlo A u ∧
      nmid A u < A.hi :=
  ⟨two_mul_nmid u (hull_height_pos hL hu), nhi_eq u, Nat.le_add_right _ _, nmid_lt_hi hL hu⟩

/-- A node of length at most `2 * 2^r` has height at most `r + 1`. -/
private theorem mr_height_le {u : DyadicNode D} {r : ℕ} (h : len u ≤ 2 * 2 ^ r) :
    u.height ≤ r + 1 := by
  rw [← pow_succ'] at h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h

/-- The left scan's hull lies in the left window and left of `q`. -/
private theorem mr_left_some (hq : IsLastHull A L τ x q) {p r : ℕ} {v : DyadicNode D}
    (hv : (round A L τ q p r x).1 = some v) :
    v ∈ preHulls A L τ q x ∧ leftLo A p r ≤ nmid A v ∧ nmid A v ≤ p ∧
      ∀ u ∈ midHulls (D := D) A L τ x (leftLo A p r) (leftHi A q p r) (r + 1),
        nlo A u ≤ nlo A v := by
  obtain ⟨hm, hmax⟩ := lastMid_eq_some_iff.1 hv
  obtain ⟨hvh, h1, h2, -⟩ := mem_midHulls.1 hm
  have h3 : nmid A v < p + 1 ∧ nmid A v < nmid A q := by
    simp only [leftHi] at h2
    omega
  exact ⟨mem_preHulls.2 ⟨hvh, nhi_le_nlo_of_nmid_lt hvh hq.1 h3.2⟩, h1, by omega, hmax⟩

/-- The right scan's hull lies in the right window and left of `q`. -/
private theorem mr_right_some (hq : IsLastHull A L τ x q) {p r : ℕ} {w : DyadicNode D}
    (hw : (round A L τ q p r x).2 = some w) :
    w ∈ preHulls A L τ q x ∧ p + 1 ≤ nmid A w ∧ nmid A w < p + 1 + 2 ^ r ∧
      ∀ u ∈ midHulls (D := D) A L τ x (p + 1) (rightHi A q p r) (r + 1), nlo A w ≤ nlo A u := by
  obtain ⟨hm, hmin⟩ := firstMid_eq_some_iff.1 hw
  obtain ⟨hwh, h1, h2, -⟩ := mem_midHulls.1 hm
  have h3 : nmid A w < p + 1 + 2 ^ r ∧ nmid A w < nmid A q := by
    simp only [rightHi] at h2
    omega
  exact ⟨mem_preHulls.2 ⟨hwh, nhi_le_nlo_of_nmid_lt hwh hq.1 h3.2⟩, h1, h3.1, hmin⟩

/-- A hull left of `q` with midpoint at most `p`, at least `leftLo`, of length at most `2R`,
lies in the left window. -/
private theorem mr_mem_left {p r : ℕ} {u : DyadicNode D} (hu : u ∈ preHulls A L τ q x)
    (h1 : leftLo A p r ≤ nmid A u) (h2 : nmid A u ≤ p) (h3 : len u ≤ 2 * 2 ^ r) :
    u ∈ midHulls A L τ x (leftLo A p r) (leftHi A q p r) (r + 1) := by
  have := nmid_lt_nmid_of_mem_preHulls hu
  refine mem_midHulls.2 ⟨(mem_preHulls.1 hu).1, h1, ?_, mr_height_le h3⟩
  simp only [leftHi]
  omega

/-- A hull left of `q` with midpoint in `[p + 1, p + 1 + R)`, of length at most `2R`, lies in
the right window. -/
private theorem mr_mem_right {p r : ℕ} {u : DyadicNode D} (hu : u ∈ preHulls A L τ q x)
    (h1 : p + 1 ≤ nmid A u) (h2 : nmid A u < p + 1 + 2 ^ r) (h3 : len u ≤ 2 * 2 ^ r) :
    u ∈ midHulls A L τ x (p + 1) (rightHi A q p r) (r + 1) := by
  have := nmid_lt_nmid_of_mem_preHulls hu
  refine mem_midHulls.2 ⟨(mem_preHulls.1 hu).1, h1, ?_, mr_height_le h3⟩
  simp only [rightHi]
  omega

/-- **The left end named by a round**: a macro boundary in `[lo, p]`; a hull left of `q` with
midpoint beyond it starts after `p + 1 - R`, and does not lie in the left window. -/
private theorem mr_left_end (hL : ∀ w, IsPure (L w)) (hq : IsLastHull A L τ x q) {p r : ℕ}
    (hp : A.lo ≤ p) (hd : (round A L τ q p r x).1.isSome = true ∨ p + 1 ≤ A.lo + 2 ^ r) :
    leftEnd A (round A L τ q p r x) ∈ mbd A L τ q x ∧
      A.lo ≤ leftEnd A (round A L τ q p r x) ∧ leftEnd A (round A L τ q p r x) ≤ p ∧
      ∀ u ∈ preHulls A L τ q x, leftEnd A (round A L τ q p r x) < nmid A u →
        p + 1 ≤ nlo A u + 2 ^ r ∧ (nmid A u ≤ p → len u ≤ 2 * 2 ^ r → False) := by
  have hlL : A.lo ≤ leftLo A p r := le_max_left _ _
  have hlL' : p + 1 - 2 ^ r ≤ leftLo A p r := le_max_right _ _
  rcases ho : (round A L τ q p r x).1 with _ | v
  · rw [ho] at hd
    have hd' : p + 1 ≤ A.lo + 2 ^ r := by simpa using hd
    have hll : leftLo A p r = A.lo := by
      simp only [leftLo]
      omega
    simp only [leftEnd, ho, Option.elim_none]
    refine ⟨(macroPart A L τ q).lo_mem x, le_rfl, hp, fun u hu hlu => ⟨?_, fun h1 h2 => ?_⟩⟩
    · have := (mr_geom hL (mem_preHulls.1 hu).1).2.2.1
      omega
    · exact Finset.ne_empty_of_mem (mr_mem_left hu (by omega) h1 h2) (lastMid_eq_none_iff.1 ho)
  · obtain ⟨hv, h1, h2, hmax⟩ := mr_left_some hq ho
    have hvh := (mem_preHulls.1 hv).1
    have gv := nlo_lt_nmid hL hvh
    simp only [leftEnd, ho, Option.elim_some]
    refine ⟨nmid_mem_mbd hL hv, by omega, h2, fun u hu hlu => ?_⟩
    have hvu := nhi_le_nlo_of_nmid_lt hvh (mem_preHulls.1 hu).1 hlu
    refine ⟨by omega, fun h3 h4 => ?_⟩
    have := hmax u (mr_mem_left hu (by omega) h3 h4)
    omega

/-- **The right end named by a round**: a macro boundary in `(p, hi]`; a hull left of `q`
with midpoint below it ends by `p + R`, and does not lie in the right window. -/
private theorem mr_right_end (hL : ∀ w, IsPure (L w)) (hq : IsLastHull A L τ x q) {p r : ℕ}
    (hp' : p < A.hi) (hd : (round A L τ q p r x).2.isSome = true ∨ nmid A q ≤ p + 1 + 2 ^ r) :
    rightEnd A (round A L τ q p r x) ∈ mbd A L τ q x ∧
      rightEnd A (round A L τ q p r x) ≤ A.hi ∧ p < rightEnd A (round A L τ q p r x) ∧
      ∀ u ∈ preHulls A L τ q x, nmid A u < rightEnd A (round A L τ q p r x) →
        nhi A u ≤ p + 2 ^ r ∧ (p + 1 ≤ nmid A u → len u ≤ 2 * 2 ^ r → False) := by
  have gq := nlo_lt_nmid hL hq.1
  rcases ho : (round A L τ q p r x).2 with _ | w
  · rw [ho] at hd
    have hd' : nmid A q ≤ p + 1 + 2 ^ r := by simpa using hd
    simp only [rightEnd, ho, Option.elim_none]
    refine ⟨(macroPart A L τ q).hi_mem x, le_rfl, hp', fun u hu _ => ?_⟩
    have huq := (mem_preHulls.1 hu).2
    have gu := nlo_lt_nmid hL (mem_preHulls.1 hu).1
    refine ⟨by omega, fun h1 h2 => ?_⟩
    exact Finset.ne_empty_of_mem (mr_mem_right hu h1 (by omega) h2) (firstMid_eq_none_iff.1 ho)
  · obtain ⟨hw, h1, h2, hmin⟩ := mr_right_some hq ho
    have hwh := (mem_preHulls.1 hw).1
    have gw := nlo_lt_nmid hL hwh
    simp only [rightEnd, ho, Option.elim_some]
    refine ⟨nmid_mem_mbd hL hw, (nmid_lt_hi hL hwh).le, by omega, fun u hu hlu => ?_⟩
    have huh := (mem_preHulls.1 hu).1
    have huw := nhi_le_nlo_of_nmid_lt huh hwh hlu
    have gu := nlo_lt_nmid hL huh
    refine ⟨by omega, fun h3 h4 => ?_⟩
    have := hmin u (mr_mem_right hu h3 (by omega) h4)
    omega

/-- **A decisive round names the macro-atom of `p`** (`hid:macro-locator`): on an input whose
last hull is `q`, its ends are the macro boundaries around `p`, and the found hulls lie left of
`q`. -/
theorem round_correct (hL : ∀ w, IsPure (L w)) (hq : IsLastHull A L τ x q) {p r : ℕ}
    (hp : A.lo ≤ p) (hp' : p < A.hi) (hd : Done A q p r (round A L τ q p r x)) :
    (macroPart A L τ q).start x p = leftEnd A (round A L τ q p r x) ∧
      (macroPart A L τ q).stop x p = rightEnd A (round A L τ q p r x) ∧
      (∀ v, (round A L τ q p r x).1 = some v → v ∈ preHulls A L τ q x) ∧
      (∀ w, (round A L τ q p r x).2 = some w → w ∈ preHulls A L τ q x) := by
  obtain ⟨hd1, hd2⟩ := hd
  obtain ⟨hs, hs1, hs2, hsu⟩ := mr_left_end hL hq hp hd1
  obtain ⟨ht, ht1, ht2, htu⟩ := mr_right_end hL hq hp' hd2
  have h := start_stop_eq_of (A := macroPart A L τ q) (x := x) hs ht hs2 ht2 fun b hb hbst => ?_
  · exact ⟨h.1, h.2, fun v h => (mr_left_some hq h).1, fun w h => (mr_right_some hq h).1⟩
  rcases mem_mbd.1 hb with rfl | rfl | ⟨⟨u, hu, rfl⟩, -⟩
  · omega
  · omega
  · obtain ⟨l1, l2⟩ := hsu u hu hbst.1
    obtain ⟨r1, r2⟩ := htu u hu hbst.2
    have gu := mr_geom hL (mem_preHulls.1 hu).1
    rcases le_or_gt (nmid A u) p with h | h
    · exact l2 h (by omega)
    · exact r2 h (by omega)

/-- **The search ends at the macro-atom's scale** (`hid:midpoint-separation`): once `2^r`
reaches the mass of the macro-atom of `p`, the round is decisive. -/
theorem done_of_mass_le (hL : ∀ w, IsPure (L w)) (hq : IsLastHull A L τ x q) {p r : ℕ}
    (hp : A.lo ≤ p) (hp' : p < A.hi) (hr : (macroPart A L τ q).mass x p ≤ 2 ^ r) :
    Done A q p r (round A L τ q p r x) := by
  set mL := (macroPart A L τ q).start x p
  set mR := (macroPart A L τ q).stop x p
  have hs : mL ∈ mbd A L τ q x := start_mem (A := macroPart A L τ q) hp
  have hlo : A.lo ≤ mL := lo_le_start (A := macroPart A L τ q) hp
  have hsp : mL ≤ p := start_le_self
  obtain ⟨ht, hpt⟩ := stop_mem (A := macroPart A L τ q) (x := x) hp'
  have hm : mR - mL ≤ 2 ^ r := hr
  have gq := mr_geom hL hq.1
  have gq' := nlo_lt_nmid hL hq.1
  -- a hull left of `q` with midpoint below `mR` ends by `mR`
  have hnhi : ∀ v ∈ preHulls A L τ q x, nmid A v < mR → nhi A v ≤ mR := by
    intro v hv hvR
    have hvh := mem_preHulls.1 hv
    rcases mem_mbd.1 ht with h | h | ⟨⟨w, hw, hwR⟩, -⟩
    · omega
    · omega
    · have hwh := (mem_preHulls.1 hw).1
      have := nhi_le_nlo_of_nmid_lt hvh.1 hwh (hwR ▸ hvR)
      have := (nlo_lt_nmid hL hwh).1
      omega
  -- a hull left of `q` with midpoint above `mL` starts at or after `mL`
  have hnlo : ∀ w ∈ preHulls A L τ q x, mL < nmid A w → mL ≤ nlo A w := by
    intro w hw hLw
    have hwh := (mem_preHulls.1 hw).1
    rcases mem_mbd.1 hs with h | h | ⟨⟨v, hv, hvL⟩, -⟩
    · have := (mr_geom hL hwh).2.2.1
      omega
    · omega
    · have hvh := (mem_preHulls.1 hv).1
      have := nhi_le_nlo_of_nmid_lt hvh hwh (hvL ▸ hLw)
      have := (nlo_lt_nmid hL hvh).2
      omega
  refine ⟨?_, ?_⟩
  · rcases mem_mbd.1 hs with h | h | ⟨⟨v, hv, hvL⟩, -⟩
    · right
      omega
    · omega
    · left
      have gv := mr_geom hL (mem_preHulls.1 hv).1
      have := hnhi v hv (by omega)
      have hmem := mr_mem_left (p := p) (r := r) hv (by simp only [leftLo]; omega) (by omega)
        (by omega)
      exact Option.isSome_iff_ne_none.2 fun h0 =>
        Finset.ne_empty_of_mem hmem (lastMid_eq_none_iff.1 h0)
  · rcases mem_mbd.1 ht with h | h | ⟨⟨w, hw, hwR⟩, -⟩
    · omega
    · right
      omega
    · left
      have gw := mr_geom hL (mem_preHulls.1 hw).1
      have := hnlo w hw (by omega)
      have hmem := mr_mem_right (p := p) (r := r) hw (by omega) (by omega) (by omega)
      exact Option.isSome_iff_ne_none.2 fun h0 =>
        Finset.ne_empty_of_mem hmem (firstMid_eq_none_iff.1 h0)

/-- The search from scale `2^r` ends at a decisive round or at scale `2^D`. -/
private theorem mr_search_last (p r : ℕ) :
    Done A q p (r + (search A L τ q p r x).length - 1)
        (round A L τ q p (r + (search A L τ q p r x).length - 1) x) ∨
      D ≤ r + (search A L τ q p r x).length - 1 := by
  rw [search]
  split_ifs with h
  · simpa using h
  · have hDr : ¬ D ≤ r := fun h' => h (Or.inr h')
    have ih := mr_search_last p (r + 1)
    have e : r + ((search A L τ q p (r + 1) x).length + 1) - 1 =
        r + 1 + (search A L τ q p (r + 1) x).length - 1 := by omega
    rw [List.length_cons, e]
    exact ih
termination_by D - r
decreasing_by omega

/-- On an input whose last hull is `q`, the last round of the search is decisive. -/
theorem done_firstDone (hL : ∀ w, IsPure (L w)) (hq : IsLastHull A L τ x q)
    (hD : A.hi ≤ A.lo + 2 ^ D) {p : ℕ} (hp : A.lo ≤ p) (hp' : p < A.hi) :
    Done A q p (firstDone A L τ q p x) (round A L τ q p (firstDone A L τ q p x) x) := by
  have h := mr_search_last (A := A) (L := L) (τ := τ) (q := q) (x := x) p 0
  rw [Nat.zero_add] at h
  rcases h with h | h
  · exact h
  · refine done_of_mass_le hL hq hp hp' ?_
    have h1 : (macroPart A L τ q).stop x p ≤ A.hi := stop_le_hi
    have h2 : A.lo ≤ (macroPart A L τ q).start x p := lo_le_start (A := macroPart A L τ q) hp
    have h3 : 2 ^ D ≤ 2 ^ firstDone A L τ q p x := Nat.pow_le_pow_right (by norm_num) h
    change (macroPart A L τ q).stop x p - (macroPart A L τ q).start x p ≤ _
    omega

/-- **The search runs to the macro-atom's scale only**: `2^firstDone ≤ 2 D_i`. -/
theorem two_pow_firstDone_le (hL : ∀ w, IsPure (L w)) (hq : IsLastHull A L τ x q)
    {p : ℕ} (hp : A.lo ≤ p) (hp' : p < A.hi) :
    2 ^ firstDone A L τ q p x ≤ 2 * (macroPart A L τ q).mass x p := by
  set m := (macroPart A L τ q).mass x p
  have hm1 : 0 < m := mass_pos (A := macroPart A L τ q) hp'
  have hle : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
  have h1 := firstDone_le_of_done (done_of_mass_le hL hq hp hp' hle)
  have h2 : 2 ^ Nat.clog 2 m ≤ 2 * m := by
    rcases Nat.lt_or_ge 1 m with h | h
    · have h3 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
      have h4 : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) h
      calc 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m).pred := by
              rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h4]
        _ ≤ 2 * m := by omega
    · rw [show m = 1 by omega, Nat.clog_one_right]
      norm_num
  exact (Nat.pow_le_pow_right (by norm_num) h1).trans h2

end MonoidProduct.HiddenAtoms.Unitriangular
