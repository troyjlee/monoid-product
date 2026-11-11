import MonoidProduct.Tropical.HiddenAtoms.Coverage

set_option linter.style.header false

/-!
# Base anchors for the inflated scans

The anchor argument in the proof of `mass:inflation` of
`square-root-products-and-optimization.tex`.  An inflated scan at scale `R`
of a window `[a, b)` looks at the base point `p = a/(2h+1)` (first scan) or
`p = b/(2h+1)` (last scan) and makes two base scans there:

* `anchorF x R p`: the first base center in `[p, p + 4R)` of mass at most `8R`;
* `anchorL x R p`: the last base center in `[p - 4R, p)` of mass at most `8R`.

`firstTarget_loc` and `lastTarget_loc` locate the first (last) eligible
inflated atom, coming from the base atom `s`, relative to `p`.  Either `p` lies
in the span of the `h`-neighbourhood of `s`, and then one anchor is a base atom
of that neighbourhood (`anchor_of_between`), or `p` lies in the base atom just
before (just after) the neighbourhood, within distance `R` of it, and then the
first (last) anchor is that atom or the outermost atom of the neighbourhood
(`anchorF_of_before`, `anchorL_of_after`).  In every case an anchor lies within
`h + 1` atoms of `s`, so the walks from it cover the neighbourhood
(`covered_first`, `covered_last`).
-/

namespace MonoidProduct.HiddenAtoms.Partition

open Finset

variable {X P : Type} {A : Partition X P} {x : X}

/-- The first anchor: the first base center in `[p, p + 4R)` of mass at most `8R`. -/
noncomputable def anchorF (A : Partition X P) (x : X) (R p : ℝ) : Option (ℕ × ℕ × P) :=
  A.firstIn x (4 * R) p (p + 4 * R)

/-- The last anchor: the last base center in `[p - 4R, p)` of mass at most `8R`. -/
noncomputable def anchorL (A : Partition X P) (x : X) (R p : ℝ) : Option (ℕ × ℕ × P) :=
  A.lastIn x (4 * R) (p - 4 * R) p

/-! ## The two anchor scans -/

theorem center_le_stop {s : ℕ} (hs : s ∈ A.starts x) : A.center x s ≤ A.stop x s :=
  (center_lt_stop hs).le

/-- **A small atom whose closed span contains `p`** is returned by one of the
two anchor scans. -/
theorem anchor_of_between {R p : ℝ} (hR : 0 < R) {s : ℕ} (hs : s ∈ A.starts x)
    (h1 : (s : ℝ) ≤ p) (h2 : p ≤ A.nextB x s) (hm : (A.mass x s : ℝ) ≤ 2 * R) :
    A.anchorF x R p = some (A.locate x s) ∨ A.anchorL x R p = some (A.locate x s) := by
  have hc := center_of_mem hs
  have h0 : (0 : ℝ) ≤ A.mass x s := Nat.cast_nonneg _
  have hstop : ((A.nextB x s : ℕ) : ℝ) = s + A.mass x s := by
    rw [mass_eq_nextB_sub (mem_starts.1 hs).1 (mem_starts.1 hs).2]; ring
  by_cases hcp : p ≤ A.center x s
  · left
    refine firstIn_eq_of (mem_candidates.2 ⟨hs, hcp, by rw [hc]; linarith, by linarith⟩)
      fun s' hs' => ?_
    obtain ⟨hs'', h3, -, -⟩ := mem_candidates.1 hs'
    by_contra hlt
    have := center_lt_of_lt (mem_starts.1 hs).1 hs'' (not_le.1 hlt)
    linarith
  · right
    have hcp := not_le.1 hcp
    refine lastIn_eq_of (mem_candidates.2 ⟨hs, by rw [hc]; linarith, hcp, by linarith⟩)
      fun s' hs' => ?_
    obtain ⟨hs'', -, h3, -⟩ := mem_candidates.1 hs'
    by_contra hlt
    have := nextB_lt_center hs'' (not_le.1 hlt)
    linarith

/-- **`p` in the atom just before a small atom starting within `R` of it**: the
first anchor is one of these two atoms. -/
theorem anchorF_of_before {R p : ℝ} (hR : 0 < R) {s : ℕ} (hs : s ∈ A.starts x)
    (h1 : (s : ℝ) ≤ p) (h2 : p < A.nextB x s) (hn : A.nextB x s ∈ A.starts x)
    (h3 : (A.nextB x s : ℝ) ≤ p + R) (hm : (A.mass x (A.nextB x s) : ℝ) ≤ 2 * R) :
    A.anchorF x R p = some (A.locate x s) ∨
      A.anchorF x R p = some (A.locate x (A.nextB x s)) := by
  have hc := center_of_mem hn
  have h0 : (0 : ℝ) ≤ A.mass x (A.nextB x s) := Nat.cast_nonneg _
  have hmem : A.nextB x s ∈ A.candidates x (4 * R) p (p + 4 * R) :=
    mem_candidates.2 ⟨hn, by rw [hc]; linarith, by rw [hc]; linarith, by linarith⟩
  have hne : (A.candidates x (4 * R) p (p + 4 * R)).Nonempty := ⟨_, hmem⟩
  set m := (A.candidates x (4 * R) p (p + 4 * R)).min' hne
  have hmc := min'_mem _ hne
  have hmle : m ≤ A.nextB x s := min'_le _ _ hmem
  have hsm : s ≤ m := by
    by_contra hlt
    obtain ⟨hm', h4, -, -⟩ := mem_candidates.1 hmc
    have := center_lt_of_lt (mem_starts.1 hs).1 hm' (not_le.1 hlt)
    linarith
  have hfirst : A.anchorF x R p = some (A.locate x m) :=
    firstIn_eq_of hmc fun s' hs' => min'_le _ _ hs'
  rcases hsm.lt_or_eq with hsm | hsm
  · right
    have : m = A.nextB x s := by
      rcases hmle.lt_or_eq with hlt | heq
      · exact absurd (nextB_le (mem_starts.1 (candidates_subset hmc)).1 hsm) (not_le.2 hlt)
      · exact heq
    rw [hfirst, this]
  · left
    rw [hfirst, ← hsm]

/-- **`p` in the atom just after a small atom ending within `R` of it**: the last
anchor is one of these two atoms. -/
theorem anchorL_of_after {R p : ℝ} (hR : 0 < R) {s : ℕ} (hs : s ∈ A.starts x)
    (h1 : (s : ℝ) < p) (h2 : p ≤ A.nextB x s) (hlo : A.lo < s)
    (h3 : p - R ≤ s) (hm : (A.mass x (A.prevB x s) : ℝ) ≤ 2 * R) :
    A.anchorL x R p = some (A.locate x s) ∨
      A.anchorL x R p = some (A.locate x (A.prevB x s)) := by
  have hsb := (mem_starts.1 hs).1
  have hw : A.prevB x s ∈ A.starts x :=
    mem_starts.2 ⟨prevB_mem, (prevB_lt hlo).trans (mem_starts.1 hs).2⟩
  have hc := center_of_mem hw
  have hstop : ((A.nextB x (A.prevB x s) : ℕ) : ℝ) = A.prevB x s + A.mass x (A.prevB x s) := by
    rw [mass_eq_nextB_sub (mem_starts.1 hw).1 (mem_starts.1 hw).2]; ring
  rw [nextB_prevB hsb hlo] at hstop
  have h0 : (0 : ℝ) ≤ A.mass x (A.prevB x s) := Nat.cast_nonneg _
  have hmem : A.prevB x s ∈ A.candidates x (4 * R) (p - 4 * R) p :=
    mem_candidates.2 ⟨hw, by rw [hc]; linarith, by rw [hc]; linarith, by linarith⟩
  have hne : (A.candidates x (4 * R) (p - 4 * R) p).Nonempty := ⟨_, hmem⟩
  set m := (A.candidates x (4 * R) (p - 4 * R) p).max' hne
  have hmc := max'_mem _ hne
  have hmle : A.prevB x s ≤ m := le_max' _ _ hmem
  have hms : m ≤ s := by
    by_contra hlt
    obtain ⟨hm', -, h4, -⟩ := mem_candidates.1 hmc
    have := nextB_lt_center hm' (not_le.1 hlt)
    linarith
  have hlast : A.anchorL x R p = some (A.locate x m) :=
    lastIn_eq_of hmc fun s' hs' => le_max' _ _ hs'
  rcases hms.lt_or_eq with hms | hms
  · right
    have : m = A.prevB x s := by
      rcases hmle.lt_or_eq with hlt | heq
      · exact absurd (le_prevB (mem_starts.1 (candidates_subset hmc)).1 hms) (not_le.2 hlt)
      · exact heq.symm
    rw [hlast, this]
  · left
    rw [hlast, hms]

/-! ## Offsets -/

/-- Iterating `nextB` from a boundary that reaches a start below `hi` stays below
`hi` on the way. -/
theorem nextB_iter_lt_of {b s k : ℕ} (hb : b ∈ A.bd x) (hs : s < A.hi)
    (hk : (A.nextB x)^[k] b = s) {i : ℕ} (hi : i < k) : (A.nextB x)^[i] b < A.hi := by
  by_contra hge
  have heq : (A.nextB x)^[i] b = A.hi :=
    le_antisymm (nextB_iter_le_hi i hb) (not_lt.1 hge)
  have : (A.nextB x)^[k] b = A.hi := by
    have hk' : k = (k - i) + i := by omega
    rw [hk', Function.iterate_add_apply, heq, nextB_iter_hi]
  omega

/-- **A base atom inside the neighbourhood of `s`** is within `h` steps of `s`. -/
theorem offset_of_within {h s sj : ℕ} (hs : s ∈ A.starts x) (hsj : sj ∈ A.starts x)
    (h1 : (A.prevB x)^[h] s ≤ sj) (h2 : sj < (A.nextB x)^[h + 1] s) :
    (∃ k ≤ h, (A.nextB x)^[k] sj = s) ∨ (∃ k ≤ h, (A.nextB x)^[k] s = sj) := by
  obtain ⟨hsb, hsh⟩ := mem_starts.1 hs
  obtain ⟨hjb, hjh⟩ := mem_starts.1 hsj
  rcases le_or_gt sj s with hle | hlt
  · obtain ⟨k, hk⟩ := exists_nextB_iter hjb hsb hle
    refine Or.inl ⟨k, ?_, hk⟩
    by_contra hkh
    have hlt' : ∀ i < k, (A.nextB x)^[i] sj < A.hi := fun i hi => nextB_iter_lt_of hjb hsh hk hi
    have e := prevB_iter_nextB_iter' (k := h) hjb hlt' (by omega)
    rw [hk] at e
    have : sj < (A.nextB x)^[k - h] sj := by
      have hk1 : k - h = (k - h - 1) + 1 := by omega
      rw [hk1, Function.iterate_succ_apply]
      exact (lt_nextB hjh).trans_le (self_le_nextB_iter _ nextB_mem)
    omega
  · obtain ⟨k, hk⟩ := exists_nextB_iter hsb hjb hlt.le
    refine Or.inr ⟨k, ?_, hk⟩
    by_contra hkh
    have := nextB_iter_mono_k (x := x) (b := s) (j := h + 1) (k := k) (by omega) hsb
    omega

/-! ## Locating the first and last eligible inflated atoms -/

variable (h : ℕ)

theorem inflY_cast_bounds {b : ℕ} (hb : b ∈ A.bd x) :
    ((2 * h + 1 : ℕ) : ℝ) * (A.prevB x)^[h] b ≤ A.inflY x h b ∧
      (A.inflY x h b : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) * (A.nextB x)^[h] b := by
  obtain ⟨h1, h2⟩ := inflY_bounds (x := x) h hb
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem inflY_nextB_le (s : ℕ) :
    (A.inflY x h (A.nextB x s) : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) * (A.nextB x)^[h + 1] s := by
  rw [nextB_iter_succ]
  exact (inflY_cast_bounds h nextB_mem).2

theorem span_eq_sub {s : ℕ} (hs : s ∈ A.starts x) :
    (((A.nextB x)^[h + 1] s - (A.prevB x)^[h] s : ℕ) : ℝ) =
      (A.inflY x h (A.nextB x s) : ℝ) - A.inflY x h s := by
  rw [inflMass_eq h (mem_starts.1 hs).1 (mem_starts.1 hs).2]
  push_cast
  ring

/-- **Where the first eligible inflated atom lies** relative to
`p = max a (inflY lo) / (2h+1)`. -/
theorem firstTarget_loc {R a b p : ℝ} (hR : 0 < R) (hab : b - a ≤ R)
    (hp : p * ((2 * h + 1 : ℕ) : ℝ) = max a (A.inflY x h A.lo)) {s : ℕ} (hs : s ∈ A.starts x)
    (he : A.InflEligible h x R a b s)
    (hmin : ∀ s' ∈ A.starts x, A.InflEligible h x R a b s' → s ≤ s') :
    ((A.prevB x)^[h + 1] s : ℝ) ≤ p ∧ p < (A.nextB x)^[h + 1] s ∧
      (p < (A.prevB x)^[h] s → ((A.prevB x)^[h] s : ℝ) ≤ p + R) := by
  obtain ⟨hsb, hsh⟩ := mem_starts.1 hs
  obtain ⟨e1, e2, e3⟩ := he
  generalize hC : ((2 * h + 1 : ℕ) : ℝ) = C at hp
  have hC1 : (1 : ℝ) ≤ C := by rw [← hC]; exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have hCpos : (0 : ℝ) < C := by linarith
  have hCR : R ≤ C * R := by nlinarith
  have hYst : (A.inflY x h s : ℝ) < A.inflY x h (A.nextB x s) := by
    exact_mod_cast inflY_lt h (lt_nextB hsh)
  have hlo : (A.inflY x h A.lo : ℝ) ≤ A.inflY x h s := by
    exact_mod_cast inflY_mono (A := A) (x := x) h (lo_le_of_mem hsb)
  have hb1 := (inflY_cast_bounds (x := x) h hsb).1
  have hb2 := inflY_nextB_le (A := A) (x := x) h s
  rw [hC] at hb1 hb2
  have ha1 := le_max_left a (A.inflY x h A.lo : ℝ)
  have ha2 := le_max_right a (A.inflY x h A.lo : ℝ)
  refine ⟨?_, ?_, fun _ => ?_⟩
  · rcases (lo_le_of_mem hsb).lt_or_eq with hlt | heq
    · -- otherwise the atom before `s` would already be eligible
      by_contra hcon
      have hcon := not_le.1 hcon
      have hw : A.prevB x s ∈ A.starts x := mem_starts.2 ⟨prevB_mem, (prevB_lt hlt).trans hsh⟩
      have hnw : A.nextB x (A.prevB x s) = s := nextB_prevB hsb hlt
      have hwlt : A.prevB x s < s := prevB_lt hlt
      have hbw := (inflY_cast_bounds (x := x) h (mem_starts.1 hw).1).1
      rw [hC] at hbw
      rw [Function.iterate_succ_apply] at hcon
      have hYw : (A.inflY x h (A.prevB x s) : ℝ) < A.inflY x h s := by
        exact_mod_cast inflY_lt h hwlt
      have hp' : p * C < C * (A.prevB x)^[h] (A.prevB x s) := by
        rw [mul_comm]; exact mul_lt_mul_of_pos_left hcon hCpos
      have hel : A.InflEligible h x R a b (A.prevB x s) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hnw]; linarith
        · rw [hnw]; linarith
        · rw [span_eq_sub h hw, hnw]; linarith
      exact absurd (hmin _ hw hel) (not_le.2 hwlt)
    · rw [← heq, prevB_iter_lo]
      have hb0 := (inflY_cast_bounds (x := x) h (A.lo_mem x)).1
      rw [prevB_iter_lo, hC] at hb0
      by_contra hcon
      have := mul_lt_mul_of_pos_left (not_le.1 hcon) hCpos
      linarith
  · have hmax : max a (A.inflY x h A.lo : ℝ) < A.inflY x h (A.nextB x s) :=
      max_lt (by linarith) (by linarith)
    by_contra hcon
    have := mul_le_mul_of_nonneg_left (not_lt.1 hcon) hCpos.le
    linarith
  · by_contra hcon
    have := mul_lt_mul_of_pos_left (not_le.1 hcon) hCpos
    linarith

/-- **Where the last eligible inflated atom lies** relative to
`p = min b (inflY hi) / (2h+1)`. -/
theorem lastTarget_loc {R a b p : ℝ} (hR : 0 < R) (hab : b - a ≤ R)
    (hp : p * ((2 * h + 1 : ℕ) : ℝ) = min b (A.inflY x h A.hi)) {s : ℕ} (hs : s ∈ A.starts x)
    (he : A.InflEligible h x R a b s)
    (hmax : ∀ s' ∈ A.starts x, A.InflEligible h x R a b s' → s' ≤ s) :
    ((A.prevB x)^[h] s : ℝ) < p ∧ p ≤ (A.nextB x)^[h + 2] s ∧
      ((A.nextB x)^[h + 1] s < p → p - R ≤ (A.nextB x)^[h + 1] s) := by
  obtain ⟨hsb, hsh⟩ := mem_starts.1 hs
  obtain ⟨e1, e2, e3⟩ := he
  generalize hC : ((2 * h + 1 : ℕ) : ℝ) = C at hp
  have hC1 : (1 : ℝ) ≤ C := by rw [← hC]; exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have hCpos : (0 : ℝ) < C := by linarith
  have hCR : R ≤ C * R := by nlinarith
  have hYst : (A.inflY x h s : ℝ) < A.inflY x h (A.nextB x s) := by
    exact_mod_cast inflY_lt h (lt_nextB hsh)
  have hhi' : A.inflY x h (A.nextB x s) ≤ A.inflY x h A.hi :=
    inflY_mono (A := A) (x := x) h (nextB_le_hi (b := s))
  have hhi : (A.inflY x h (A.nextB x s) : ℝ) ≤ A.inflY x h A.hi := Nat.cast_le.2 hhi'
  have hb1 := (inflY_cast_bounds (x := x) h hsb).1
  have hb2 := inflY_nextB_le (A := A) (x := x) h s
  rw [hC] at hb1 hb2
  have hm1 := min_le_left b (A.inflY x h A.hi : ℝ)
  have hm2 := min_le_right b (A.inflY x h A.hi : ℝ)
  have hz : ((A.inflY x h s : ℝ) + A.inflY x h (A.nextB x s)) / 2 < p * C := by
    rw [hp]; exact lt_min e2 (by linarith)
  refine ⟨?_, ?_, fun _ => ?_⟩
  · by_contra hcon
    have := mul_le_mul_of_nonneg_left (not_lt.1 hcon) hCpos.le
    linarith
  · rcases lt_or_ge (A.nextB x s) A.hi with hlt | hge
    · -- otherwise the atom after `s` would still be eligible
      by_contra hcon
      have hcon := not_le.1 hcon
      have hw : A.nextB x s ∈ A.starts x := mem_starts.2 ⟨nextB_mem, hlt⟩
      have hbw := inflY_nextB_le (A := A) (x := x) h (A.nextB x s)
      rw [hC] at hbw
      have e : (A.nextB x)^[h + 2] s = (A.nextB x)^[h + 1] (A.nextB x s) :=
        Function.iterate_succ_apply _ _ _
      rw [e] at hcon
      have hYw : (A.inflY x h (A.nextB x s) : ℝ) <
          A.inflY x h (A.nextB x (A.nextB x s)) := by
        exact_mod_cast inflY_lt h (lt_nextB hlt)
      have hp' : C * ((A.nextB x)^[h + 1] (A.nextB x s) : ℝ) < p * C := by
        rw [mul_comm p C]; exact mul_lt_mul_of_pos_left hcon hCpos
      have hel : A.InflEligible h x R a b (A.nextB x s) := by
        refine ⟨by linarith, by linarith, ?_⟩
        rw [span_eq_sub h hw]; linarith
      exact absurd (hmax _ hw hel) (not_le.2 (lt_nextB hsh))
    · have e : (A.nextB x)^[h + 2] s = A.hi := by
        rw [show h + 2 = (h + 1) + 1 from rfl, Function.iterate_succ_apply,
          le_antisymm nextB_le_hi hge, nextB_iter_hi]
      rw [e]
      have hbh := (inflY_cast_bounds (x := x) h (A.hi_mem x)).2
      rw [nextB_iter_hi, hC] at hbh
      by_contra hcon
      have := mul_lt_mul_of_pos_left (not_le.1 hcon) hCpos
      linarith
  · by_contra hcon
    have := mul_lt_mul_of_pos_left (not_le.1 hcon) hCpos
    linarith

/-! ## Coverage of the target neighbourhood -/

/-- The mass of an atom between two boundaries of the neighbourhood span is at
most the span. -/
theorem mass_le_span {s t : ℕ} (ht : t ∈ A.starts x)
    (h1 : (A.prevB x)^[h] s ≤ t) (h2 : A.nextB x t ≤ (A.nextB x)^[h + 1] s) :
    (A.mass x t : ℝ) ≤ (((A.nextB x)^[h + 1] s - (A.prevB x)^[h] s : ℕ) : ℝ) := by
  rw [mass_of_mem (mem_starts.1 ht).1]
  have : A.nextB x t - t ≤ (A.nextB x)^[h + 1] s - (A.prevB x)^[h] s := by
    change A.stop x t - t ≤ _
    change A.stop x t ≤ _ at h2
    omega
  exact_mod_cast this

/-- From a nearby anchor, the walks cover the neighbourhood. -/
theorem covered_of_offset {R : ℝ} (hR : 0 < R) {s s₀ : ℕ} (hs : s ∈ A.starts x)
    (hs₀ : s₀ ∈ A.starts x)
    (hspan : (((A.nextB x)^[h + 1] s - (A.prevB x)^[h] s : ℕ) : ℝ) ≤ 2 * R)
    (hoff : (∃ k ≤ h + 1, (A.nextB x)^[k] s₀ = s) ∨ (∃ k ≤ h + 1, (A.nextB x)^[k] s = s₀)) :
    ∃ c, A.Known h (A.segment x (2 * R) (2 * h + 1) (A.locate x s₀)) c ∧
      (A.nextB x)^[c] ((A.prevB x)^[(A.walkL x (2 * R) (2 * h + 1) s₀).length] s₀) = s := by
  have hlt : (((A.nextB x)^[h + 1] s - (A.prevB x)^[h] s : ℕ) : ℝ) < 2 * (2 * R) := by linarith
  rcases hoff with ⟨k, hk, hks⟩ | ⟨k, hk, hks⟩
  · exact known_of_anchor_left hs hs₀ hk hks hlt
  · exact known_of_anchor_right hs hs₀ hk hks hlt

/-- **Coverage for the first inflated scan**: one of the two anchors at
`p = max a (inflY lo) / (2h+1)` is a base atom from which the walks of `2h + 1`
steps at scale `2R` cover the neighbourhood of the first eligible atom. -/
theorem covered_first {R a b p : ℝ} (hR : 0 < R) (hab : b - a ≤ R)
    (hp : p * ((2 * h + 1 : ℕ) : ℝ) = max a (A.inflY x h A.lo)) {s : ℕ} (hs : s ∈ A.starts x)
    (he : A.InflEligible h x R a b s)
    (hmin : ∀ s' ∈ A.starts x, A.InflEligible h x R a b s' → s ≤ s') :
    ∃ s₀ ∈ A.starts x, (A.anchorF x R p = some (A.locate x s₀) ∨
      A.anchorL x R p = some (A.locate x s₀)) ∧
      ∃ c, A.Known h (A.segment x (2 * R) (2 * h + 1) (A.locate x s₀)) c ∧
        (A.nextB x)^[c] ((A.prevB x)^[(A.walkL x (2 * R) (2 * h + 1) s₀).length] s₀) = s := by
  obtain ⟨hsb, hsh⟩ := mem_starts.1 hs
  obtain ⟨l1, l2, l3⟩ := firstTarget_loc h hR hab hp hs he hmin
  have hspan := he.2.2
  by_cases hA : p < (A.prevB x)^[h] s
  · -- `p` lies in the atom just before the neighbourhood
    set w := (A.prevB x)^[h + 1] s
    set t := (A.prevB x)^[h] s
    have hwt : A.prevB x t = w := (Function.iterate_succ_apply' _ _ _).symm
    have hlot : A.lo < t := by
      have : (A.lo : ℝ) ≤ w := by exact_mod_cast lo_le_prevB_iter (h + 1) hsb
      exact_mod_cast (this.trans l1).trans_lt hA
    have htb : t ∈ A.bd x := prevB_iter_mem h hsb
    have hts : t ∈ A.starts x := mem_starts.2 ⟨htb, (prevB_iter_le_self h hsb).trans_lt hsh⟩
    have hws : w ∈ A.starts x :=
      mem_starts.2 ⟨prevB_iter_mem _ hsb, hwt ▸ (prevB_lt hlot).trans (mem_starts.1 hts).2⟩
    have hnw : A.nextB x w = t := hwt ▸ nextB_prevB htb hlot
    have hmt : (A.mass x t : ℝ) ≤ 2 * R :=
      (mass_le_span h hts le_rfl ((nextB_mono (prevB_iter_le_self h hsb)).trans
        (nextB_iter_mono_k (by omega : 1 ≤ h + 1) hsb))).trans hspan
    have hlo' : ∀ i < h + 1, A.lo < (A.prevB x)^[i] s := fun i hi =>
      hlot.trans_le (prevB_iter_anti_k (by omega) hsb)
    rcases anchorF_of_before hR hws l1 (by rw [hnw]; exact hA) (hnw ▸ hts)
        (by rw [hnw]; exact l3 hA) (by rw [hnw]; exact hmt) with hF | hF
    · refine ⟨w, hws, Or.inl hF, covered_of_offset h hR hs hws hspan (Or.inl ⟨h + 1, le_rfl, ?_⟩)⟩
      rw [nextB_iter_prevB_iter hsb (h + 1) (h + 1) le_rfl hlo', Nat.sub_self]
      rfl
    · rw [hnw] at hF
      refine ⟨t, hts, Or.inl hF, covered_of_offset h hR hs hts hspan (Or.inl ⟨h, by omega, ?_⟩)⟩
      rw [nextB_iter_prevB_iter hsb h h le_rfl fun i hi => hlo' i (by omega), Nat.sub_self]
      rfl
  · -- `p` lies in the span of the neighbourhood
    have hA := not_lt.1 hA
    have hp0 : 0 ≤ p := (Nat.cast_nonneg _).trans hA
    set q := ⌊p⌋₊
    have hq1 : (A.prevB x)^[h] s ≤ q := Nat.le_floor hA
    have hq2 : q < (A.nextB x)^[h + 1] s := (Nat.floor_lt hp0).2 l2
    have hqlo : A.lo ≤ q := (lo_le_prevB_iter h hsb).trans hq1
    have hqhi : q < A.hi := hq2.trans_le (nextB_iter_le_hi _ hsb)
    have hsj : A.start x q ∈ A.starts x :=
      mem_starts.2 ⟨start_mem hqlo, start_le_self.trans_lt hqhi⟩
    have hnext : A.nextB x (A.start x q) = A.stop x q := stop_start hqhi
    obtain ⟨f1, f2⟩ := floor_spec (A := A) (x := x) (q := p)
      ((Nat.cast_le.2 (lo_le_prevB_iter h hsb)).trans hA)
      (l2.trans_le (Nat.cast_le.2 (nextB_iter_le_hi _ hsb)))
    have c1 : (A.prevB x)^[h] s ≤ A.start x q := le_start (prevB_iter_mem h hsb) hq1
    have c2 : A.stop x q ≤ (A.nextB x)^[h + 1] s := stop_le (nextB_iter_mem _ hsb) hq2
    have hm : (A.mass x (A.start x q) : ℝ) ≤ 2 * R :=
      (mass_le_span h hsj c1 (hnext ▸ c2)).trans hspan
    have hoff := offset_of_within hs hsj c1 (start_le_self.trans_lt hq2)
    have hoff' : (∃ k ≤ h + 1, (A.nextB x)^[k] (A.start x q) = s) ∨
        (∃ k ≤ h + 1, (A.nextB x)^[k] s = A.start x q) := by
      rcases hoff with ⟨k, hk, e⟩ | ⟨k, hk, e⟩
      · exact Or.inl ⟨k, by omega, e⟩
      · exact Or.inr ⟨k, by omega, e⟩
    refine ⟨A.start x q, hsj, ?_, covered_of_offset h hR hs hsj hspan hoff'⟩
    exact anchor_of_between hR hsj f1 (by rw [hnext]; exact f2.le) hm

/-- **Coverage for the last inflated scan**: one of the two anchors at
`p = min b (inflY hi) / (2h+1)` is a base atom from which the walks cover the
neighbourhood of the last eligible atom. -/
theorem covered_last {R a b p : ℝ} (hR : 0 < R) (hab : b - a ≤ R)
    (hp : p * ((2 * h + 1 : ℕ) : ℝ) = min b (A.inflY x h A.hi)) {s : ℕ} (hs : s ∈ A.starts x)
    (he : A.InflEligible h x R a b s)
    (hmax : ∀ s' ∈ A.starts x, A.InflEligible h x R a b s' → s' ≤ s) :
    ∃ s₀ ∈ A.starts x, (A.anchorF x R p = some (A.locate x s₀) ∨
      A.anchorL x R p = some (A.locate x s₀)) ∧
      ∃ c, A.Known h (A.segment x (2 * R) (2 * h + 1) (A.locate x s₀)) c ∧
        (A.nextB x)^[c] ((A.prevB x)^[(A.walkL x (2 * R) (2 * h + 1) s₀).length] s₀) = s := by
  obtain ⟨hsb, hsh⟩ := mem_starts.1 hs
  obtain ⟨l1, l2, l3⟩ := lastTarget_loc h hR hab hp hs he hmax
  have hspan := he.2.2
  have hhi2 : ((A.nextB x)^[h + 2] s : ℝ) ≤ A.hi := Nat.cast_le.2 (nextB_iter_le_hi _ hsb)
  by_cases hB : ((A.nextB x)^[h + 1] s : ℝ) < p
  · -- `p` lies in the atom just after the neighbourhood
    set w := (A.nextB x)^[h + 1] s
    set t := (A.nextB x)^[h] s
    have hwt : A.nextB x t = w := (Function.iterate_succ_apply' _ _ _).symm
    have hwhi : w < A.hi := by exact_mod_cast hB.trans_le (l2.trans hhi2)
    have hws : w ∈ A.starts x := mem_starts.2 ⟨nextB_iter_mem _ hsb, hwhi⟩
    have htb : t ∈ A.bd x := nextB_iter_mem h hsb
    have hthi : t < A.hi := (nextB_iter_le_succ h hsb).trans_lt hwhi
    have hts : t ∈ A.starts x := mem_starts.2 ⟨htb, hthi⟩
    have hlow : A.lo < w :=
      (lo_le_of_mem hsb).trans_lt ((lt_nextB hsh).trans_le
        (nextB_iter_mono_k (by omega : 1 ≤ h + 1) hsb))
    have hpw : A.prevB x w = t := hwt ▸ prevB_nextB htb hthi
    have hmt : (A.mass x t : ℝ) ≤ 2 * R :=
      (mass_le_span h hts ((prevB_iter_le_self h hsb).trans (self_le_nextB_iter h hsb))
        (hwt ▸ le_rfl)).trans hspan
    have hnw : ((A.nextB x w : ℕ) : ℝ) = (A.nextB x)^[h + 2] s := by
      rw [show h + 2 = (h + 1) + 1 from rfl, Function.iterate_succ_apply']
    rcases anchorL_of_after hR hws hB (by rw [hnw]; exact l2) hlow (l3 hB)
        (by rw [hpw]; exact hmt) with hL | hL
    · exact ⟨w, hws, Or.inr hL,
        covered_of_offset h hR hs hws hspan (Or.inr ⟨h + 1, le_rfl, rfl⟩)⟩
    · rw [hpw] at hL
      exact ⟨t, hts, Or.inr hL,
        covered_of_offset h hR hs hts hspan (Or.inr ⟨h, by omega, rfl⟩)⟩
  · -- `p` lies in the right-closed span of the neighbourhood
    have hB := not_lt.1 hB
    have hlo0 : (A.lo : ℝ) < p := (Nat.cast_le.2 (lo_le_prevB_iter h hsb)).trans_lt l1
    have hp0 : 0 < p := (Nat.cast_nonneg _).trans_lt hlo0
    have hc1 : (A.prevB x)^[h] s < ⌈p⌉₊ := Nat.lt_ceil.2 l1
    have hc2 : ⌈p⌉₊ ≤ (A.nextB x)^[h + 1] s := Nat.ceil_le.2 hB
    set q := ⌈p⌉₊ - 1
    have hq1 : (A.prevB x)^[h] s ≤ q := by omega
    have hq2 : q < (A.nextB x)^[h + 1] s := by omega
    have hqlo : A.lo ≤ q := (lo_le_prevB_iter h hsb).trans hq1
    have hqhi : q < A.hi := hq2.trans_le (nextB_iter_le_hi _ hsb)
    have hsj : A.start x q ∈ A.starts x :=
      mem_starts.2 ⟨start_mem hqlo, start_le_self.trans_lt hqhi⟩
    have hnext : A.nextB x (A.start x q) = A.stop x q := stop_start hqhi
    obtain ⟨f1, f2⟩ := rightClosed_spec (A := A) (x := x) (q := p) hlo0
      (hB.trans (Nat.cast_le.2 (nextB_iter_le_hi _ hsb)))
    have c1 : (A.prevB x)^[h] s ≤ A.start x q := le_start (prevB_iter_mem h hsb) hq1
    have c2 : A.stop x q ≤ (A.nextB x)^[h + 1] s := stop_le (nextB_iter_mem _ hsb) hq2
    have hm : (A.mass x (A.start x q) : ℝ) ≤ 2 * R :=
      (mass_le_span h hsj c1 (hnext ▸ c2)).trans hspan
    have hoff := offset_of_within hs hsj c1 (start_le_self.trans_lt hq2)
    have hoff' : (∃ k ≤ h + 1, (A.nextB x)^[k] (A.start x q) = s) ∨
        (∃ k ≤ h + 1, (A.nextB x)^[k] s = A.start x q) := by
      rcases hoff with ⟨k, hk, e⟩ | ⟨k, hk, e⟩
      · exact Or.inl ⟨k, by omega, e⟩
      · exact Or.inr ⟨k, by omega, e⟩
    refine ⟨A.start x q, hsj, ?_, covered_of_offset h hR hs hsj hspan hoff'⟩
    exact anchor_of_between hR hsj f1.le (by rw [hnext]; exact f2) hm

end MonoidProduct.HiddenAtoms.Partition
