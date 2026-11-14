import MonoidProduct.Tropical.HiddenAtoms.Interface

set_option linter.style.header false

/-!
# Capped scans from capped delimiter searches

The combinatorial core of the size-capped atom-center scanner in the proof of `alg:atom-access`
of `square-root-products-and-optimization.tex`, for an arbitrary hidden partition.

Fix an input `x`, a scale `R` and its integer mass cap `m`, i.e. `(k : ℝ) ≤ 2R ↔ k ≤ m` for every
natural `k`, so that an atom is admissible for the scan exactly when its mass is at most `m`.  A
finite set `E` of ticks is a *visible delimiter set* (`VisibleSet`) when it consists of
boundaries, contains both ends of every atom of mass at most `m`, and a boundary outside `E`
lying strictly between two elements of `E` forces them more than `m` apart.  (For the
macroletters, `E` holds the host ends and the midpoints of the hulls that are not too long; an
omitted, longer hull separates its neighbours by more than `m`.)

* `PairOK m α β (s, t)`: the scan test, `s < t ≤ s + m` with center `(s + t)/2` in `[α, β)`.
* `pick m α β o₁ o₂`: the first candidate pair if it passes the test, otherwise the second one
  if it passes, otherwise `none`.
* `IsMaxIn E W o`, `IsMinIn E W o`: `o` is the largest (smallest) element of `E` satisfying `W`,
  or `none` when there is none: the specification of a search.
* `firstIn_eq_pick`: the first scan of `[α, β)` is decided by three searches of `E`: `p`, the
  last element of `E` in `[α - m, α]`; `q`, the first one in `(α, α + m]`; and `r`, the first one
  in `(q, q + m]`.  It reports `[p, q)` if that pair passes the test, otherwise `[q, r)` if that
  pair passes, otherwise nothing; a reported atom carries its own payload.  This is the
  manuscript's `p`, `q`, `r` argument with the strict and weak conventions of the half-open
  atoms `[s, t)` and the window `[α, β)`.
* `lastIn_eq_pick` (in `DelimScanLast`): the mirror image for the last scan.
* `starts_stop_of_consecutive`, `VisibleSet.consecutive`: two boundaries with no boundary
  between them bound an atom; two elements of `E` at distance at most `m`, with no element of
  `E` between them, are such boundaries.
* `firstIn_eq_none_of_lt`, `lastIn_eq_none_of_lt`: below scale `1/2` no atom is admissible.
* `winCC`, `winOC`, `winCO`: the half-open tick windows of the real intervals `[lo, hi]`,
  `(lo, hi]` and `[lo, hi)`, with their membership lemmas and length bounds.
-/

namespace MonoidProduct.HiddenAtoms.Partition

open Finset

/-! ## Tick windows of real intervals -/

/-- The ticks `e` with `lo ≤ e ≤ hi`, as the half-open tick window `[s, t)`. -/
noncomputable def winCC (lo hi : ℝ) : ℕ × ℕ := (⌈lo⌉₊, if 0 ≤ hi then ⌊hi⌋₊ + 1 else 0)

/-- The ticks `e` with `lo < e ≤ hi`, as the half-open tick window `[s, t)`. -/
noncomputable def winOC (lo hi : ℝ) : ℕ × ℕ :=
  (if 0 ≤ lo then ⌊lo⌋₊ + 1 else 0, if 0 ≤ hi then ⌊hi⌋₊ + 1 else 0)

/-- The ticks `e` with `lo ≤ e < hi`, as the half-open tick window `[s, t)`. -/
noncomputable def winCO (lo hi : ℝ) : ℕ × ℕ := (⌈lo⌉₊, ⌈hi⌉₊)

/-- The right end of a closed real bound as a tick bound. -/
private theorem ds_lt_snd_iff {hi : ℝ} {e : ℕ} :
    e < (if 0 ≤ hi then ⌊hi⌋₊ + 1 else 0) ↔ (e : ℝ) ≤ hi := by
  split_ifs with h
  · rw [Nat.lt_succ_iff, Nat.le_floor_iff h]
  · simp only [Nat.not_lt_zero, false_iff, not_le]
    exact (not_le.1 h).trans_le (Nat.cast_nonneg e)

/-- The left end of an open real bound as a tick bound. -/
private theorem ds_fst_le_iff {lo : ℝ} {e : ℕ} :
    (if 0 ≤ lo then ⌊lo⌋₊ + 1 else 0) ≤ e ↔ lo < (e : ℝ) := by
  split_ifs with h
  · rw [Nat.add_one_le_iff, Nat.floor_lt h]
  · simp only [zero_le, true_iff]
    exact (not_le.1 h).trans_le (Nat.cast_nonneg e)

theorem mem_winCC {lo hi : ℝ} {e : ℕ} :
    ((winCC lo hi).1 ≤ e ∧ e < (winCC lo hi).2) ↔ (lo ≤ (e : ℝ) ∧ (e : ℝ) ≤ hi) :=
  and_congr Nat.ceil_le ds_lt_snd_iff

theorem mem_winOC {lo hi : ℝ} {e : ℕ} :
    ((winOC lo hi).1 ≤ e ∧ e < (winOC lo hi).2) ↔ (lo < (e : ℝ) ∧ (e : ℝ) ≤ hi) :=
  and_congr ds_fst_le_iff ds_lt_snd_iff

theorem mem_winCO {lo hi : ℝ} {e : ℕ} :
    ((winCO lo hi).1 ≤ e ∧ e < (winCO lo hi).2) ↔ (lo ≤ (e : ℝ) ∧ (e : ℝ) < hi) :=
  and_congr Nat.ceil_le Nat.lt_ceil

theorem winCC_le {lo hi : ℝ} {m : ℕ} (h : hi - lo ≤ m) :
    (winCC lo hi).2 ≤ (winCC lo hi).1 + (m + 1) := by
  simp only [winCC]
  split_ifs with h0
  · have h1 := Nat.floor_le h0
    have h2 := Nat.le_ceil lo
    have h3 : ((⌊hi⌋₊ : ℕ) : ℝ) ≤ ((⌈lo⌉₊ + m : ℕ) : ℝ) := by push_cast; linarith
    have h4 := Nat.cast_le.1 h3
    omega
  · exact Nat.zero_le _

theorem winOC_le {lo hi : ℝ} {m : ℕ} (h : hi - lo ≤ m) :
    (winOC lo hi).2 ≤ (winOC lo hi).1 + (m + 1) := by
  simp only [winOC]
  by_cases h0 : 0 ≤ hi
  · rw [ite_eq_left h0]
    have h1 := Nat.floor_le h0
    by_cases h5 : 0 ≤ lo
    · rw [ite_eq_left h5]
      have h2 := Nat.lt_floor_add_one lo
      have h3 : ((⌊hi⌋₊ : ℕ) : ℝ) < ((⌊lo⌋₊ + 1 + m : ℕ) : ℝ) := by push_cast; linarith
      have h4 := Nat.cast_lt.1 h3
      omega
    · rw [ite_eq_right h5]
      have h3 : ((⌊hi⌋₊ : ℕ) : ℝ) < ((m : ℕ) : ℝ) := by linarith [not_le.1 h5]
      have h4 := Nat.cast_lt.1 h3
      omega
  · rw [ite_eq_right h0]
    exact Nat.zero_le _

theorem winCO_le {lo hi : ℝ} {m : ℕ} (h : hi - lo ≤ m) :
    (winCO lo hi).2 ≤ (winCO lo hi).1 + (m + 1) := by
  have h2 := Nat.le_ceil lo
  exact Nat.ceil_le.2 (by simp only [winCO]; push_cast; linarith)

/-! ## The scan test and the decision -/

/-- **The scan test** on a candidate pair of ticks `(s, t)`: a nonempty interval of length at
most `m` whose center lies in `[α, β)`. -/
def PairOK (m : ℕ) (α β : ℝ) (st : ℕ × ℕ) : Prop :=
  st.1 < st.2 ∧ st.2 ≤ st.1 + m ∧ α ≤ ((st.1 : ℝ) + st.2) / 2 ∧ ((st.1 : ℝ) + st.2) / 2 < β

open Classical in
/-- **The scan decision**: the first candidate pair if it passes the test, otherwise the second
one if it passes, otherwise `none`. -/
noncomputable def pick (m : ℕ) (α β : ℝ) (o₁ o₂ : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  if ∃ st, o₁ = some st ∧ PairOK m α β st then o₁
  else if ∃ st, o₂ = some st ∧ PairOK m α β st then o₂ else none

/-- A pair chosen by `pick` passes the scan test and is one of the two candidates: no pair of
mass above the cap is ever chosen. -/
theorem pick_eq_some {m : ℕ} {α β : ℝ} {o₁ o₂ : Option (ℕ × ℕ)} {st : ℕ × ℕ}
    (h : pick m α β o₁ o₂ = some st) : PairOK m α β st ∧ (o₁ = some st ∨ o₂ = some st) := by
  unfold pick at h
  split_ifs at h with h1 h2
  · obtain ⟨st', h1', hok⟩ := h1
    obtain rfl : st' = st := Option.some.inj (h1'.symm.trans h)
    exact ⟨hok, Or.inl h1'⟩
  · obtain ⟨st', h2', hok⟩ := h2
    obtain rfl : st' = st := Option.some.inj (h2'.symm.trans h)
    exact ⟨hok, Or.inr h2'⟩

/-- **A search specification**: `o` is the largest element of `E` satisfying `W`, or `none`
when no element of `E` satisfies `W`. -/
def IsMaxIn (E : Finset ℕ) (W : ℕ → Prop) : Option ℕ → Prop
  | some u => u ∈ E ∧ W u ∧ ∀ e ∈ E, W e → e ≤ u
  | none => ∀ e ∈ E, ¬ W e

/-- **A search specification**: `o` is the smallest element of `E` satisfying `W`, or `none`
when no element of `E` satisfies `W`. -/
def IsMinIn (E : Finset ℕ) (W : ℕ → Prop) : Option ℕ → Prop
  | some u => u ∈ E ∧ W u ∧ ∀ e ∈ E, W e → u ≤ e
  | none => ∀ e ∈ E, ¬ W e

theorem IsMaxIn.congr {E : Finset ℕ} {W W' : ℕ → Prop} (h : ∀ e, W e ↔ W' e) {o : Option ℕ}
    (ho : IsMaxIn E W o) : IsMaxIn E W' o := by
  cases o with
  | none => exact fun e he hW => ho e he ((h e).2 hW)
  | some u => exact ⟨ho.1, (h u).1 ho.2.1, fun e he hW => ho.2.2 e he ((h e).2 hW)⟩

theorem IsMinIn.congr {E : Finset ℕ} {W W' : ℕ → Prop} (h : ∀ e, W e ↔ W' e) {o : Option ℕ}
    (ho : IsMinIn E W o) : IsMinIn E W' o := by
  cases o with
  | none => exact fun e he hW => ho e he ((h e).2 hW)
  | some u => exact ⟨ho.1, (h u).1 ho.2.1, fun e he hW => ho.2.2 e he ((h e).2 hW)⟩

/-! ## Visible delimiter sets -/

variable {X P : Type} (A : Partition X P)

/-- **A visible delimiter set** of the input `x` at mass cap `m`: boundaries of `x` containing
both ends of every atom of mass at most `m`, such that a boundary outside the set lying strictly
between two of its elements forces them more than `m` apart. -/
def VisibleSet (x : X) (m : ℕ) (E : Finset ℕ) : Prop :=
  E ⊆ A.bd x ∧
    (∀ s ∈ A.starts x, A.mass x s ≤ m → s ∈ E ∧ A.stop x s ∈ E) ∧
    ∀ u ∈ E, ∀ v ∈ E, ∀ w ∈ A.bd x, w ∉ E → u < w → w < v → u + m < v

variable {A} {x : X}

/-- Two boundaries with no boundary strictly between them bound an atom. -/
theorem starts_stop_of_consecutive {u v : ℕ} (hu : u ∈ A.bd x) (hv : v ∈ A.bd x) (huv : u < v)
    (hno : ∀ w ∈ A.bd x, ¬ (u < w ∧ w < v)) : u ∈ A.starts x ∧ A.stop x u = v :=
  ⟨mem_starts.2 ⟨hu, huv.trans_le (le_hi_of_mem hv)⟩,
    stop_eq_of hv huv fun b hb hub => not_lt.1 fun hbv => hno b hb ⟨hub, hbv⟩⟩

/-- Two visible delimiters at distance at most `m`, with no visible delimiter strictly between
them, bound an atom. -/
theorem VisibleSet.consecutive {m : ℕ} {E : Finset ℕ} (hE : A.VisibleSet x m E) {u v : ℕ}
    (hu : u ∈ E) (hv : v ∈ E) (huv : u < v) (hvm : v ≤ u + m)
    (hno : ∀ e ∈ E, ¬ (u < e ∧ e < v)) : u ∈ A.starts x ∧ A.stop x u = v := by
  refine starts_stop_of_consecutive (hE.1 hu) (hE.1 hv) huv fun w hw ⟨h1, h2⟩ => ?_
  by_cases hwE : w ∈ E
  · exact hno w hwE ⟨h1, h2⟩
  · have := hE.2.2 u hu v hv w hw hwE h1 h2
    omega

/-- A positive integer mass cap of scale `R` is at least `R`. -/
theorem le_cap_of_pos {R : ℝ} {m : ℕ} (hm : ∀ k : ℕ, (k : ℝ) ≤ 2 * R ↔ k ≤ m) (h1 : 1 ≤ m) :
    R ≤ m := by
  have h2 : ¬ ((m + 1 : ℕ) : ℝ) ≤ 2 * R := fun h' => by
    have := (hm (m + 1)).1 h'
    omega
  push_cast at h2
  have h3 : (1 : ℝ) ≤ m := by exact_mod_cast h1
  linarith [not_le.1 h2]

/-- Below scale `1/2` no atom is admissible. -/
private theorem ds_no_candidates {R a b : ℝ} (h : 2 * R < 1) : A.candidates x R a b = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨hs, -, -, hmass⟩ := mem_candidates.1 hs
  have h1 : (1 : ℝ) ≤ A.mass x s := Nat.one_le_cast.2 (mass_pos (mem_starts.1 hs).2)
  linarith

/-- Below scale `1/2` no atom is admissible: the first scan reports nothing. -/
theorem firstIn_eq_none_of_lt {R α β : ℝ} (h : 2 * R < 1) : A.firstIn x R α β = none :=
  firstIn_eq_none_iff.2 (ds_no_candidates h)

/-- Below scale `1/2` no atom is admissible: the last scan reports nothing. -/
theorem lastIn_eq_none_of_lt {R α β : ℝ} (h : 2 * R < 1) : A.lastIn x R α β = none :=
  lastIn_eq_none_iff.2 (ds_no_candidates h)

/-! ## The first scan -/

/-- Under the cap, a left end is a candidate exactly when its atom passes the scan test. -/
private theorem ds_mem_candidates_iff {R α β : ℝ} {m : ℕ}
    (hm : ∀ k : ℕ, (k : ℝ) ≤ 2 * R ↔ k ≤ m) {s : ℕ} :
    s ∈ A.candidates x R α β ↔ s ∈ A.starts x ∧ PairOK m α β (s, A.stop x s) := by
  rw [mem_candidates]
  constructor
  · rintro ⟨hs, h1, h2, h3⟩
    rw [mass_of_mem (mem_starts.1 hs).1] at h3
    have h4 := (hm _).1 h3
    exact ⟨hs, lt_stop (mem_starts.1 hs).2, by omega, h1, h2⟩
  · rintro ⟨hs, -, hle, h1, h2⟩
    refine ⟨hs, h1, h2, ?_⟩
    rw [mass_of_mem (mem_starts.1 hs).1]
    exact (hm _).2 (by omega)

/-- No boundary lies strictly inside the atom starting at `s`. -/
private theorem ds_no_bd {s b : ℕ} (hb : b ∈ A.bd x) (hsb : s < b) (hbt : b < A.stop x s) :
    False :=
  absurd (stop_le hb hsb) (not_le.2 hbt)

/-- Both ends of an atom of mass at most `m` are visible delimiters. -/
private theorem ds_mem_E {m : ℕ} {E : Finset ℕ} (hE : A.VisibleSet x m E) {s : ℕ}
    (hs : s ∈ A.starts x) (hle : A.stop x s ≤ s + m) : s ∈ E ∧ A.stop x s ∈ E :=
  hE.2.1 s hs (by rw [mass_of_mem (mem_starts.1 hs).1]; omega)

/-- A pair built from two searches exists only when both searches succeed. -/
private theorem ds_map₂_eq_some {o₁ o₂ : Option ℕ} {st : ℕ × ℕ}
    (h : Option.map₂ Prod.mk o₁ o₂ = some st) : o₁ = some st.1 ∧ o₂ = some st.2 := by
  cases o₁ <;> cases o₂ <;> cases h
  exact ⟨rfl, rfl⟩

/-- An atom passing the test, before which no candidate starts, is the first scan. -/
private theorem ds_firstIn_eq {R α β : ℝ} {m : ℕ} (hm : ∀ k : ℕ, (k : ℝ) ≤ 2 * R ↔ k ≤ m)
    {s t : ℕ} (hs : s ∈ A.starts x) (ht : A.stop x s = t) (hok : PairOK m α β (s, t))
    (hmin : ∀ s' ∈ A.candidates x R α β, ¬ s' < s) :
    A.firstIn x R α β = some (s, t, A.pay x s) := by
  subst ht
  rw [firstIn_eq_of ((ds_mem_candidates_iff hm).2 ⟨hs, hok⟩) fun s' hs' =>
    not_lt.1 (hmin s' hs'), locate, start_of_mem (mem_starts.1 hs).1]

section FirstScan

variable {R α β : ℝ} {m : ℕ} {E : Finset ℕ}

/-- The pair `[p, q)` passes the test: it is the first scan. -/
private theorem ds_caseA (hm : ∀ k : ℕ, (k : ℝ) ≤ 2 * R ↔ k ≤ m) (hE : A.VisibleSet x m E)
    {u v : ℕ} (hp : IsMaxIn E (fun e => α - m ≤ (e : ℝ) ∧ (e : ℝ) ≤ α) (some u))
    (hq : IsMinIn E (fun e => α < (e : ℝ) ∧ (e : ℝ) ≤ α + m) (some v))
    (hok : PairOK m α β (u, v)) : A.firstIn x R α β = some (u, v, A.pay x u) := by
  obtain ⟨huE, ⟨hu1, hu2⟩, humax⟩ := hp
  obtain ⟨hvE, ⟨-, hv2⟩, hvmin⟩ := hq
  have hno : ∀ e ∈ E, ¬ (u < e ∧ e < v) := by
    rintro e he ⟨hue, hev⟩
    have hue' : (u : ℝ) < e := by exact_mod_cast hue
    have hev' : (e : ℝ) < v := by exact_mod_cast hev
    rcases le_or_gt (e : ℝ) α with h | h
    · exact absurd (humax e he ⟨by linarith, h⟩) (not_le.2 hue)
    · exact absurd (hvmin e he ⟨h, by linarith⟩) (not_le.2 hev)
  obtain ⟨hus, hstop⟩ := hE.consecutive huE hvE hok.1 hok.2.1 hno
  refine ds_firstIn_eq hm hus hstop hok fun s' hs' hlt => ?_
  obtain ⟨hs', hok'⟩ := (ds_mem_candidates_iff hm).1 hs'
  have h1 := hok'.2.2.1
  dsimp only at h1
  have h2 : (A.stop x s' : ℝ) ≤ u := by exact_mod_cast stop_le (hE.1 huE) hlt
  have h3 : (s' : ℝ) < A.stop x s' := by exact_mod_cast hok'.1
  linarith

/-- If the pair `[p, q)` fails the test, every candidate starts right of `α`. -/
private theorem ds_lt_of_not (hm : ∀ k : ℕ, (k : ℝ) ≤ 2 * R ↔ k ≤ m)
    (hE : A.VisibleSet x m E) {p q : Option ℕ}
    (hp : IsMaxIn E (fun e => α - m ≤ (e : ℝ) ∧ (e : ℝ) ≤ α) p)
    (hq : IsMinIn E (fun e => α < (e : ℝ) ∧ (e : ℝ) ≤ α + m) q)
    (h1 : ¬ ∃ st, Option.map₂ Prod.mk p q = some st ∧ PairOK m α β st)
    {s : ℕ} (hs : s ∈ A.candidates x R α β) : α < s := by
  obtain ⟨hs, hok⟩ := (ds_mem_candidates_iff hm).1 hs
  have hlt := hok.1
  have hle := hok.2.1
  have hc1 := hok.2.2.1
  dsimp only at hlt hle hc1
  refine lt_of_not_ge fun hsα => ?_
  obtain ⟨hsE, htE⟩ := ds_mem_E hE hs hle
  have hlt' : (s : ℝ) < A.stop x s := by exact_mod_cast hlt
  have hle' : (A.stop x s : ℝ) ≤ s + m := by exact_mod_cast hle
  have htα : α < A.stop x s := by linarith
  rcases p with _ | u
  · exact hp s hsE ⟨by linarith, hsα⟩
  rcases q with _ | v
  · exact hq _ htE ⟨htα, by linarith⟩
  obtain ⟨huE, ⟨-, hu2⟩, humax⟩ := hp
  obtain ⟨hvE, ⟨hv1, -⟩, hvmin⟩ := hq
  have hsu : s ≤ u := humax s hsE ⟨by linarith, hsα⟩
  have hvt : v ≤ A.stop x s := hvmin _ htE ⟨htα, by linarith⟩
  have hut : u < A.stop x s := by exact_mod_cast hu2.trans_lt htα
  have hsv : s < v := by exact_mod_cast hsα.trans_lt hv1
  obtain rfl : s = u := by
    by_contra hne
    exact ds_no_bd (hE.1 huE) (lt_of_le_of_ne hsu hne) hut
  obtain rfl : v = A.stop x s := by
    by_contra hne
    exact ds_no_bd (hE.1 hvE) hsv (lt_of_le_of_ne hvt hne)
  exact h1 ⟨(s, A.stop x s), rfl, hok⟩

/-- The pair `[p, q)` fails and the pair `[q, r)` passes the test: it is the first scan. -/
private theorem ds_caseB (hm : ∀ k : ℕ, (k : ℝ) ≤ 2 * R ↔ k ≤ m) (hE : A.VisibleSet x m E)
    {u v : ℕ} (hq : IsMinIn E (fun e => α < (e : ℝ) ∧ (e : ℝ) ≤ α + m) (some u))
    (hr : IsMinIn E (fun e => u < e ∧ e ≤ u + m) (some v))
    (hgt : ∀ s ∈ A.candidates x R α β, α < s)
    (hok : PairOK m α β (u, v)) : A.firstIn x R α β = some (u, v, A.pay x u) := by
  obtain ⟨huE, ⟨-, hu2⟩, humin⟩ := hq
  obtain ⟨hvE, -, hvmin⟩ := hr
  have hvm : v ≤ u + m := hok.2.1
  have hno : ∀ e ∈ E, ¬ (u < e ∧ e < v) := fun e he ⟨hue, hev⟩ =>
    absurd (hvmin e he ⟨hue, by omega⟩) (not_le.2 hev)
  obtain ⟨hus, hstop⟩ := hE.consecutive huE hvE hok.1 hvm hno
  refine ds_firstIn_eq hm hus hstop hok fun s' hs' hlt => ?_
  have hα := hgt s' hs'
  obtain ⟨hs'', hok'⟩ := (ds_mem_candidates_iff hm).1 hs'
  have hs'E := (ds_mem_E hE hs'' hok'.2.1).1
  have hlt' : (s' : ℝ) < u := by exact_mod_cast hlt
  exact absurd (humin s' hs'E ⟨hα, by linarith⟩) (not_le.2 hlt)

/-- If the pair `[p, q)` fails and a candidate exists, the pair `[q, r)` passes the test. -/
private theorem ds_caseC (hm : ∀ k : ℕ, (k : ℝ) ≤ 2 * R ↔ k ≤ m) (hαβ : β - α ≤ R)
    (hE : A.VisibleSet x m E) {q r : Option ℕ}
    (hq : IsMinIn E (fun e => α < (e : ℝ) ∧ (e : ℝ) ≤ α + m) q)
    (hr : ∀ v, q = some v → IsMinIn E (fun e => v < e ∧ e ≤ v + m) r)
    (hgt : ∀ s ∈ A.candidates x R α β, α < s)
    {s : ℕ} (hs : s ∈ A.candidates x R α β) (hmin : ∀ s' ∈ A.candidates x R α β, s ≤ s') :
    ∃ st, Option.map₂ Prod.mk q r = some st ∧ PairOK m α β st := by
  have hsα := hgt s hs
  obtain ⟨hs', hok⟩ := (ds_mem_candidates_iff hm).1 hs
  have hsb := (mem_starts.1 hs').1
  have hlt := hok.1
  have hle := hok.2.1
  have hc2 := hok.2.2.2
  dsimp only at hlt hle hc2
  have hRm := le_cap_of_pos hm (by omega)
  have hlt' : (s : ℝ) < A.stop x s := by exact_mod_cast hlt
  have hleast : ∀ e ∈ A.bd x, α < e → s ≤ e := by
    intro e he heα
    refine not_lt.1 fun hes => ?_
    have he' : e ∈ A.starts x := mem_starts.2 ⟨he, hes.trans_le (le_hi_of_mem hsb)⟩
    have hnc : ¬ PairOK m α β (e, A.stop x e) := fun h =>
      absurd (hmin e ((ds_mem_candidates_iff hm).2 ⟨he', h⟩)) (not_le.2 hes)
    have h1' : (A.stop x e : ℝ) ≤ s := by exact_mod_cast stop_le hsb hes
    have h2 : e < A.stop x e := lt_stop (mem_starts.1 he').2
    have h2' : (e : ℝ) < A.stop x e := by exact_mod_cast h2
    rcases le_or_gt (A.stop x e) (e + m) with h3 | h3
    · exact hnc ⟨h2, h3, by dsimp only; linarith, by dsimp only; linarith⟩
    · have h3' : (e : ℝ) + m < A.stop x e := by exact_mod_cast h3
      linarith
  have hsm : (s : ℝ) ≤ α + m := by
    refine not_lt.1 fun h => ?_
    linarith
  obtain ⟨hsE, htE⟩ := ds_mem_E hE hs' hle
  rcases q with _ | v
  · exact (hq s hsE ⟨hsα, hsm⟩).elim
  have hr' := hr v rfl
  obtain ⟨hvE, ⟨hv1, -⟩, hvmin⟩ := hq
  obtain rfl : v = s := le_antisymm (hvmin s hsE ⟨hsα, hsm⟩) (hleast v (hE.1 hvE) hv1)
  rcases r with _ | w
  · exact (hr' _ htE ⟨hlt, hle⟩).elim
  obtain ⟨hwE, ⟨hw1, -⟩, hwmin⟩ := hr'
  obtain rfl : w = A.stop x v := by
    by_contra hne
    exact ds_no_bd (hE.1 hwE) hw1 (lt_of_le_of_ne (hwmin _ htE ⟨hlt, hle⟩) hne)
  exact ⟨(v, A.stop x v), rfl, hok⟩

end FirstScan

/-- **The first scan from three capped delimiter searches** (`alg:atom-access`).  Let `E` be a
visible delimiter set at the mass cap `m` of `R`, and let `p` be the last element of `E` in
`[α - m, α]`, `q` the first one in `(α, α + m]` and, when `q` exists, `r` the first one in
`(q, q + m]`.  For a window of length at most `R`, the first scan reports the atom `[p, q)` if
that pair passes the scan test, otherwise the atom `[q, r)` if that pair passes, and otherwise
nothing; a reported atom carries its own payload. -/
theorem firstIn_eq_pick {R α β : ℝ} {m : ℕ} (hm : ∀ k : ℕ, (k : ℝ) ≤ 2 * R ↔ k ≤ m)
    (hαβ : β - α ≤ R) {E : Finset ℕ} (hE : A.VisibleSet x m E) {p q r : Option ℕ}
    (hp : IsMaxIn E (fun e => α - m ≤ (e : ℝ) ∧ (e : ℝ) ≤ α) p)
    (hq : IsMinIn E (fun e => α < (e : ℝ) ∧ (e : ℝ) ≤ α + m) q)
    (hr : ∀ v, q = some v → IsMinIn E (fun e => v < e ∧ e ≤ v + m) r) :
    A.firstIn x R α β =
      (pick m α β (Option.map₂ Prod.mk p q) (Option.map₂ Prod.mk q r)).map
        fun st => (st.1, st.2, A.pay x st.1) := by
  by_cases h1 : ∃ st, Option.map₂ Prod.mk p q = some st ∧ PairOK m α β st
  · obtain ⟨st, hst, hok⟩ := h1
    rw [pick, ite_eq_left ⟨st, hst, hok⟩, hst, Option.map_some]
    obtain ⟨rfl, rfl⟩ := ds_map₂_eq_some hst
    exact ds_caseA hm hE hp hq hok
  have hgt : ∀ s ∈ A.candidates x R α β, α < s := fun s hs => ds_lt_of_not hm hE hp hq h1 hs
  by_cases h2 : ∃ st, Option.map₂ Prod.mk q r = some st ∧ PairOK m α β st
  · obtain ⟨st, hst, hok⟩ := h2
    rw [pick, ite_eq_right h1, ite_eq_left ⟨st, hst, hok⟩, hst, Option.map_some]
    obtain ⟨rfl, rfl⟩ := ds_map₂_eq_some hst
    exact ds_caseB hm hE hq (hr _ rfl) hgt hok
  · rw [pick, ite_eq_right h1, ite_eq_right h2, Option.map_none, firstIn_eq_none_iff]
    by_contra hne
    have hne' := nonempty_iff_ne_empty.2 hne
    exact h2 (ds_caseC hm hαβ hE hq hr hgt (min'_mem _ hne') fun s' hs' => min'_le _ _ hs')

end MonoidProduct.HiddenAtoms.Partition
