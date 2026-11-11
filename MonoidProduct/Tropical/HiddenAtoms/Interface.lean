import MonoidProduct.Tropical.ExactHistory

set_option linter.style.header false

/-!
# The hidden-atom source interface

The containing-atom interface (stated before `hid:neighbor-or`) and the strong
interface `hid:strong-interface` of `square-root-products-and-optimization.tex`,
as contracts on clean factorizations with inputwise profiles (`HasProfile`).
Semantic partition data is separate from query access.

## Semantics

A `Partition X P` fixes a public host `[lo, hi)` of integer ticks.  Every
promise input `x : X` determines a finite set of boundaries `bd x` containing
both host ends, hence an ordered partition of the host into consecutive,
nonempty, half-open atoms `[s, t)`, and a payload `pay x s : P` for the atom
starting at `s`.  The atom count and atom ordinals are never part of an output:
access is by public physical tick.

* `start x p`, `stop x p`: the atom `[start, stop)` containing tick `p`;
  `locate x p` is `(start, stop, payload)`, and `mass x p = stop - start`.
* Masses are positive (`mass_pos`), they add up to the host mass exactly
  (`sum_mass`), a boundary tick belongs to the atom on its right
  (`start_of_mem`), and ticks outside the host read the known sentinel
  `none` (`atomAt`).
* `firstIn x R a b`, `lastIn x R a b`: the first and last atom whose center
  lies in the real window `[a, b)` and whose mass is at most `2R`, with its
  endpoints and payload, or `none`.

## Access contracts

All factorizations read the original physical input `read : X → I → S`.  Their
supports may overlap; nothing requires different atoms to read disjoint
positions.

* `HasLocator A read c`: for every host tick `p`, `locate · p` has the
  profile `c √(mass x p)` at every input `x`.
* `HasScanner A read κ`: for every public scale `R > 0` and every public window
  of length at most `R`, both scans have the constant profile `κ √R`.
* `HasStrongInterface A read c K`: both, with scanner coefficient `K · c`.

A pointwise locator does not provide the scanner; `HasStrongInterface` keeps it
as a separate hypothesis.  Validation requirements are not part of these
contracts.

## Stability

* `comap`: restriction of the promise; the original source map is kept.
* `restrict`: a whole-atom subhost `[a, b)`, where `a` and `b` are boundaries
  of every promise input (shared boundary context).  Locator answers are
  unchanged, and a scan of the subhost is the scan of the parent on the window
  clipped to `[a, b)`, with the same scale and cap (`restrict_firstIn`).
* `firstIn_clip`, `lastIn_clip`: clipping a window at the host ends changes
  nothing, scale and cap included.
* `padRight`: a known atom appended at the right end (identity padding),
  free of queries.
* `refine`: a fixed integer refinement of the lattice; scale and window are
  divided by the refinement factor, profiles do not increase.
* Real points and the manuscript's right-closed convention `(x_{i-1}, x_i]` are
  converted to ticks by `⌊q⌋₊` and `⌈q⌉₊ - 1` (`floor_mem_atom`,
  `rightClosed_mem_atom`), with the containing atom preserved.
-/

namespace MonoidProduct.HiddenAtoms

open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory Finset

/-- **A hidden partition of a public host into consecutive atoms.**  The host
`[lo, hi)` is public; the boundaries and payloads depend on the input. -/
structure Partition (X P : Type) where
  /-- The left end of the host. -/
  lo : ℕ
  /-- The right end of the host (excluded). -/
  hi : ℕ
  lo_le_hi : lo ≤ hi
  /-- The atom boundaries of an input. -/
  bd : X → Finset ℕ
  lo_mem : ∀ x, lo ∈ bd x
  hi_mem : ∀ x, hi ∈ bd x
  bd_subset : ∀ x, bd x ⊆ Icc lo hi
  /-- The payload of the atom starting at a boundary; other ticks are ignored. -/
  pay : X → ℕ → P

namespace Partition

variable {X Y P : Type} (A : Partition X P)

/-! ## Semantics -/

/-- The left end of the atom containing tick `p`: the last boundary at most `p`. -/
def start (x : X) (p : ℕ) : ℕ := ((A.bd x).filter (· ≤ p)).sup id

/-- The right end of the atom containing tick `p`: the first boundary above `p`
(the host end `hi` when `p` is not below it). -/
def stop (x : X) (p : ℕ) : ℕ :=
  (insert A.hi ((A.bd x).filter (p < ·))).min' (insert_nonempty _ _)

/-- The mass of the atom containing tick `p`. -/
def mass (x : X) (p : ℕ) : ℕ := A.stop x p - A.start x p

/-- **The containing-atom output**: endpoints and payload. -/
def locate (x : X) (p : ℕ) : ℕ × ℕ × P := (A.start x p, A.stop x p, A.pay x (A.start x p))

/-- The containing atom, with the known sentinel `none` outside the host. -/
def atomAt (x : X) (p : ℕ) : Option (ℕ × ℕ × P) :=
  if A.lo ≤ p ∧ p < A.hi then some (A.locate x p) else none

/-- The left ends of the atoms. -/
def starts (x : X) : Finset ℕ := (A.bd x).filter (· < A.hi)

/-- The center of the atom starting at `s`, as a real coordinate. -/
noncomputable def center (x : X) (s : ℕ) : ℝ := ((s : ℝ) + A.stop x s) / 2

/-- The atom starting at `s` is reported by a scan at scale `R` of the window
`[a, b)`: its center is in the window and its mass is at most `2R`. -/
def Eligible (x : X) (R a b : ℝ) (s : ℕ) : Prop :=
  a ≤ A.center x s ∧ A.center x s < b ∧ (A.mass x s : ℝ) ≤ 2 * R

open Classical in
/-- The left ends of the atoms reported by a scan. -/
noncomputable def candidates (x : X) (R a b : ℝ) : Finset ℕ :=
  (A.starts x).filter (A.Eligible x R a b)

open Classical in
/-- **The first scan**: the first atom with center in `[a, b)` and mass at most
`2R`, with endpoints and payload, or `none` when there is no such atom. -/
noncomputable def firstIn (x : X) (R a b : ℝ) : Option (ℕ × ℕ × P) :=
  if h : (A.candidates x R a b).Nonempty then
    some (A.locate x ((A.candidates x R a b).min' h)) else none

open Classical in
/-- **The last scan**: the last atom with center in `[a, b)` and mass at most
`2R`, or `none`. -/
noncomputable def lastIn (x : X) (R a b : ℝ) : Option (ℕ × ℕ × P) :=
  if h : (A.candidates x R a b).Nonempty then
    some (A.locate x ((A.candidates x R a b).max' h)) else none

/-! ## Atoms -/

variable {A} {x : X} {p q : ℕ}

theorem lo_le_of_mem {b : ℕ} (hb : b ∈ A.bd x) : A.lo ≤ b := (mem_Icc.1 (A.bd_subset x hb)).1

theorem le_hi_of_mem {b : ℕ} (hb : b ∈ A.bd x) : b ≤ A.hi := (mem_Icc.1 (A.bd_subset x hb)).2

theorem le_start {b : ℕ} (hb : b ∈ A.bd x) (hbp : b ≤ p) : b ≤ A.start x p :=
  le_sup (f := id) (mem_filter.2 ⟨hb, hbp⟩)

theorem start_le_self : A.start x p ≤ p := Finset.sup_le fun _ hb => (mem_filter.1 hb).2

theorem start_mem (hp : A.lo ≤ p) : A.start x p ∈ A.bd x := by
  obtain ⟨s, hs, heq⟩ := exists_mem_eq_sup ((A.bd x).filter (· ≤ p))
    ⟨A.lo, mem_filter.2 ⟨A.lo_mem x, hp⟩⟩ id
  rw [start, heq]
  exact (mem_filter.1 hs).1

theorem lo_le_start (hp : A.lo ≤ p) : A.lo ≤ A.start x p := le_start (A.lo_mem x) hp

theorem stop_le {b : ℕ} (hb : b ∈ A.bd x) (hpb : p < b) : A.stop x p ≤ b :=
  min'_le _ _ (mem_insert_of_mem (mem_filter.2 ⟨hb, hpb⟩))

theorem stop_le_hi : A.stop x p ≤ A.hi := min'_le _ _ (mem_insert_self _ _)

theorem stop_mem (hp : p < A.hi) : A.stop x p ∈ A.bd x ∧ p < A.stop x p := by
  have h := min'_mem (insert A.hi ((A.bd x).filter (p < ·))) (insert_nonempty _ _)
  rcases mem_insert.1 h with h | h
  · change A.stop x p = A.hi at h
    rw [h]
    exact ⟨A.hi_mem x, hp⟩
  · exact mem_filter.1 h

theorem lt_stop (hp : p < A.hi) : p < A.stop x p := (stop_mem hp).2

/-- **No boundary lies strictly inside an atom.** -/
theorem not_mem_of_lt_of_lt {b : ℕ} (hb : b ∈ A.bd x) (h1 : A.start x p < b)
    (h2 : b < A.stop x p) : False := by
  rcases le_or_gt b p with h | h
  · exact absurd (le_start hb h) (not_le.2 h1)
  · exact absurd (stop_le hb h) (not_le.2 h2)

/-- Characterization of the left end. -/
theorem start_eq_of {s : ℕ} (hs : s ∈ A.bd x) (hsp : s ≤ p)
    (h : ∀ b ∈ A.bd x, b ≤ p → b ≤ s) : A.start x p = s :=
  le_antisymm (Finset.sup_le fun b hb => h b (mem_filter.1 hb).1 (mem_filter.1 hb).2)
    (le_start hs hsp)

/-- Characterization of the right end. -/
theorem stop_eq_of {t : ℕ} (ht : t ∈ A.bd x) (hpt : p < t)
    (h : ∀ b ∈ A.bd x, p < b → t ≤ b) : A.stop x p = t := by
  refine le_antisymm (stop_le ht hpt) (le_min' _ _ _ fun b hb => ?_)
  rcases mem_insert.1 hb with rfl | hb
  · exact le_hi_of_mem ht
  · exact h b (mem_filter.1 hb).1 (mem_filter.1 hb).2

/-- **The atom of a tick is determined by two consecutive boundaries around it.** -/
theorem start_stop_eq_of {s t : ℕ} (hs : s ∈ A.bd x) (ht : t ∈ A.bd x) (hsp : s ≤ p)
    (hpt : p < t) (hno : ∀ b ∈ A.bd x, ¬ (s < b ∧ b < t)) :
    A.start x p = s ∧ A.stop x p = t := by
  refine ⟨start_eq_of hs hsp fun b hb hbp => ?_, stop_eq_of ht hpt fun b hb hpb => ?_⟩
  · by_contra h
    exact hno b hb ⟨not_le.1 h, hbp.trans_lt hpt⟩
  · by_contra h
    exact hno b hb ⟨hsp.trans_lt hpb, not_le.1 h⟩

/-- **Endpoint ownership**: a boundary tick belongs to the atom on its right. -/
theorem start_of_mem {b : ℕ} (hb : b ∈ A.bd x) : A.start x b = b :=
  start_eq_of hb le_rfl fun _ _ h => h

theorem start_lt_stop (hp : p < A.hi) : A.start x p < A.stop x p :=
  start_le_self.trans_lt (lt_stop hp)

/-- **Atoms have positive mass.** -/
theorem mass_pos (hp : p < A.hi) : 0 < A.mass x p := Nat.sub_pos_of_lt (start_lt_stop hp)

/-- Every tick of an atom has the same atom. -/
theorem start_eq_start (hp : A.lo ≤ p) (hq1 : A.start x p ≤ q) (hq2 : q < A.stop x p) :
    A.start x q = A.start x p :=
  start_eq_of (start_mem hp) hq1 fun b hb hbq => by
    by_contra h
    exact not_mem_of_lt_of_lt hb (not_le.1 h) (hbq.trans_lt hq2)

/-- Every tick of an atom has the same atom. -/
theorem stop_eq_stop (hp : p < A.hi) (hq1 : A.start x p ≤ q) (hq2 : q < A.stop x p) :
    A.stop x q = A.stop x p :=
  stop_eq_of (stop_mem hp).1 hq2 fun b hb hqb => by
    by_contra h
    exact not_mem_of_lt_of_lt hb (hq1.trans_lt hqb) (not_le.1 h)

theorem stop_start (hp' : p < A.hi) : A.stop x (A.start x p) = A.stop x p :=
  stop_eq_stop hp' le_rfl (start_lt_stop hp')

theorem mem_starts {s : ℕ} : s ∈ A.starts x ↔ s ∈ A.bd x ∧ s < A.hi := mem_filter

theorem mass_of_mem {s : ℕ} (hs : s ∈ A.bd x) : A.mass x s = A.stop x s - s := by
  rw [mass, start_of_mem hs]

/-- The atom of tick `p` covers exactly the ticks `[start, stop)`. -/
theorem start_eq_iff {s : ℕ} (hs : s ∈ A.starts x) :
    (A.lo ≤ p ∧ p < A.hi) ∧ A.start x p = s ↔ s ≤ p ∧ p < A.stop x s := by
  obtain ⟨hsb, hsh⟩ := mem_starts.1 hs
  constructor
  · rintro ⟨⟨hp, hp'⟩, rfl⟩
    exact ⟨start_le_self, by rw [stop_start hp']; exact lt_stop hp'⟩
  · rintro ⟨h1, h2⟩
    have hlo := lo_le_of_mem hsb
    refine ⟨⟨hlo.trans h1, h2.trans_le stop_le_hi⟩, ?_⟩
    rw [start_eq_start (p := s) hlo (by rw [start_of_mem hsb]; exact h1) h2, start_of_mem hsb]

/-- **The masses of the atoms add up to the host mass.** -/
theorem sum_mass (x : X) : ∑ s ∈ A.starts x, A.mass x s = A.hi - A.lo := by
  classical
  have hmaps : ((Ico A.lo A.hi : Finset ℕ) : Set ℕ).MapsTo (A.start x) (A.starts x) := by
    intro p hp
    rw [coe_Ico, Set.mem_Ico] at hp
    exact mem_starts.2 ⟨start_mem hp.1, start_le_self.trans_lt hp.2⟩
  rw [← Nat.card_Ico, card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun s hs => ?_
  have hfib : {p ∈ Ico A.lo A.hi | A.start x p = s} = Ico s (A.stop x s) := by
    ext p
    rw [mem_filter, mem_Ico, mem_Ico, ← start_eq_iff hs]
  rw [hfib, Nat.card_Ico, mass_of_mem (mem_starts.1 hs).1]

/-! ## Scans -/

theorem start_lt_center {s : ℕ} (hs : s ∈ A.starts x) : (s : ℝ) < A.center x s := by
  have h : s < A.stop x s := lt_stop (mem_starts.1 hs).2
  have h' : (s : ℝ) < A.stop x s := by exact_mod_cast h
  rw [center]
  linarith

theorem center_lt_stop {s : ℕ} (hs : s ∈ A.starts x) : A.center x s < A.stop x s := by
  have h : s < A.stop x s := lt_stop (mem_starts.1 hs).2
  have h' : (s : ℝ) < A.stop x s := by exact_mod_cast h
  rw [center]
  linarith

theorem mem_candidates {R a b : ℝ} {s : ℕ} :
    s ∈ A.candidates x R a b ↔ s ∈ A.starts x ∧ A.Eligible x R a b s := by
  classical
  rw [candidates, mem_filter]

theorem candidates_subset {R a b : ℝ} : A.candidates x R a b ⊆ A.starts x := fun _ hs =>
  (mem_candidates.1 hs).1

/-- Two finite sets that are equal have equal minima. -/
theorem min'_congr {s t : Finset ℕ} (h : s = t) (hs : s.Nonempty) (ht : t.Nonempty) :
    s.min' hs = t.min' ht := by
  subst h
  rfl

/-- Two finite sets that are equal have equal maxima. -/
theorem max'_congr {s t : Finset ℕ} (h : s = t) (hs : s.Nonempty) (ht : t.Nonempty) :
    s.max' hs = t.max' ht := by
  subst h
  rfl

/-- Scans of two partitions agree when they report the same left ends and the
same atoms there. -/
theorem firstIn_congr {B : Partition Y P} {y : Y} {R a b R' a' b' : ℝ}
    (hc : B.candidates y R' a' b' = A.candidates x R a b)
    (hl : ∀ s ∈ A.candidates x R a b, B.locate y s = A.locate x s) :
    B.firstIn y R' a' b' = A.firstIn x R a b := by
  unfold firstIn
  by_cases h : (A.candidates x R a b).Nonempty
  · have h' : (B.candidates y R' a' b').Nonempty := hc ▸ h
    simp only [h, h', ↓reduceDIte]
    rw [min'_congr hc h' h]
    exact congrArg some (hl _ (min'_mem _ h))
  · have h' : ¬ (B.candidates y R' a' b').Nonempty := hc ▸ h
    simp only [h, h', ↓reduceDIte]

/-- Scans of two partitions agree when they report the same left ends and the
same atoms there. -/
theorem lastIn_congr {B : Partition Y P} {y : Y} {R a b R' a' b' : ℝ}
    (hc : B.candidates y R' a' b' = A.candidates x R a b)
    (hl : ∀ s ∈ A.candidates x R a b, B.locate y s = A.locate x s) :
    B.lastIn y R' a' b' = A.lastIn x R a b := by
  unfold lastIn
  by_cases h : (A.candidates x R a b).Nonempty
  · have h' : (B.candidates y R' a' b').Nonempty := hc ▸ h
    simp only [h, h', ↓reduceDIte]
    rw [max'_congr hc h' h]
    exact congrArg some (hl _ (max'_mem _ h))
  · have h' : ¬ (B.candidates y R' a' b').Nonempty := hc ▸ h
    simp only [h, h', ↓reduceDIte]

/-- A reported atom is a genuine atom of the host. -/
theorem firstIn_eq_some {R a b : ℝ} {o : ℕ × ℕ × P} (h : A.firstIn x R a b = some o) :
    ∃ s ∈ A.candidates x R a b, o = A.locate x s := by
  unfold firstIn at h
  split_ifs at h with hne
  exact ⟨_, min'_mem _ hne, (Option.some.inj h).symm⟩

/-- A reported atom is a genuine atom of the host. -/
theorem lastIn_eq_some {R a b : ℝ} {o : ℕ × ℕ × P} (h : A.lastIn x R a b = some o) :
    ∃ s ∈ A.candidates x R a b, o = A.locate x s := by
  unfold lastIn at h
  split_ifs at h with hne
  exact ⟨_, max'_mem _ hne, (Option.some.inj h).symm⟩

/-- A scan reports nothing exactly when no atom is eligible. -/
theorem firstIn_eq_none_iff {R a b : ℝ} :
    A.firstIn x R a b = none ↔ A.candidates x R a b = ∅ := by
  unfold firstIn
  by_cases h : (A.candidates x R a b).Nonempty
  · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff]
    exact h.ne_empty
  · simp only [h, ↓reduceDIte, true_iff]
    exact not_nonempty_iff_eq_empty.1 h

/-- A scan reports nothing exactly when no atom is eligible. -/
theorem lastIn_eq_none_iff {R a b : ℝ} :
    A.lastIn x R a b = none ↔ A.candidates x R a b = ∅ := by
  unfold lastIn
  by_cases h : (A.candidates x R a b).Nonempty
  · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff]
    exact h.ne_empty
  · simp only [h, ↓reduceDIte, true_iff]
    exact not_nonempty_iff_eq_empty.1 h

/-- The first scan reports the leftmost eligible atom. -/
theorem firstIn_eq_of {R a b : ℝ} {s : ℕ} (hs : s ∈ A.candidates x R a b)
    (hmin : ∀ s' ∈ A.candidates x R a b, s ≤ s') :
    A.firstIn x R a b = some (A.locate x s) := by
  unfold firstIn
  have h : (A.candidates x R a b).Nonempty := ⟨s, hs⟩
  simp only [h, ↓reduceDIte]
  rw [le_antisymm (min'_le _ _ hs) (le_min' _ _ _ hmin)]

/-- The last scan reports the rightmost eligible atom. -/
theorem lastIn_eq_of {R a b : ℝ} {s : ℕ} (hs : s ∈ A.candidates x R a b)
    (hmax : ∀ s' ∈ A.candidates x R a b, s' ≤ s) :
    A.lastIn x R a b = some (A.locate x s) := by
  unfold lastIn
  have h : (A.candidates x R a b).Nonempty := ⟨s, hs⟩
  simp only [h, ↓reduceDIte]
  rw [le_antisymm (max'_le _ _ _ hmax) (le_max' _ _ hs)]

/-- Every atom center lies strictly inside the host, so clipping a window to the
host does not change which atoms are eligible. -/
theorem candidates_clip (R a b : ℝ) :
    A.candidates x R (max a A.lo) (min b A.hi) = A.candidates x R a b := by
  ext s
  rw [mem_candidates, mem_candidates]
  refine and_congr_right fun hs => ?_
  have h1 : (A.lo : ℝ) ≤ s := by exact_mod_cast lo_le_of_mem (mem_starts.1 hs).1
  have h2 : (A.stop x s : ℝ) ≤ A.hi := by exact_mod_cast (stop_le_hi : A.stop x s ≤ A.hi)
  have h3 := start_lt_center hs
  have h4 := center_lt_stop hs
  simp only [Eligible, max_le_iff, lt_min_iff]
  constructor
  · rintro ⟨⟨ha, -⟩, ⟨hb, -⟩, hm⟩
    exact ⟨ha, hb, hm⟩
  · rintro ⟨ha, hb, hm⟩
    exact ⟨⟨ha, by linarith⟩, ⟨hb, by linarith⟩, hm⟩

/-- **Clipping a window at the host ends** changes no scan: the nominal scale and
the mass cap stay the same. -/
theorem firstIn_clip (R a b : ℝ) :
    A.firstIn x R (max a A.lo) (min b A.hi) = A.firstIn x R a b :=
  firstIn_congr (candidates_clip R a b) fun _ _ => rfl

/-- **Clipping a window at the host ends** changes no scan. -/
theorem lastIn_clip (R a b : ℝ) :
    A.lastIn x R (max a A.lo) (min b A.hi) = A.lastIn x R a b :=
  lastIn_congr (candidates_clip R a b) fun _ _ => rfl

/-! ## Restricting the promise -/

variable (A) in
/-- The same partition on a restricted promise `e : Y → X`.  The boundaries and
payloads are those of the original input. -/
def comap (e : Y → X) : Partition Y P where
  lo := A.lo
  hi := A.hi
  lo_le_hi := A.lo_le_hi
  bd y := A.bd (e y)
  lo_mem y := A.lo_mem (e y)
  hi_mem y := A.hi_mem (e y)
  bd_subset y := A.bd_subset (e y)
  pay y := A.pay (e y)

@[simp] theorem comap_locate (e : Y → X) (y : Y) (p : ℕ) :
    (A.comap e).locate y p = A.locate (e y) p := rfl

@[simp] theorem comap_mass (e : Y → X) (y : Y) (p : ℕ) :
    (A.comap e).mass y p = A.mass (e y) p := rfl

theorem comap_firstIn (e : Y → X) (y : Y) (R a b : ℝ) :
    (A.comap e).firstIn y R a b = A.firstIn (e y) R a b := rfl

theorem comap_lastIn (e : Y → X) (y : Y) (R a b : ℝ) :
    (A.comap e).lastIn y R a b = A.lastIn (e y) R a b := rfl

/-! ## Whole-atom subhosts -/

variable (A) in
/-- **A whole-atom subhost** `[a, b)`: `a` and `b` are boundaries of every input
of the promise (shared boundary context).  The boundaries in between and the
payloads are those of the parent. -/
def restrict (a b : ℕ) (hab : a ≤ b) (ha : ∀ x, a ∈ A.bd x) (hb : ∀ x, b ∈ A.bd x) :
    Partition X P where
  lo := a
  hi := b
  lo_le_hi := hab
  bd x := (A.bd x).filter fun t => a ≤ t ∧ t ≤ b
  lo_mem x := mem_filter.2 ⟨ha x, le_rfl, hab⟩
  hi_mem x := mem_filter.2 ⟨hb x, hab, le_rfl⟩
  bd_subset _ _ ht := mem_Icc.2 (mem_filter.1 ht).2
  pay := A.pay

section Restrict

variable {a b : ℕ} {hab : a ≤ b} {ha : ∀ x, a ∈ A.bd x} {hb : ∀ x, b ∈ A.bd x}

theorem mem_restrict_bd {t : ℕ} :
    t ∈ (A.restrict a b hab ha hb).bd x ↔ t ∈ A.bd x ∧ a ≤ t ∧ t ≤ b := mem_filter

theorem restrict_start (hap : a ≤ p) (hpb : p < b) :
    (A.restrict a b hab ha hb).start x p = A.start x p :=
  start_eq_of (mem_restrict_bd.2 ⟨start_mem ((lo_le_of_mem (ha x)).trans hap),
    le_start (ha x) hap, start_le_self.trans hpb.le⟩) start_le_self
    fun _ ht htp => le_start (mem_restrict_bd.1 ht).1 htp

theorem restrict_stop (hap : a ≤ p) (hpb : p < b) :
    (A.restrict a b hab ha hb).stop x p = A.stop x p := by
  have hhi : p < A.hi := hpb.trans_le (le_hi_of_mem (hb x))
  exact stop_eq_of (mem_restrict_bd.2 ⟨(stop_mem hhi).1, hap.trans (lt_stop hhi).le,
    stop_le (hb x) hpb⟩) (lt_stop hhi) fun _ ht hpt => stop_le (mem_restrict_bd.1 ht).1 hpt

/-- A subhost reports the parent's atom, with the parent's payload. -/
theorem restrict_locate (hap : a ≤ p) (hpb : p < b) :
    (A.restrict a b hab ha hb).locate x p = A.locate x p := by
  simp only [locate, restrict_start hap hpb, restrict_stop hap hpb]
  rfl

theorem restrict_mass (hap : a ≤ p) (hpb : p < b) :
    (A.restrict a b hab ha hb).mass x p = A.mass x p := by
  simp only [mass, restrict_start hap hpb, restrict_stop hap hpb]

end Restrict

/-- An atom whose center is at or right of a boundary starts at or right of it. -/
theorem le_of_le_center {a s : ℕ} (ha : a ∈ A.bd x) (hs : s ∈ A.starts x)
    (h : (a : ℝ) ≤ A.center x s) : a ≤ s := by
  by_contra hlt
  have h1 : (A.stop x s : ℝ) ≤ a := by exact_mod_cast stop_le ha (not_le.1 hlt)
  have h2 := center_lt_stop hs
  linarith

/-- An atom whose center is left of a boundary starts left of it. -/
theorem lt_of_center_lt {b s : ℕ} (hs : s ∈ A.starts x) (h : A.center x s < b) : s < b := by
  have := start_lt_center hs
  exact_mod_cast this.trans h

section Restrict

variable {a b : ℕ} {hab : a ≤ b} {ha : ∀ x, a ∈ A.bd x} {hb : ∀ x, b ∈ A.bd x}

/-- The scans of a subhost are the parent's scans on the clipped window. -/
theorem restrict_candidates (R a' b' : ℝ) :
    (A.restrict a b hab ha hb).candidates x R a' b' =
      A.candidates x R (max a' a) (min b' b) := by
  ext s
  rw [mem_candidates, mem_candidates]
  constructor
  · rintro ⟨hs, h1, h2, h3⟩
    obtain ⟨hsb, hsh⟩ := mem_starts.1 hs
    obtain ⟨hsA, has, -⟩ := mem_restrict_bd.1 hsb
    change s < b at hsh
    have hsA' : s ∈ A.starts x := mem_starts.2 ⟨hsA, hsh.trans_le (le_hi_of_mem (hb x))⟩
    have hc : (A.restrict a b hab ha hb).center x s = A.center x s := by
      simp only [center, restrict_stop has hsh]
    rw [hc] at h1 h2
    rw [restrict_mass has hsh] at h3
    have hlt := start_lt_center hsA'
    have hsr : (a : ℝ) ≤ s := by exact_mod_cast has
    have hst : (A.stop x s : ℝ) ≤ b := by exact_mod_cast stop_le (hb x) hsh
    have hct := center_lt_stop hsA'
    exact ⟨hsA', max_le h1 (by linarith), lt_min h2 (by linarith), h3⟩
  · rintro ⟨hs, h1, h2, h3⟩
    have has := le_of_le_center (ha x) hs ((le_max_right _ _).trans h1)
    have hsh := lt_of_center_lt hs (h2.trans_le (min_le_right _ _))
    have hc : (A.restrict a b hab ha hb).center x s = A.center x s := by
      simp only [center, restrict_stop has hsh]
    refine ⟨mem_starts.2 ⟨mem_restrict_bd.2 ⟨(mem_starts.1 hs).1, has, hsh.le⟩, hsh⟩, ?_, ?_, ?_⟩
    · rw [hc]
      exact (le_max_left _ _).trans h1
    · rw [hc]
      exact h2.trans_le (min_le_left _ _)
    · rw [restrict_mass has hsh]
      exact h3

theorem restrict_locate_of_mem_candidates {R a' b' : ℝ} {s : ℕ}
    (hs : s ∈ A.candidates x R (max a' a) (min b' b)) :
    (A.restrict a b hab ha hb).locate x s = A.locate x s := by
  obtain ⟨hs, h1, h2, -⟩ := mem_candidates.1 hs
  exact restrict_locate (le_of_le_center (ha x) hs ((le_max_right _ _).trans h1))
    (lt_of_center_lt hs (h2.trans_le (min_le_right _ _)))

/-- **Scans of a whole-atom subhost** are the parent's scans of the window
clipped to the subhost, with the same nominal scale and mass cap. -/
theorem restrict_firstIn (R a' b' : ℝ) :
    (A.restrict a b hab ha hb).firstIn x R a' b' = A.firstIn x R (max a' a) (min b' b) :=
  firstIn_congr (restrict_candidates R a' b') fun _ hs => restrict_locate_of_mem_candidates hs

/-- **Scans of a whole-atom subhost** (last atom). -/
theorem restrict_lastIn (R a' b' : ℝ) :
    (A.restrict a b hab ha hb).lastIn x R a' b' = A.lastIn x R (max a' a) (min b' b) :=
  lastIn_congr (restrict_candidates R a' b') fun _ hs => restrict_locate_of_mem_candidates hs

end Restrict

/-! ## Identity padding -/

variable (A) in
/-- **A known atom appended at the right end**: the host grows to `[lo, hi + e)`,
and the new atom `[hi, hi + e)` has the known payload `z` on every input. -/
def padRight (e : ℕ) (z : P) : Partition X P where
  lo := A.lo
  hi := A.hi + e
  lo_le_hi := A.lo_le_hi.trans (Nat.le_add_right _ _)
  bd x := insert (A.hi + e) (A.bd x)
  lo_mem x := mem_insert_of_mem (A.lo_mem x)
  hi_mem _ := mem_insert_self _ _
  bd_subset x t ht := by
    rcases mem_insert.1 ht with rfl | ht
    · exact mem_Icc.2 ⟨A.lo_le_hi.trans (Nat.le_add_right _ _), le_rfl⟩
    · exact mem_Icc.2 ⟨lo_le_of_mem ht, (le_hi_of_mem ht).trans (Nat.le_add_right _ _)⟩
  pay x s := if s = A.hi then z else A.pay x s

section Pad

variable {e : ℕ} {z : P}

theorem padRight_start (hp : A.lo ≤ p) (hp' : p < A.hi) :
    (A.padRight e z).start x p = A.start x p := by
  refine start_eq_of (mem_insert_of_mem (start_mem hp)) start_le_self fun t ht htp => ?_
  rcases mem_insert.1 ht with rfl | ht
  · omega
  · exact le_start ht htp

theorem padRight_stop (hp' : p < A.hi) : (A.padRight e z).stop x p = A.stop x p := by
  refine stop_eq_of (mem_insert_of_mem (stop_mem hp').1) (lt_stop hp') fun t ht hpt => ?_
  rcases mem_insert.1 ht with rfl | ht
  · exact stop_le_hi.trans (Nat.le_add_right _ _)
  · exact stop_le ht hpt

/-- Below the padding nothing changes. -/
theorem padRight_locate (hp : A.lo ≤ p) (hp' : p < A.hi) :
    (A.padRight e z).locate x p = A.locate x p := by
  have hne : A.start x p ≠ A.hi := (start_le_self.trans_lt hp').ne
  simp only [locate, padRight_start hp hp', padRight_stop hp']
  simp [padRight, hne]

theorem padRight_mass (hp : A.lo ≤ p) (hp' : p < A.hi) :
    (A.padRight e z).mass x p = A.mass x p := by
  simp only [mass, padRight_start hp hp', padRight_stop hp']

/-- In the padding the answer is the known atom. -/
theorem padRight_locate_pad (hp : A.hi ≤ p) (hp' : p < A.hi + e) :
    (A.padRight e z).locate x p = (A.hi, A.hi + e, z) := by
  have hs : (A.padRight e z).start x p = A.hi :=
    start_eq_of (mem_insert_of_mem (A.hi_mem x)) hp fun t ht htp => by
      rcases mem_insert.1 ht with rfl | ht
      · omega
      · exact le_hi_of_mem ht
  have ht : (A.padRight e z).stop x p = A.hi + e :=
    stop_eq_of (mem_insert_self _ _) hp' fun t ht hpt => by
      rcases mem_insert.1 ht with rfl | ht
      · exact le_rfl
      · exact absurd ((le_hi_of_mem ht).trans hp) (not_le.2 hpt)
  simp only [locate, hs, ht]
  simp [padRight]

theorem padRight_mass_pad (hp : A.hi ≤ p) (hp' : p < A.hi + e) :
    (A.padRight e z).mass x p = e := by
  have h := padRight_locate_pad (x := x) (z := z) hp hp'
  simp only [locate, Prod.mk.injEq] at h
  rw [mass, h.1, h.2.1]
  omega

/-- The padding atom is reported by a scan at scale `R` of `[a, b)`. -/
def PadOK (A : Partition X P) (e : ℕ) (R a b : ℝ) : Prop :=
  a ≤ ((A.hi : ℝ) + (A.hi + e)) / 2 ∧ ((A.hi : ℝ) + (A.hi + e)) / 2 < b ∧ (e : ℝ) ≤ 2 * R

theorem padRight_mem_candidates (he : 0 < e) {R a b : ℝ} {s : ℕ} :
    s ∈ (A.padRight e z).candidates x R a b ↔
      s ∈ A.candidates x R a b ∨ (s = A.hi ∧ A.PadOK e R a b) := by
  rw [mem_candidates, mem_candidates, mem_starts, mem_starts]
  change (s ∈ insert (A.hi + e) (A.bd x) ∧ s < A.hi + e) ∧ _ ↔ _
  rcases lt_trichotomy s A.hi with hs | rfl | hs
  · have hmem : s ∈ insert (A.hi + e) (A.bd x) ↔ s ∈ A.bd x := by
      rw [mem_insert]
      exact ⟨fun h => h.resolve_left (by omega), Or.inr⟩
    rw [hmem]
    have hne : ¬ (s = A.hi ∧ A.PadOK e R a b) := fun h => (Nat.ne_of_lt hs) h.1
    simp only [hne, or_false]
    constructor
    · rintro ⟨⟨hsb, -⟩, h1, h2, h3⟩
      have hc : (A.padRight e z).center x s = A.center x s := by
        simp only [center, padRight_stop hs]
      rw [hc] at h1 h2
      rw [padRight_mass (lo_le_of_mem hsb) hs] at h3
      exact ⟨⟨hsb, hs⟩, h1, h2, h3⟩
    · rintro ⟨⟨hsb, -⟩, h1, h2, h3⟩
      have hc : (A.padRight e z).center x s = A.center x s := by
        simp only [center, padRight_stop hs]
      refine ⟨⟨hsb, by omega⟩, ?_, ?_, ?_⟩
      · rw [hc]; exact h1
      · rw [hc]; exact h2
      · rw [padRight_mass (lo_le_of_mem hsb) hs]; exact h3
  · have hst : (A.padRight e z).stop x A.hi = A.hi + e := by
      have h := padRight_locate_pad (x := x) (z := z) le_rfl (by omega : A.hi < A.hi + e)
      simp only [locate, Prod.mk.injEq] at h
      exact h.2.1
    have hm := padRight_mass_pad (x := x) (z := z) le_rfl (by omega : A.hi < A.hi + e)
    simp only [lt_self_iff_false, and_false, false_and, false_or, true_and, Eligible, center,
      hst, hm, PadOK, Nat.cast_add]
    exact ⟨fun h => h.2, fun h => ⟨⟨mem_insert_of_mem (A.hi_mem x), by omega⟩, h⟩⟩
  · have h2 : ¬ (s ∈ insert (A.hi + e) (A.bd x) ∧ s < A.hi + e) := by
      rintro ⟨hsb, hlt⟩
      rcases mem_insert.1 hsb with rfl | hsb
      · exact lt_irrefl _ hlt
      · exact absurd (le_hi_of_mem hsb) (not_le.2 hs)
    constructor
    · rintro ⟨h, -⟩
      exact absurd h h2
    · rintro (⟨⟨-, hlt⟩, -⟩ | ⟨rfl, -⟩)
      · omega
      · omega

open Classical in
/-- **The first scan of a padded host**: the original first scan, else the
padding atom when it is eligible. -/
theorem padRight_firstIn (he : 0 < e) (R a b : ℝ) :
    (A.padRight e z).firstIn x R a b =
      (A.firstIn x R a b).or
        (if A.PadOK e R a b then some (A.hi, A.hi + e, z) else none) := by
  classical
  by_cases hA : (A.candidates x R a b).Nonempty
  · set m := (A.candidates x R a b).min' hA
    have hm : m ∈ A.candidates x R a b := min'_mem _ hA
    have hmA := mem_starts.1 (candidates_subset hm)
    have hP : (A.padRight e z).candidates x R a b |>.Nonempty :=
      ⟨m, padRight_mem_candidates he |>.2 (Or.inl hm)⟩
    have hmin : ((A.padRight e z).candidates x R a b).min' hP = m := by
      refine le_antisymm (min'_le _ _ (padRight_mem_candidates he |>.2 (Or.inl hm)))
        (le_min' _ _ _ fun s hs => ?_)
      rcases (padRight_mem_candidates he).1 hs with hs | ⟨rfl, -⟩
      · exact min'_le _ _ hs
      · exact hmA.2.le
    have hfirst : A.firstIn x R a b = some (A.locate x m) := by
      simp only [firstIn, hA, ↓reduceDIte, m]
    rw [hfirst, Option.some_or]
    simp only [firstIn, hP, ↓reduceDIte, hmin]
    rw [padRight_locate (lo_le_of_mem hmA.1) hmA.2]
  · have hfirst : A.firstIn x R a b = none := by simp only [firstIn, hA, ↓reduceDIte]
    rw [hfirst, Option.none_or]
    by_cases hok : A.PadOK e R a b
    · have hP : ((A.padRight e z).candidates x R a b).Nonempty :=
        ⟨A.hi, (padRight_mem_candidates he).2 (Or.inr ⟨rfl, hok⟩)⟩
      have hmin : ((A.padRight e z).candidates x R a b).min' hP = A.hi := by
        refine le_antisymm (min'_le _ _ ((padRight_mem_candidates he).2 (Or.inr ⟨rfl, hok⟩)))
          (le_min' _ _ _ fun s hs => ?_)
        rcases (padRight_mem_candidates he).1 hs with hs | ⟨rfl, -⟩
        · exact absurd ⟨s, hs⟩ hA
        · exact le_rfl
      simp only [firstIn, hP, ↓reduceDIte, hmin, hok, ↓reduceIte]
      rw [padRight_locate_pad le_rfl (by omega)]
    · have hP : ¬ ((A.padRight e z).candidates x R a b).Nonempty := by
        rintro ⟨s, hs⟩
        rcases (padRight_mem_candidates he).1 hs with hs | h
        · exact hA ⟨s, hs⟩
        · exact hok h.2
      simp only [firstIn, hP, ↓reduceDIte, hok, ↓reduceIte]

open Classical in
/-- **The last scan of a padded host**: the padding atom when it is eligible,
else the original last scan. -/
theorem padRight_lastIn (he : 0 < e) (R a b : ℝ) :
    (A.padRight e z).lastIn x R a b =
      if A.PadOK e R a b then some (A.hi, A.hi + e, z) else A.lastIn x R a b := by
  classical
  by_cases hok : A.PadOK e R a b
  · have hmem := (padRight_mem_candidates (x := x) (z := z) he (R := R) (a := a) (b := b)).2
      (Or.inr ⟨rfl, hok⟩)
    have hP : ((A.padRight e z).candidates x R a b).Nonempty := ⟨A.hi, hmem⟩
    have hmax : ((A.padRight e z).candidates x R a b).max' hP = A.hi := by
      refine le_antisymm (max'_le _ _ _ fun s hs => ?_) (le_max' _ _ hmem)
      rcases (padRight_mem_candidates he).1 hs with hs | ⟨rfl, -⟩
      · exact (mem_starts.1 (candidates_subset hs)).2.le
      · exact le_rfl
    simp only [lastIn, hP, ↓reduceDIte, hmax, hok, ↓reduceIte]
    rw [padRight_locate_pad le_rfl (by omega)]
  · simp only [hok, ↓reduceIte]
    refine lastIn_congr ?_ fun s hs => ?_
    · ext s
      rw [padRight_mem_candidates he]
      exact ⟨fun h => h.resolve_right fun h => hok h.2, Or.inl⟩
    · have hs' := mem_starts.1 (candidates_subset hs)
      exact padRight_locate (lo_le_of_mem hs'.1) hs'.2

end Pad

/-! ## Refining the lattice -/

variable (A) in
/-- **A fixed refinement of the lattice by the factor `k`**: every tick is split
into `k` ticks.  Boundaries and the host ends are multiplied by `k`. -/
def refine (k : ℕ) : Partition X P where
  lo := k * A.lo
  hi := k * A.hi
  lo_le_hi := Nat.mul_le_mul_left k A.lo_le_hi
  bd x := (A.bd x).image (k * ·)
  lo_mem x := mem_image_of_mem _ (A.lo_mem x)
  hi_mem x := mem_image_of_mem _ (A.hi_mem x)
  bd_subset x t ht := by
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ht
    exact mem_Icc.2 ⟨Nat.mul_le_mul_left k (lo_le_of_mem hu),
      Nat.mul_le_mul_left k (le_hi_of_mem hu)⟩
  pay x s := A.pay x (s / k)

section Refine

variable {k : ℕ}

theorem refine_start (hk : 0 < k) (hp : k * A.lo ≤ p) :
    (A.refine k).start x p = k * A.start x (p / k) := by
  have hlo : A.lo ≤ p / k := (Nat.le_div_iff_mul_le hk).2 (by rw [mul_comm]; exact hp)
  refine start_eq_of (mem_image_of_mem _ (start_mem hlo))
    ((Nat.mul_le_mul_left k start_le_self).trans (Nat.mul_div_le p k)) fun t ht htp => ?_
  obtain ⟨u, hu, rfl⟩ := mem_image.1 ht
  have : u ≤ p / k := (Nat.le_div_iff_mul_le hk).2 (by rw [mul_comm]; exact htp)
  exact Nat.mul_le_mul_left k (le_start hu this)

theorem refine_stop (hk : 0 < k) (hp' : p < k * A.hi) :
    (A.refine k).stop x p = k * A.stop x (p / k) := by
  have hhi : p / k < A.hi := (Nat.div_lt_iff_lt_mul hk).2 (by rw [mul_comm]; exact hp')
  have hlt : p < k * A.stop x (p / k) :=
    (Nat.lt_mul_div_succ p hk).trans_le (Nat.mul_le_mul_left k (lt_stop hhi))
  refine stop_eq_of (mem_image_of_mem _ (stop_mem hhi).1) hlt fun t ht hpt => ?_
  obtain ⟨u, hu, rfl⟩ := mem_image.1 ht
  have : p / k < u := by
    by_contra h
    exact absurd ((Nat.mul_le_mul_left k (not_lt.1 h)).trans (Nat.mul_div_le p k)) (not_le.2 hpt)
  exact Nat.mul_le_mul_left k (stop_le hu this)

/-- The refined atom is the original atom, scaled. -/
theorem refine_locate (hk : 0 < k) (hp : k * A.lo ≤ p) (hp' : p < k * A.hi) :
    (A.refine k).locate x p =
      (k * (A.locate x (p / k)).1, k * (A.locate x (p / k)).2.1, (A.locate x (p / k)).2.2) := by
  simp only [locate, refine_start hk hp, refine_stop hk hp']
  simp [refine, Nat.mul_div_cancel_left _ hk]

theorem refine_mass (hk : 0 < k) (hp : k * A.lo ≤ p) (hp' : p < k * A.hi) :
    (A.refine k).mass x p = k * A.mass x (p / k) := by
  rw [mass, refine_start hk hp, refine_stop hk hp', mass, Nat.mul_sub]

theorem refine_stop_mul (hk : 0 < k) {u : ℕ} (hu : u < A.hi) :
    (A.refine k).stop x (k * u) = k * A.stop x u := by
  rw [refine_stop hk (Nat.mul_lt_mul_of_pos_left hu hk), Nat.mul_div_cancel_left _ hk]

theorem refine_candidates (hk : 0 < k) (R a b : ℝ) :
    (A.refine k).candidates x R a b =
      (A.candidates x (R / k) (a / k) (b / k)).image (k * ·) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  ext s
  rw [mem_image, mem_candidates, mem_starts]
  constructor
  · rintro ⟨⟨hsb, hsh⟩, h1, h2, h3⟩
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hsb
    have huh : u < A.hi := Nat.lt_of_mul_lt_mul_left hsh
    have hlo : k * A.lo ≤ k * u := Nat.mul_le_mul_left k (lo_le_of_mem hu)
    have hc : (A.refine k).center x (k * u) = k * A.center x u := by
      simp only [center, refine_stop_mul hk huh]
      push_cast
      ring
    have hm : (A.refine k).mass x (k * u) = k * A.mass x u := by
      rw [refine_mass hk hlo hsh, Nat.mul_div_cancel_left _ hk]
    rw [hc] at h1 h2
    rw [hm] at h3
    push_cast at h3
    refine ⟨u, mem_candidates.2 ⟨mem_starts.2 ⟨hu, huh⟩, ?_, ?_, ?_⟩, rfl⟩
    · rw [div_le_iff₀ hk']; linarith
    · rw [lt_div_iff₀ hk']; linarith
    · rw [← mul_div_assoc, le_div_iff₀ hk']; linarith
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hus, h1, h2, h3⟩ := mem_candidates.1 hu
    obtain ⟨hub, huh⟩ := mem_starts.1 hus
    have hsh : k * u < k * A.hi := Nat.mul_lt_mul_of_pos_left huh hk
    have hlo : k * A.lo ≤ k * u := Nat.mul_le_mul_left k (lo_le_of_mem hub)
    have hc : (A.refine k).center x (k * u) = k * A.center x u := by
      simp only [center, refine_stop_mul hk huh]
      push_cast
      ring
    have hm : (A.refine k).mass x (k * u) = k * A.mass x u := by
      rw [refine_mass hk hlo hsh, Nat.mul_div_cancel_left _ hk]
    rw [div_le_iff₀ hk'] at h1
    rw [lt_div_iff₀ hk'] at h2
    rw [← mul_div_assoc, le_div_iff₀ hk'] at h3
    refine ⟨⟨mem_image_of_mem _ hub, hsh⟩, ?_, ?_, ?_⟩
    · rw [hc]; linarith
    · rw [hc]; linarith
    · rw [hm]; push_cast; linarith

/-- Scaling an atom output by the refinement factor. -/
def scaleOut (k : ℕ) (o : ℕ × ℕ × P) : ℕ × ℕ × P := (k * o.1, k * o.2.1, o.2.2)

theorem scaleOut_injective (hk : 0 < k) : Function.Injective (scaleOut (P := P) k) := by
  rintro ⟨s, t, z⟩ ⟨s', t', z'⟩ h
  simp only [scaleOut, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  rw [Nat.eq_of_mul_eq_mul_left hk h1, Nat.eq_of_mul_eq_mul_left hk h2]

theorem refine_locate_mul (hk : 0 < k) {u : ℕ} (hu : u ∈ A.starts x) :
    (A.refine k).locate x (k * u) = scaleOut k (A.locate x u) := by
  obtain ⟨hub, huh⟩ := mem_starts.1 hu
  rw [refine_locate hk (Nat.mul_le_mul_left k (lo_le_of_mem hub))
    (Nat.mul_lt_mul_of_pos_left huh hk), Nat.mul_div_cancel_left _ hk]
  rfl

/-- **Scans of a refined lattice** are the original scans with scale and window
divided by the refinement factor, scaled back. -/
theorem refine_firstIn (hk : 0 < k) (R a b : ℝ) :
    (A.refine k).firstIn x R a b = (A.firstIn x (R / k) (a / k) (b / k)).map (scaleOut k) := by
  have hmono : Monotone (k * · : ℕ → ℕ) := fun _ _ h => Nat.mul_le_mul_left k h
  unfold firstIn
  by_cases h : (A.candidates x (R / k) (a / k) (b / k)).Nonempty
  · have h' : ((A.refine k).candidates x R a b).Nonempty := by
      rw [refine_candidates hk]; exact h.image _
    simp only [h, h', ↓reduceDIte, Option.map_some]
    rw [min'_congr (refine_candidates hk R a b) h' (h.image _), min'_image hmono]
    exact congrArg some (refine_locate_mul hk (candidates_subset (min'_mem _ _)))
  · have h' : ¬ ((A.refine k).candidates x R a b).Nonempty := by
      rw [refine_candidates hk, image_nonempty]; exact h
    simp only [h, h', ↓reduceDIte, Option.map_none]

/-- **Scans of a refined lattice** (last atom). -/
theorem refine_lastIn (hk : 0 < k) (R a b : ℝ) :
    (A.refine k).lastIn x R a b = (A.lastIn x (R / k) (a / k) (b / k)).map (scaleOut k) := by
  have hmono : Monotone (k * · : ℕ → ℕ) := fun _ _ h => Nat.mul_le_mul_left k h
  unfold lastIn
  by_cases h : (A.candidates x (R / k) (a / k) (b / k)).Nonempty
  · have h' : ((A.refine k).candidates x R a b).Nonempty := by
      rw [refine_candidates hk]; exact h.image _
    simp only [h, h', ↓reduceDIte, Option.map_some]
    rw [max'_congr (refine_candidates hk R a b) h' (h.image _), max'_image hmono]
    exact congrArg some (refine_locate_mul hk (candidates_subset (max'_mem _ _)))
  · have h' : ¬ ((A.refine k).candidates x R a b).Nonempty := by
      rw [refine_candidates hk, image_nonempty]; exact h
    simp only [h, h', ↓reduceDIte, Option.map_none]

end Refine

/-! ## Real points and the right-closed convention -/

/-- **Rounding a real point**: the atom `[s, t)` containing a real point `q`
of the host is the atom of the tick `⌊q⌋₊`. -/
theorem floor_mem_atom {q : ℝ} {s t : ℕ} (hs : s ∈ A.bd x) (ht : t ∈ A.bd x)
    (hsq : (s : ℝ) ≤ q) (hqt : q < t) (hno : ∀ b ∈ A.bd x, ¬ (s < b ∧ b < t)) :
    A.start x ⌊q⌋₊ = s ∧ A.stop x ⌊q⌋₊ = t :=
  start_stop_eq_of hs ht (Nat.le_floor hsq)
    ((Nat.floor_lt ((Nat.cast_nonneg s).trans hsq)).2 hqt) hno

/-- Every real point of the host lies in the atom of `⌊q⌋₊`. -/
theorem floor_spec {q : ℝ} (hq : (A.lo : ℝ) ≤ q) (hq' : q < A.hi) :
    (A.start x ⌊q⌋₊ : ℝ) ≤ q ∧ q < A.stop x ⌊q⌋₊ := by
  have h0 : 0 ≤ q := (Nat.cast_nonneg _).trans hq
  have hhi : ⌊q⌋₊ < A.hi := (Nat.floor_lt h0).2 hq'
  refine ⟨(Nat.cast_le.2 start_le_self).trans (Nat.floor_le h0), ?_⟩
  have := lt_stop (x := x) hhi
  exact (Nat.lt_floor_add_one q).trans_le (by exact_mod_cast this)

/-- **The manuscript's right-closed convention**: the atom `(s, t]` containing a
real point `q` (so `s < q ≤ t`) is the half-open atom `[s, t)` of the tick
`⌈q⌉₊ - 1`. -/
theorem rightClosed_mem_atom {q : ℝ} {s t : ℕ} (hs : s ∈ A.bd x) (ht : t ∈ A.bd x)
    (hsq : (s : ℝ) < q) (hqt : q ≤ t) (hno : ∀ b ∈ A.bd x, ¬ (s < b ∧ b < t)) :
    A.start x (⌈q⌉₊ - 1) = s ∧ A.stop x (⌈q⌉₊ - 1) = t := by
  have h1 : s < ⌈q⌉₊ := Nat.lt_ceil.2 hsq
  have h2 : ⌈q⌉₊ ≤ t := Nat.ceil_le.2 hqt
  exact start_stop_eq_of hs ht (by omega) (by omega) hno

/-- Every real point of `(lo, hi]` lies in the right-closed atom of the tick
`⌈q⌉₊ - 1`. -/
theorem rightClosed_spec {q : ℝ} (hq : (A.lo : ℝ) < q) (hq' : q ≤ A.hi) :
    (A.start x (⌈q⌉₊ - 1) : ℝ) < q ∧ q ≤ A.stop x (⌈q⌉₊ - 1) := by
  have h1 : A.lo < ⌈q⌉₊ := Nat.lt_ceil.2 hq
  have h2 : ⌈q⌉₊ ≤ A.hi := Nat.ceil_le.2 hq'
  have hhi : ⌈q⌉₊ - 1 < A.hi := by omega
  constructor
  · have : A.start x (⌈q⌉₊ - 1) < ⌈q⌉₊ := start_le_self.trans_lt (by omega)
    exact (Nat.lt_ceil.1 this)
  · have : ⌈q⌉₊ ≤ A.stop x (⌈q⌉₊ - 1) := by have := lt_stop (x := x) hhi; omega
    exact (Nat.le_ceil q).trans (by exact_mod_cast this)

/-! ## Access contracts -/

variable {I S : Type} [Fintype I] [DecidableEq S] [Fintype X] [DecidableEq P]

variable (A) in
/-- **The containing-atom interface** with coefficient `c`: for every public
host tick `p`, the endpoints and payload of the atom containing `p` have a
clean factorization on the original positions with load profile `c √d` at an
input whose atom at `p` has mass `d`. -/
def HasLocator (read : X → I → S) (c : ℝ) : Prop :=
  ∀ p, A.lo ≤ p → p < A.hi →
    HasProfile read (fun x => A.locate x p) (fun x => c * Real.sqrt (A.mass x p))

variable (A) in
/-- **The size-capped center scanner** with coefficient `κ`: for every public
scale `R > 0` and public window `[a, b)` of length at most `R`, the first and
last scans have clean factorizations of cost `κ √R`. -/
def HasScanner (read : X → I → S) (κ : ℝ) : Prop :=
  ∀ R a b : ℝ, 0 < R → b - a ≤ R →
    HasProfile read (fun x => A.firstIn x R a b) (fun _ => κ * Real.sqrt R) ∧
    HasProfile read (fun x => A.lastIn x R a b) (fun _ => κ * Real.sqrt R)

variable (A) in
/-- **The strong hidden-atom interface** (`hid:strong-interface`): the locator
with coefficient `c` and, as a separate hypothesis, the scanner with
coefficient `K · c`. -/
def HasStrongInterface (read : X → I → S) (c K : ℝ) : Prop :=
  A.HasLocator read c ∧ A.HasScanner read (K * c)

/-- **Sentinels**: outside the host the containing-atom query is the known
answer `none`, at no cost. -/
theorem HasLocator.atomAt {read : X → I → S} {c : ℝ} (h : A.HasLocator read c) (p : ℕ) :
    HasProfile read (fun x => A.atomAt x p)
      (fun x => if A.lo ≤ p ∧ p < A.hi then c * Real.sqrt (A.mass x p) else 0) := by
  classical
  by_cases hp : A.lo ≤ p ∧ p < A.hi
  · simp only [hp, and_self, ↓reduceIte]
    refine (h p hp.1 hp.2).ofKer fun x y => ?_
    simp [Partition.atomAt, hp]
  · simp only [hp, ↓reduceIte]
    refine HasProfile.const read _ fun x y => ?_
    simp [Partition.atomAt, hp]

variable [Fintype Y]

/-- **Promise restriction** keeps the locator, with the original physical
source map `read ∘ e`. -/
theorem HasLocator.comap {read : X → I → S} {c : ℝ} (h : A.HasLocator read c) (e : Y → X) :
    (A.comap e).HasLocator (fun y => read (e y)) c := by
  classical
  exact fun p h1 h2 => (h p h1 h2).comap e

/-- **Promise restriction** keeps the scanner. -/
theorem HasScanner.comap {read : X → I → S} {κ : ℝ} (h : A.HasScanner read κ) (e : Y → X) :
    (A.comap e).HasScanner (fun y => read (e y)) κ := by
  classical
  exact fun R a b hR hab => ⟨(h R a b hR hab).1.comap e, (h R a b hR hab).2.comap e⟩

/-- **Promise restriction** keeps the strong interface. -/
theorem HasStrongInterface.comap {read : X → I → S} {c K : ℝ}
    (h : A.HasStrongInterface read c K) (e : Y → X) :
    (A.comap e).HasStrongInterface (fun y => read (e y)) c K :=
  ⟨h.1.comap e, h.2.comap e⟩

/-! ## Stability of the contracts -/

section Transfer

variable {read : X → I → S}

omit [DecidableEq P] in
/-- On an empty promise every profile is attained. -/
theorem hasProfile_of_isEmpty {O : Type} [DecidableEq O] [IsEmpty X] (read : X → I → S)
    (f : X → O) (c : X → ℝ) : HasProfile read f c := by
  classical
  exact (HasProfile.const read f fun x => isEmptyElim x).mono fun x => isEmptyElim x

/-- **Whole-atom subhosts** keep the locator, with the same coefficient. -/
theorem HasLocator.restrict {c : ℝ} (h : A.HasLocator read c) {a b : ℕ} (hab : a ≤ b)
    (ha : ∀ x, a ∈ A.bd x) (hb : ∀ x, b ∈ A.bd x) :
    (A.restrict a b hab ha hb).HasLocator read c := by
  intro p hap hpb
  change a ≤ p at hap
  change p < b at hpb
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact hasProfile_of_isEmpty _ _ _
  simp only [restrict_locate hap hpb, restrict_mass hap hpb]
  exact h p ((lo_le_of_mem (ha x₀)).trans hap) (hpb.trans_le (le_hi_of_mem (hb x₀)))

/-- **Whole-atom subhosts** keep the scanner, with the same coefficient: a scan
of the subhost is a scan of the parent on a clipped window. -/
theorem HasScanner.restrict {κ : ℝ} (h : A.HasScanner read κ) {a b : ℕ} (hab : a ≤ b)
    (ha : ∀ x, a ∈ A.bd x) (hb : ∀ x, b ∈ A.bd x) :
    (A.restrict a b hab ha hb).HasScanner read κ := by
  intro R a' b' hR hlen
  simp only [restrict_firstIn, restrict_lastIn]
  exact h R _ _ hR ((sub_le_sub (min_le_left _ _) (le_max_left _ _)).trans hlen)

/-- **Whole-atom subhosts** keep the strong interface. -/
theorem HasStrongInterface.restrict {c K : ℝ} (h : A.HasStrongInterface read c K) {a b : ℕ}
    (hab : a ≤ b) (ha : ∀ x, a ∈ A.bd x) (hb : ∀ x, b ∈ A.bd x) :
    (A.restrict a b hab ha hb).HasStrongInterface read c K :=
  ⟨h.1.restrict hab ha hb, h.2.restrict hab ha hb⟩

/-- **Identity padding** keeps the locator: the known atom costs nothing. -/
theorem HasLocator.padRight {c : ℝ} (h : A.HasLocator read c) (hc : 0 ≤ c) (e : ℕ) (z : P) :
    (A.padRight e z).HasLocator read c := by
  classical
  intro p hp hp'
  change A.lo ≤ p at hp
  change p < A.hi + e at hp'
  by_cases hph : p < A.hi
  · simp only [padRight_locate hp hph, padRight_mass hp hph]
    exact h p hp hph
  · have hph := not_lt.1 hph
    simp only [padRight_locate_pad hph hp', padRight_mass_pad hph hp']
    exact (HasProfile.const read _ fun _ _ => rfl).mono fun _ =>
      mul_nonneg hc (Real.sqrt_nonneg _)

omit [Fintype X] [DecidableEq P] in
theorem firstIn_fst_lt {R a b : ℝ} {w : ℕ × ℕ × P} (h : A.firstIn x R a b = some w) :
    w.1 < A.hi := by
  obtain ⟨s, hs, rfl⟩ := firstIn_eq_some h
  have hs' := mem_starts.1 (candidates_subset hs)
  change A.start x s < A.hi
  rw [start_of_mem hs'.1]
  exact hs'.2

omit [Fintype X] [DecidableEq P] in
/-- Appending a fallback whose atom starts at `hi` keeps first scans apart. -/
theorem or_pad_iff {o₁ o₂ C : Option (ℕ × ℕ × P)} (hC : ∀ w, C = some w → w.1 = A.hi)
    (h₁ : ∀ w, o₁ = some w → w.1 < A.hi) (h₂ : ∀ w, o₂ = some w → w.1 < A.hi) :
    o₁.or C = o₂.or C ↔ o₁ = o₂ := by
  rcases o₁ with _ | w₁ <;> rcases o₂ with _ | w₂
  · simp
  · simp only [Option.none_or, Option.some_or, reduceCtorEq, iff_false]
    intro hw
    exact absurd (hC w₂ hw) (h₂ w₂ rfl).ne
  · simp only [Option.none_or, Option.some_or, reduceCtorEq, iff_false]
    intro hw
    exact absurd (hC w₁ hw.symm) (h₁ w₁ rfl).ne
  · simp

/-- **Identity padding** keeps the scanner. -/
theorem HasScanner.padRight {κ : ℝ} (h : A.HasScanner read κ) (hκ : 0 ≤ κ) {e : ℕ}
    (he : 0 < e) (z : P) : (A.padRight e z).HasScanner read κ := by
  classical
  intro R a b hR hlen
  obtain ⟨h1, h2⟩ := h R a b hR hlen
  refine ⟨?_, ?_⟩
  · simp only [padRight_firstIn he]
    refine h1.ofKer fun x y => (or_pad_iff (A := A) ?_ (fun _ => firstIn_fst_lt)
      (fun _ => firstIn_fst_lt)).symm
    intro w hw
    split_ifs at hw
    exact (Option.some.inj hw) ▸ rfl
  · simp only [padRight_lastIn he]
    by_cases hok : A.PadOK e R a b
    · simp only [hok, ↓reduceIte]
      exact (HasProfile.const read _ fun _ _ => rfl).mono fun _ =>
        mul_nonneg hκ (Real.sqrt_nonneg _)
    · simp only [hok, ↓reduceIte]
      exact h2

/-- **Identity padding** keeps the strong interface. -/
theorem HasStrongInterface.padRight {c K : ℝ} (h : A.HasStrongInterface read c K)
    (hc : 0 ≤ c) (hK : 0 ≤ K) {e : ℕ} (he : 0 < e) (z : P) :
    (A.padRight e z).HasStrongInterface read c K :=
  ⟨h.1.padRight hc e z, h.2.padRight (mul_nonneg hK hc) he z⟩

/-- **A fixed lattice refinement** keeps the locator: the refined atom is the
original one scaled, and its mass only grows. -/
theorem HasLocator.refine {c : ℝ} (h : A.HasLocator read c) (hc : 0 ≤ c) {k : ℕ} (hk : 0 < k) :
    (A.refine k).HasLocator read c := by
  classical
  intro p hp hp'
  change k * A.lo ≤ p at hp
  change p < k * A.hi at hp'
  have hlo : A.lo ≤ p / k := (Nat.le_div_iff_mul_le hk).2 (by rw [mul_comm]; exact hp)
  have hhi : p / k < A.hi := (Nat.div_lt_iff_lt_mul hk).2 (by rw [mul_comm]; exact hp')
  have heq (x : X) : (A.refine k).locate x p = scaleOut k (A.locate x (p / k)) :=
    refine_locate hk hp hp'
  refine ((h (p / k) hlo hhi).ofKer fun x y => ?_).mono fun x => ?_
  · rw [heq x, heq y]
    exact (scaleOut_injective hk).eq_iff.symm
  · rw [refine_mass hk hp hp', Nat.cast_mul]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hc
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.2 hk)

/-- **A fixed lattice refinement** keeps the scanner: a refined scan at scale
`R` is an original scan at scale `R / k`. -/
theorem HasScanner.refine {κ : ℝ} (h : A.HasScanner read κ) (hκ : 0 ≤ κ) {k : ℕ} (hk : 0 < k) :
    (A.refine k).HasScanner read κ := by
  classical
  intro R a b hR hlen
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hlen' : b / k - a / k ≤ R / k := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hlen hk'.le
  obtain ⟨h1, h2⟩ := h (R / k) (a / k) (b / k) (div_pos hR hk') hlen'
  have hsq : κ * Real.sqrt (R / k) ≤ κ * Real.sqrt R :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_self hR.le (Nat.one_le_cast.2 hk))) hκ
  refine ⟨(h1.ofKer fun x y => ?_).mono fun _ => hsq, (h2.ofKer fun x y => ?_).mono fun _ => hsq⟩
  · rw [refine_firstIn hk, refine_firstIn hk]
    exact (Option.map_injective (scaleOut_injective hk)).eq_iff.symm
  · rw [refine_lastIn hk, refine_lastIn hk]
    exact (Option.map_injective (scaleOut_injective hk)).eq_iff.symm

/-- **A fixed lattice refinement** keeps the strong interface. -/
theorem HasStrongInterface.refine {c K : ℝ} (h : A.HasStrongInterface read c K) (hc : 0 ≤ c)
    (hK : 0 ≤ K) {k : ℕ} (hk : 0 < k) : (A.refine k).HasStrongInterface read c K :=
  ⟨h.1.refine hc hk, h.2.refine (mul_nonneg hK hc) hk⟩

end Transfer

end Partition

end MonoidProduct.HiddenAtoms
