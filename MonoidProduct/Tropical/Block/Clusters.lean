import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Intervals

set_option linter.style.header false

/-!
# Clusters of selected positions

The combinatorics behind `alg:cluster-shift` and `alg:strict-shift` of
`square-root-products-and-optimization.tex`.  Selected positions
`c 0 < c 1 < ⋯ < c (u-1)` (`IsSel u c`) fall into *clusters*: maximal runs of
consecutive positions.  With the shifted index `shift c q = c q - q`:

* the shift is monotone, and two consecutive selections are adjacent
  (`c (q+1) = c q + 1`) exactly when their shifts agree;
* so the clusters are the level sets of the shift (`fiber u c r`), numbered by
  their shifted value `cval u c r` in increasing order;
* cluster `r` is the interval `[cstart u c r, cstart u c r + clen u c r)` of
  selection indices (`mem_fiber_iff`), its positions are
  `cval u c r + q` (`eq_cval_add`), and the cluster starts are the prefix sums
  of the cluster lengths (`cstart_eq_sum`, `sum_clen`);
* consecutive clusters are separated by at least one unselected position
  (`add_two_le_cstart_succ`).

`sum_range_sum` regroups a sum over `[0, ∑ ℓ_r)` by consecutive blocks.
-/

namespace MonoidProduct.BlockTriangular.Clusters

open Finset

/-- A downward-closed finite set of naturals is an initial segment. -/
lemma eq_range_card {S : Finset ℕ} (hS : ∀ q ∈ S, ∀ q' < q, q' ∈ S) : S = range S.card := by
  ext q
  rw [mem_range]
  constructor
  · intro hq
    have hsub : range (q + 1) ⊆ S := fun q' hq' => by
      rw [mem_range] at hq'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq' with h | rfl
      · exact hS q hq q' h
      · exact hq
    simpa using card_le_card hsub
  · intro hq
    by_contra hqS
    have hsub : S ⊆ range q := fun q' hq' => by
      rw [mem_range]
      by_contra h
      rcases (not_lt.1 h).lt_or_eq with h | rfl
      · exact hqS (hS q' hq' q h)
      · exact hqS hq'
    have := card_le_card hsub
    simp only [card_range] at this
    omega

/-- **Regrouping by consecutive blocks**: a sum over `[0, ℓ₀ + ⋯ + ℓ_{n-1})` is
the sum over the blocks `r < n` of the sums over their `ℓ_r` positions. -/
lemma sum_range_sum {M : Type*} [AddCommMonoid M] (len : ℕ → ℕ) (F : ℕ → M) :
    ∀ n : ℕ, ∑ q ∈ range (∑ r ∈ range n, len r), F q
      = ∑ r ∈ range n, ∑ e ∈ range (len r), F ((∑ r' ∈ range r, len r') + e)
  | 0 => by simp
  | n + 1 => by
      rw [sum_range_succ len, sum_range_add, sum_range_sum len F n, sum_range_succ]

variable {u : ℕ} {c : ℕ → ℕ}

/-- `c` is strictly increasing on `[0, u)`: the positions of `u` selections. -/
def IsSel (u : ℕ) (c : ℕ → ℕ) : Prop := ∀ q, q + 1 < u → c q < c (q + 1)

lemma IsSel.add_le (hc : IsSel u c) {q q' : ℕ} (h : q ≤ q') (hq' : q' < u) :
    c q + (q' - q) ≤ c q' := by
  induction q' with
  | zero =>
      have : q = 0 := by omega
      subst this
      simp
  | succ n ih =>
      rcases Nat.lt_or_ge n q with hn | hn
      · have : q = n + 1 := by omega
        subst this
        simp
      · have h1 := ih hn (by omega)
        have h2 := hc n (by omega)
        omega

lemma IsSel.lt (hc : IsSel u c) {q q' : ℕ} (h : q < q') (hq' : q' < u) : c q < c q' := by
  have := hc.add_le h.le hq'
  omega

lemma IsSel.le_self (hc : IsSel u c) {q : ℕ} (hq : q < u) : q ≤ c q := by
  have := hc.add_le (Nat.zero_le q) hq
  omega

/-- **The shifted index** `c q - q` (truncation never happens: `q ≤ c q`). -/
def shift (c : ℕ → ℕ) (q : ℕ) : ℕ := c q - q

lemma IsSel.eq_shift_add (hc : IsSel u c) {q : ℕ} (hq : q < u) : c q = shift c q + q := by
  have := hc.le_self hq
  unfold shift
  omega

lemma IsSel.shift_mono (hc : IsSel u c) {q q' : ℕ} (h : q ≤ q') (hq' : q' < u) :
    shift c q ≤ shift c q' := by
  have h1 := hc.add_le h hq'
  have h2 := hc.le_self (lt_of_le_of_lt h hq')
  unfold shift
  omega

/-- The distinct shifted values. -/
def vals (u : ℕ) (c : ℕ → ℕ) : Finset ℕ := (range u).image (shift c)

/-- The number of clusters. -/
def ncl (u : ℕ) (c : ℕ → ℕ) : ℕ := (vals u c).card

/-- The shifted value of cluster `r`, clusters numbered in increasing order. -/
def cval (u : ℕ) (c : ℕ → ℕ) (r : ℕ) : ℕ :=
  if h : r < ncl u c then (vals u c).orderEmbOfFin rfl ⟨r, h⟩ else 0

/-- The selection indices of cluster `r`. -/
def fiber (u : ℕ) (c : ℕ → ℕ) (r : ℕ) : Finset ℕ :=
  (range u).filter fun q => shift c q = cval u c r

/-- The selection indices of the clusters before cluster `r`. -/
def below (u : ℕ) (c : ℕ → ℕ) (r : ℕ) : Finset ℕ :=
  (range u).filter fun q => shift c q < cval u c r

/-- The length of cluster `r`. -/
def clen (u : ℕ) (c : ℕ → ℕ) (r : ℕ) : ℕ := (fiber u c r).card

/-- The index of the first selection of cluster `r`. -/
def cstart (u : ℕ) (c : ℕ → ℕ) (r : ℕ) : ℕ := (below u c r).card

lemma cval_mem {r : ℕ} (hr : r < ncl u c) : cval u c r ∈ vals u c := by
  rw [cval, dite_eq_left hr]
  exact orderEmbOfFin_mem _ _ _

lemma cval_lt_cval {r r' : ℕ} (h : r < r') (hr' : r' < ncl u c) : cval u c r < cval u c r' := by
  rw [cval, cval, dite_eq_left (lt_trans h hr'), dite_eq_left hr']
  exact ((vals u c).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 h)

lemma exists_cval {v : ℕ} (hv : v ∈ vals u c) : ∃ r < ncl u c, cval u c r = v := by
  have hv' : v ∈ Set.range ((vals u c).orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]
    exact hv
  obtain ⟨⟨r, hr⟩, hrv⟩ := hv'
  exact ⟨r, hr, by rw [cval, dite_eq_left (show r < ncl u c from hr)]; exact hrv⟩

lemma shift_mem_vals {q : ℕ} (hq : q < u) : shift c q ∈ vals u c :=
  mem_image.2 ⟨q, mem_range.2 hq, rfl⟩

/-- Every selection lies in some cluster. -/
lemma exists_mem_fiber {q : ℕ} (hq : q < u) : ∃ r < ncl u c, q ∈ fiber u c r := by
  obtain ⟨r, hr, hrv⟩ := exists_cval (shift_mem_vals (c := c) hq)
  exact ⟨r, hr, mem_filter.2 ⟨mem_range.2 hq, hrv.symm⟩⟩

lemma ncl_le : ncl u c ≤ u := by
  unfold ncl vals
  exact card_image_le.trans (card_range u).le

lemma ncl_pos (hu : 0 < u) : 0 < ncl u c :=
  card_pos.2 ⟨_, shift_mem_vals (c := c) hu⟩

lemma cstart_zero : cstart u c 0 = 0 := by
  rw [cstart, card_eq_zero, eq_empty_iff_forall_notMem]
  intro q hq
  rw [below, mem_filter, mem_range] at hq
  obtain ⟨r, hr, hrv⟩ := exists_cval (shift_mem_vals (c := c) hq.1)
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · omega
  · have := cval_lt_cval hr0 hr
    omega

section Sel

variable (hc : IsSel u c)
include hc

lemma below_eq_range (r : ℕ) : below u c r = range (cstart u c r) := by
  refine eq_range_card fun q hq q' hq' => ?_
  rw [below, mem_filter, mem_range] at hq ⊢
  exact ⟨by omega, lt_of_le_of_lt (hc.shift_mono hq'.le hq.1) hq.2⟩

/-- The selections up to and including cluster `r`. -/
lemma upto_eq_range (r : ℕ) :
    (range u).filter (fun q => shift c q ≤ cval u c r) = range (cstart u c r + clen u c r) := by
  have hdisj : Disjoint (below u c r) (fiber u c r) := by
    rw [disjoint_left]
    intro q h1 h2
    rw [below, mem_filter] at h1
    rw [fiber, mem_filter] at h2
    omega
  have hunion : (range u).filter (fun q => shift c q ≤ cval u c r) = below u c r ∪ fiber u c r := by
    ext q
    simp only [below, fiber, mem_filter, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h2.lt_or_eq with h | h
      exacts [Or.inl ⟨h1, h⟩, Or.inr ⟨h1, h⟩]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      exacts [⟨h1, h2.le⟩, ⟨h1, h2.le⟩]
  have hdown := eq_range_card (S := (range u).filter (fun q => shift c q ≤ cval u c r))
    fun q hq q' hq' => by
      rw [mem_filter, mem_range] at hq ⊢
      exact ⟨by omega, le_trans (hc.shift_mono hq'.le hq.1) hq.2⟩
  rw [hdown, hunion, card_union_of_disjoint hdisj]
  rfl

/-- **A cluster is an interval of selection indices.** -/
lemma mem_fiber_iff {r q : ℕ} :
    q ∈ fiber u c r ↔ cstart u c r ≤ q ∧ q < cstart u c r + clen u c r := by
  have h1 := below_eq_range hc r
  have h2 := upto_eq_range hc r
  constructor
  · intro hq
    have hq' := hq
    rw [fiber, mem_filter] at hq'
    refine ⟨?_, ?_⟩
    · by_contra h
      have : q ∈ below u c r := by rw [h1, mem_range]; omega
      rw [below, mem_filter] at this
      omega
    · have : q ∈ (range u).filter (fun q => shift c q ≤ cval u c r) :=
        mem_filter.2 ⟨hq'.1, hq'.2.le⟩
      rw [h2, mem_range] at this
      exact this
  · rintro ⟨hlo, hhi⟩
    have hle : q ∈ (range u).filter (fun q => shift c q ≤ cval u c r) := by
      rw [h2, mem_range]; exact hhi
    have hnb : q ∉ below u c r := by rw [h1, mem_range]; omega
    rw [mem_filter] at hle
    rw [below, mem_filter, not_and] at hnb
    exact mem_filter.2 ⟨hle.1, le_antisymm hle.2 (not_lt.1 (hnb hle.1))⟩

lemma cstart_add_clen_le (r : ℕ) : cstart u c r + clen u c r ≤ u := by
  have h := upto_eq_range hc r
  have := card_le_card (filter_subset (fun q => shift c q ≤ cval u c r) (range u))
  rw [h, card_range, card_range] at this
  exact this

/-- **Positions inside a cluster**: `c q = cval r + q`. -/
lemma eq_cval_add {r q : ℕ} (hq : q ∈ fiber u c r) : c q = cval u c r + q := by
  rw [fiber, mem_filter, mem_range] at hq
  rw [hc.eq_shift_add hq.1, hq.2]

lemma cstart_succ {r : ℕ} (hr : r + 1 < ncl u c) :
    cstart u c (r + 1) = cstart u c r + clen u c r := by
  rw [← card_range (cstart u c r + clen u c r), ← upto_eq_range hc r, cstart, below]
  congr 1
  ext q
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hq, hlt⟩
    refine ⟨hq, ?_⟩
    obtain ⟨r', hr', hrv⟩ := exists_cval (shift_mem_vals (c := c) hq)
    rw [← hrv] at hlt ⊢
    by_contra h
    have h1 : r < r' := by
      by_contra h'
      rcases (not_lt.1 h').lt_or_eq with h'' | rfl
      · exact h (cval_lt_cval h'' (by omega)).le
      · exact h le_rfl
    rcases Nat.lt_or_ge r' (r + 1) with h2 | h2
    · omega
    · rcases h2.lt_or_eq with h3 | rfl
      · have := cval_lt_cval h3 hr'
        omega
      · omega
  · rintro ⟨hq, hle⟩
    exact ⟨hq, lt_of_le_of_lt hle (cval_lt_cval ((by omega : r < r + 1)) hr)⟩

lemma cstart_last (hu : 0 < u) :
    cstart u c (ncl u c - 1) + clen u c (ncl u c - 1) = u := by
  have hpos := ncl_pos (c := c) hu
  rw [← card_range (cstart u c _ + clen u c _), ← upto_eq_range hc]
  have : (range u).filter (fun q => shift c q ≤ cval u c (ncl u c - 1)) = range u := by
    refine filter_true_of_mem fun q hq => ?_
    obtain ⟨r, hr, hrv⟩ := exists_cval (shift_mem_vals (c := c) (mem_range.1 hq))
    rw [← hrv]
    rcases Nat.lt_or_ge r (ncl u c - 1) with h | h
    · exact (cval_lt_cval h (by omega)).le
    · have : r = ncl u c - 1 := by omega
      rw [this]
  rw [this, card_range]

omit hc in
lemma clen_pos {r : ℕ} (hr : r < ncl u c) : 0 < clen u c r := by
  obtain ⟨q, hq, hqv⟩ := mem_image.1 (cval_mem hr)
  exact card_pos.2 ⟨q, mem_filter.2 ⟨hq, hqv⟩⟩

/-- The cluster starts are the prefix sums of the cluster lengths. -/
lemma cstart_eq_sum (hu : 0 < u) :
    ∀ r, r < ncl u c → cstart u c r = ∑ r' ∈ range r, clen u c r'
  | 0, _ => by rw [cstart_zero, sum_range_zero]
  | r + 1, hr => by
      rw [cstart_succ hc hr, cstart_eq_sum hu r (by omega), sum_range_succ]

/-- The cluster lengths add up to the number of selections. -/
lemma sum_clen (hu : 0 < u) : ∑ r ∈ range (ncl u c), clen u c r = u := by
  have hpos := ncl_pos (c := c) hu
  obtain ⟨n, hn⟩ : ∃ n, ncl u c = n + 1 := ⟨ncl u c - 1, by omega⟩
  rw [hn, sum_range_succ, ← cstart_eq_sum hc hu n (by omega)]
  have := cstart_last hc hu
  rw [hn, Nat.add_sub_cancel] at this
  exact this

/-- The last selection of cluster `r` and the first of cluster `r + 1`. -/
lemma mem_fiber_last {r : ℕ} (hr : r < ncl u c) :
    cstart u c r + clen u c r - 1 ∈ fiber u c r := by
  have := clen_pos (u := u) (c := c) hr
  rw [mem_fiber_iff hc]
  omega

lemma mem_fiber_first {r : ℕ} (hr : r < ncl u c) : cstart u c r ∈ fiber u c r := by
  have := clen_pos (u := u) (c := c) hr
  rw [mem_fiber_iff hc]
  omega

/-- **Consecutive clusters are separated**: at least one unselected position
lies between the last selection of cluster `r` and the first of cluster
`r + 1`. -/
lemma add_two_le_cstart_succ {r : ℕ} (hr : r + 1 < ncl u c) :
    c (cstart u c r + clen u c r - 1) + 2 ≤ c (cstart u c (r + 1)) := by
  have h1 := eq_cval_add hc (mem_fiber_last hc (r := r) (by omega))
  have h2 := eq_cval_add hc (mem_fiber_first hc hr)
  have h3 := cval_lt_cval (c := c) ((by omega : r < r + 1)) hr
  have h4 := cstart_succ hc hr
  have h5 := clen_pos (u := u) (c := c) (r := r) (by omega)
  omega

/-- Inside a cluster, consecutive selections are adjacent positions. -/
lemma succ_eq_of_mem_fiber {r q : ℕ} (hq : q ∈ fiber u c r) (hq' : q + 1 ∈ fiber u c r) :
    c (q + 1) = c q + 1 := by
  rw [eq_cval_add hc hq, eq_cval_add hc hq']
  omega

end Sel

end MonoidProduct.BlockTriangular.Clusters
