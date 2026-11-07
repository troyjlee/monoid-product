import MonoidProduct.Infix.SeparatorStructure
import MonoidProduct.Infix.SeparatorSampling
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

/-!
# Ordered marks, successor gaps, and balanced separators

Pure combinatorics for selecting one uniformly random marked pivot. Positions
are zero-based; the artificial right endpoint is `n`, so all outgoing successor
distances together are at most `n`.
-/

namespace MonoidProduct.Infix.SeparatorRanks

open scoped BigOperators

/-- Positions containing `2`. -/
def marks {n : ℕ} (x : Word n) : Finset (Fin n) := Finset.univ.filter (fun i => x i = 2)

/-- Zero-based rank of a position among the marked positions strictly before it. -/
def rank {n : ℕ} (x : Word n) (i : Fin n) : ℕ := ((marks x).filter (fun j => j < i)).card

/-- The number of marked positions is the existing two-count. -/
theorem marks_card {n : ℕ} (x : Word n) : (marks x).card = twoCount x := rfl

/-- Candidate successor: a later nonzero position or the artificial endpoint. -/
def SuccessorCandidate {n : ℕ} (x : Word n) (i : Fin n) (q : ℕ) : Prop :=
  i.val < q ∧ q ≤ n ∧ ∀ h : q < n, x ⟨q, h⟩ ≠ 0

/-- The artificial endpoint always supplies a successor candidate. -/
theorem successor_exists {n : ℕ} (x : Word n) (i : Fin n) :
    ∃ q, SuccessorCandidate x i q :=
  ⟨n, i.isLt, le_rfl, fun h => False.elim (Nat.lt_irrefl n h)⟩

/-- First later nonzero, or `n` when none exists. -/
noncomputable def successor {n : ℕ} (x : Word n) (i : Fin n) : ℕ := by
  classical
  exact Nat.find (successor_exists x i)

/-- The successor is later, bounded by the endpoint, and nonzero when physical. -/
theorem successor_spec {n : ℕ} (x : Word n) (i : Fin n) :
    SuccessorCandidate x i (successor x i) := by
  classical
  exact Nat.find_spec (successor_exists x i)

/-- The first nonzero successor is no later than any later nonzero position. -/
theorem successor_le {n : ℕ} {x : Word n} {i : Fin n} {q : ℕ}
    (hq : SuccessorCandidate x i q) : successor x i ≤ q := by
  classical
  exact Nat.find_min' (successor_exists x i) hq

/-- Every physical position strictly between pivot and successor is zero. -/
theorem zero_before_successor {n : ℕ} {x : Word n} {i q : Fin n}
    (hiq : i < q) (hqs : q.val < successor x i) : x q = 0 := by
  by_contra hq
  have hs : successor x i ≤ q.val := successor_le ⟨hiq, q.isLt.le, fun _ => hq⟩
  omega

/-- Any physical first-nonzero specification identifies the canonical successor.
This links search-window minimum outputs to the deterministic rank lemmas. -/
theorem successor_eq_of_first {n : ℕ} {x : Word n} {i k : Fin n}
    (hik : i < k) (hk : x k ≠ 0)
    (hgap : ∀ q : Fin n, i < q → q < k → x q = 0) : successor x i = k.val := by
  have hle : successor x i ≤ k.val := successor_le ⟨hik, k.isLt.le, fun _ => hk⟩
  by_contra hne
  have hlt : successor x i < k.val := lt_of_le_of_ne hle hne
  let q : Fin n := ⟨successor x i, lt_trans hlt k.isLt⟩
  have hiq : i < q := (successor_spec x i).1
  have hqk : q < k := hlt
  have hz := hgap q hiq hqk
  exact (successor_spec x i).2.2 q.isLt hz

/-- Successor distance, including the artificial endpoint convention. -/
noncomputable def distance {n : ℕ} (x : Word n) (i : Fin n) : ℕ := successor x i - i.val

/-- A later marked position bounds the successor of an earlier one. -/
theorem successor_le_mark {n : ℕ} {x : Word n} {i j : Fin n}
    (hij : i < j) (hj : x j = 2) : successor x i ≤ j.val := by
  apply successor_le
  refine ⟨hij, j.isLt.le, ?_⟩
  intro h
  change x j ≠ 0
  rw [hj]
  decide

/-- Outgoing intervals of distinct marked pivots are pairwise disjoint. -/
theorem marked_intervals_disjoint {n : ℕ} (x : Word n) :
    (↑(marks x) : Set (Fin n)).PairwiseDisjoint
      (fun i => Finset.Ioc i.val (successor x i)) := by
  intro i hi j hj hne
  apply Finset.disjoint_left.mpr
  intro q hqi hqj
  have hi2 : x i = 2 := (Finset.mem_filter.mp hi).2
  have hj2 : x j = 2 := (Finset.mem_filter.mp hj).2
  obtain ⟨hiq, hqs⟩ := Finset.mem_Ioc.mp hqi
  obtain ⟨hjq, hqt⟩ := Finset.mem_Ioc.mp hqj
  rcases lt_or_gt_of_ne hne with hij | hji
  · have := successor_le_mark hij hj2
    omega
  · have := successor_le_mark hji hi2
    omega

/-- Outgoing distances from all marked positions have total at most the word length. -/
theorem sum_distance_le {n : ℕ} (x : Word n) :
    ∑ i ∈ marks x, distance x i ≤ n := by
  have hc := Finset.card_biUnion (marked_intervals_disjoint x)
  have hsub : (marks x).biUnion (fun i => Finset.Ioc i.val (successor x i)) ⊆
      Finset.Ioc 0 n := by
    intro q hq
    obtain ⟨i, _, hqi⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hi, hs⟩ := Finset.mem_Ioc.mp hqi
    have hn := (successor_spec x i).2.1
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hle := Finset.card_le_card hsub
  rw [hc, Nat.card_Ioc] at hle
  simpa only [Nat.card_Ioc, Nat.sub_zero, distance] using hle

/-- A successor containing `2` forms an exact clean pair with the marked pivot. -/
theorem successor_pair {n : ℕ} {x : Word n} {i k : Fin n}
    (hi : x i = 2) (hk : k.val = successor x i) (hk2 : x k = 2) : IsWitness x i k := by
  have hik : i < k := by have := (successor_spec x i).1; change i.val < k.val; omega
  refine ⟨hik, hi, hk2, ?_⟩
  intro q hiq hqk
  apply zero_before_successor hiq
  change q.val < k.val at hqk
  omega

/-- At a successor `1`, the left child contains precisely the earlier marks and
its pivot, so its two-count is rank plus one. -/
theorem successor_split_left_count {n : ℕ} {x : Word n} {i k : Fin n}
    (hi : x i = 2) (hk : k.val = successor x i) (_hk1 : x k = 1) :
    twoCount (leftWord x k) = rank x i + 1 := by
  rw [twoCount_leftWord]
  have hiMem : i ∈ marks x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have hik : i < k := by have := (successor_spec x i).1; change i.val < k.val; omega
  have he : Finset.univ.filter (fun j : Fin n => j < k ∧ x j = 2) =
      insert i ((marks x).filter (fun j => j < i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, marks]
    constructor
    · rintro ⟨hjk, hj⟩
      rcases lt_trichotomy j i with hji | rfl | hij
      · exact Or.inr ⟨hj, hji⟩
      · exact Or.inl rfl
      · have hz := zero_before_successor (x := x) hij (by change j.val < k.val at hjk; omega)
        rw [hj] at hz
        contradiction
    · rintro (rfl | ⟨hj, hji⟩)
      · exact ⟨hik, hi⟩
      · exact ⟨hji.trans hik, hj⟩
  rw [he, Finset.card_insert_of_notMem]
  · rfl
  · simp

/-- At a successor `1`, the right child has all remaining marked positions. -/
theorem successor_split_right_count {n : ℕ} {x : Word n} {i k : Fin n}
    (hi : x i = 2) (hk : k.val = successor x i) (hk1 : x k = 1) :
    twoCount (rightWord x k) = twoCount x - (rank x i + 1) := by
  have hsum := twoCount_children_add hk1
  rw [successor_split_left_count hi hk hk1] at hsum
  omega

/-- The canonical increasing enumeration of the marked positions. -/
noncomputable def markAt {n : ℕ} (x : Word n) : Fin (twoCount x) ↪o Fin n :=
  (marks x).orderEmbOfFin (marks_card x)

/-- Each indexed mark really contains `2`. -/
theorem markAt_two {n : ℕ} (x : Word n) (r : Fin (twoCount x)) : x (markAt x r) = 2 :=
  (Finset.mem_filter.mp ((marks x).orderEmbOfFin_mem (marks_card x) r)).2

/-- The increasing enumeration agrees exactly with the count-based rank. -/
theorem rank_markAt {n : ℕ} (x : Word n) (r : Fin (twoCount x)) :
    rank x (markAt x r) = r.val := by
  have he : (Finset.Iio r).card = ((marks x).filter (fun i => i < markAt x r)).card := by
    apply Finset.card_bij (fun j _ => markAt x j)
    · intro j hj
      apply Finset.mem_filter.mpr
      exact ⟨(marks x).orderEmbOfFin_mem (marks_card x) j,
        (markAt x).strictMono (Finset.mem_Iio.mp hj)⟩
    · intro j hj k hk he
      exact (markAt x).injective he
    · intro i hi
      obtain ⟨him, hir⟩ := Finset.mem_filter.mp hi
      have hmem : i ∈ Finset.univ.image (markAt x) := by
        change i ∈ Finset.univ.image ((marks x).orderEmbOfFin (marks_card x))
        rw [Finset.image_orderEmbOfFin_univ (marks x) (marks_card x)]
        exact him
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨j, Finset.mem_Iio.mpr ((markAt x).lt_iff_lt.mp hir), rfl⟩
  rw [Fin.card_Iio] at he
  exact he.symm

/-- Middle-half ranks: from `floor(m/4)` through `m-floor(m/4)-1`.
This interval contains at least half of all marks, including rounding. -/
def centralRanks (m : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun r => m / 4 ≤ r.val ∧ r.val < m - m / 4)

/-- Exact cardinality of the middle-half ranks. -/
theorem centralRanks_card (m : ℕ) : (centralRanks m).card = m - 2 * (m / 4) := by
  have he : (centralRanks m).card = (Finset.Ico (m / 4) (m - m / 4)).card := by
    apply Finset.card_bij (fun r _ => r.val)
    · intro r hr
      simpa only [centralRanks, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ico] using hr
    · intro r hr s hs he
      exact Fin.ext he
    · intro r hr
      obtain ⟨hrl, hru⟩ := Finset.mem_Ico.mp hr
      refine ⟨⟨r, by omega⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrl, hru⟩
  rw [he, Nat.card_Ico]
  omega

/-- Marked positions whose rank lies in the middle half. -/
noncomputable def centralMarks {n : ℕ} (x : Word n) : Finset (Fin n) :=
  (centralRanks (twoCount x)).image (markAt x)

/-- Exact cardinality of the central marked set. -/
theorem centralMarks_card {n : ℕ} (x : Word n) :
    (centralMarks x).card = twoCount x - 2 * (twoCount x / 4) := by
  rw [centralMarks, Finset.card_image_of_injective _ (markAt x).injective, centralRanks_card]

/-- At least half of all marked positions are central, with integer rounding. -/
theorem centralMarks_half {n : ℕ} (x : Word n) :
    twoCount x ≤ 2 * (centralMarks x).card := by
  rw [centralMarks_card]
  omega

/-- Central pivots are marked and satisfy explicit rank bounds. -/
theorem centralMarks_spec {n : ℕ} {x : Word n} {i : Fin n} (hi : i ∈ centralMarks x) :
    x i = 2 ∧ twoCount x / 4 ≤ rank x i ∧ rank x i < twoCount x - twoCount x / 4 := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
  rw [rank_markAt]
  exact ⟨markAt_two x r, (Finset.mem_filter.mp hr).2⟩

/-- Every central pivot in a word with at least eight twos has a physical successor. -/
theorem central_successor_lt {n : ℕ} {x : Word n} {i : Fin n}
    (hm : 8 ≤ twoCount x) (hi : i ∈ centralMarks x) : successor x i < n := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
  have hru := (Finset.mem_filter.mp hr).2.2
  have hrnext : r.val + 1 < twoCount x := by omega
  let s : Fin (twoCount x) := ⟨r.val + 1, hrnext⟩
  have hrs : r < s := by change r.val < r.val + 1; omega
  exact lt_of_le_of_lt (successor_le_mark ((markAt x).strictMono hrs) (markAt_two x s))
    (markAt x s).isLt

/-- A central pivot whose physical successor is `1` splits both child two-counts
below `9m/10`, for `m ≥ 128`. The conclusion is stated without division. -/
theorem central_split_balanced {n : ℕ} {x : Word n} {i k : Fin n}
    (hm : 128 ≤ twoCount x) (hi : i ∈ centralMarks x)
    (hk : k.val = successor x i) (hk1 : x k = 1) :
    10 * twoCount (leftWord x k) ≤ 9 * twoCount x ∧
      10 * twoCount (rightWord x k) ≤ 9 * twoCount x := by
  obtain ⟨hi2, hlo, hhi⟩ := centralMarks_spec hi
  rw [successor_split_left_count hi2 hk hk1, successor_split_right_count hi2 hk hk1]
  omega

/-- Every central marked pivot gives either a clean pair or a balanced valid split. -/
theorem central_successor_progress {n : ℕ} {x : Word n} {i : Fin n}
    (hm : 128 ≤ twoCount x) (hi : i ∈ centralMarks x) :
    ∃ k : Fin n, k.val = successor x i ∧
      (IsWitness x i k ∨ (x k = 1 ∧
        10 * twoCount (leftWord x k) ≤ 9 * twoCount x ∧
        10 * twoCount (rightWord x k) ≤ 9 * twoCount x)) := by
  let k : Fin n := ⟨successor x i, central_successor_lt (by omega) hi⟩
  have hknz : x k ≠ 0 := (successor_spec x i).2.2 k.isLt
  have hi2 := (centralMarks_spec hi).1
  refine ⟨k, rfl, ?_⟩
  have hc : x k = 1 ∨ x k = 2 := by
    have := (x k).isLt
    have hzero : (x k).val ≠ 0 := by intro h; exact hknz (Fin.ext h)
    have hval : (x k).val = 1 ∨ (x k).val = 2 := by omega
    exact hval.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  rcases hc with hk1 | hk2
  · exact Or.inr ⟨hk1, central_split_balanced hm hi rfl hk1⟩
  · exact Or.inl (successor_pair hi2 rfl hk2)

/-- Sum of square-root successor distances, using disjointness and Cauchy--Schwarz. -/
theorem sum_sqrt_distance_le {n : ℕ} (x : Word n) :
    (∑ i ∈ marks x, Real.sqrt (distance x i : ℝ)) ≤
      Real.sqrt (twoCount x : ℝ) * Real.sqrt (n : ℝ) := by
  have hc := Real.sum_sqrt_mul_sqrt_le (marks x)
    (f := fun _ : Fin n => (1 : ℝ)) (g := fun i => (distance x i : ℝ))
    (fun _ => zero_le_one) (fun _ => Nat.cast_nonneg _)
  have hsum : (∑ i ∈ marks x, (distance x i : ℝ)) ≤ (n : ℝ) := by
    exact_mod_cast sum_distance_le x
  have hfirst : (∑ i ∈ marks x, Real.sqrt (distance x i : ℝ)) ≤
      Real.sqrt (twoCount x : ℝ) * Real.sqrt (∑ i ∈ marks x, (distance x i : ℝ)) := by
    simpa [marks_card] using hc
  exact hfirst.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) (Real.sqrt_nonneg _))

/-- Uniformly sampling a marked pivot has expected square-root successor distance
at most `sqrt(n/m)`, with no median or extra sample factor. -/
theorem uniform_sqrt_distance_le {n : ℕ} (x : Word n) (hm : 0 < twoCount x) :
    (∑ i ∈ marks x, Real.sqrt (distance x i : ℝ)) / twoCount x ≤
      Real.sqrt ((n : ℝ) / twoCount x) := by
  have hmR : (0 : ℝ) < twoCount x := by exact_mod_cast hm
  apply (div_le_iff₀ hmR).mpr
  convert sum_sqrt_distance_le x using 1
  rw [Real.sqrt_div (Nat.cast_nonneg n)]
  have hne : Real.sqrt (twoCount x : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hmR)
  field_simp
  rw [Real.sq_sqrt hmR.le]

/-- A distribution uniform on marked positions places at least half its total
return probability on central pivots. `f` is its no-return probability. -/
theorem central_mass_le {n : ℕ} (x : Word n) (p : Fin n → ℝ) (f : ℝ)
    (hm : 0 < twoCount x) (hf : f ≤ 1)
    (hunif : ∀ i, x i = 2 → (twoCount x : ℝ) * p i = 1 - f) :
    (1 - f) / 2 ≤ ∑ i ∈ centralMarks x, p i := by
  have hmass : (twoCount x : ℝ) * (∑ i ∈ centralMarks x, p i) =
      ((centralMarks x).card : ℝ) * (1 - f) := by
    rw [Finset.mul_sum]
    calc
      (∑ i ∈ centralMarks x, (twoCount x : ℝ) * p i) =
          ∑ _i ∈ centralMarks x, (1 - f) :=
        Finset.sum_congr rfl fun i hi => hunif i (centralMarks_spec hi).1
      _ = _ := by simp; ring
  have hhalf : (twoCount x : ℝ) ≤ 2 * ((centralMarks x).card : ℝ) := by
    exact_mod_cast centralMarks_half x
  have hprod := mul_le_mul_of_nonneg_right hhalf (sub_nonneg.mpr hf)
  have hmR : (0 : ℝ) < twoCount x := by exact_mod_cast hm
  nlinarith

end MonoidProduct.Infix.SeparatorRanks
