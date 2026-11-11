import MonoidProduct.Tropical.PaidBlockLocatorRound
import MonoidProduct.Tropical.DyadicPhysical

set_option linter.style.header false

/-!
# Actual neighboring original hulls from the paid round

The two interior answers of the paid midpoint round are consecutive in the
entire intrinsic original-tree family, not merely consecutive among eligible
short hulls. An omitted hull lies fully between the returned disjoint hulls,
so it passes the public length cap and contradicts nearestness. The final
bridge identifies the exact consecutive indices in the constructed physical
family; its enumeration is used only in this correctness statement, never
by the executable round.
-/

namespace MonoidProduct.DyadicNode.PaidBlockLocator

open MidpointHullSearch WindowHullSearch

variable {L : ℕ}

/-- Strict midpoint order of intrinsic minimal hulls implies separation of
their full original physical intervals. -/
theorem separated_of_midpoint_lt {S : DyadicNode L → Prop} {u v : DyadicNode L}
    (hu : Minimal S u) (hv : Minimal S v) (hm : midpoint2 u < midpoint2 v) :
    u.hi ≤ v.lo := by
  have hne : u ≠ v := by intro he; subst v; omega
  have hlo : u.lo ≤ v.lo := by
    by_contra hn
    have hs := hi_le_lo_of_disjoint_of_lo_le (hv.disjoint hu hne.symm) (by omega)
    have hp := v.lo_lt_hi
    have hp' := u.lo_lt_hi
    dsimp [midpoint2] at hm
    omega
  exact hi_le_lo_of_disjoint_of_lo_le (hu.disjoint hv hne) hlo

/-- Two canonical opposite-side unknown hull answers cannot omit an intrinsic
minimal hull, even one initially suspected to exceed the cap. -/
theorem unknown_extremes_no_omitted {S : DyadicNode L → Prop}
    {q u v : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    {a c b : ℕ} (_hac : a ≤ c) (_hcb : c ≤ b)
    (hu : UnknownExtreme true S a c (4 * (b - a)) q u)
    (hv : UnknownExtreme false S c b (4 * (b - a)) q v) :
    ¬ ∃ w, Minimal S w ∧ midpoint2 u < midpoint2 w ∧ midpoint2 w < midpoint2 v := by
  rintro ⟨w, hw, huw, hwv⟩
  have huwsep := separated_of_midpoint_lt hu.1.1.1 hw huw
  have hwvsep := separated_of_midpoint_lt hw hv.1.1.1 hwv
  have hulen := u.lo_lt_hi
  have hvlen := v.lo_lt_hi
  have hwlen : w.hi = w.lo + 2 ^ w.height := by simp [hi, lo, Nat.add_mul]
  have hufit := hu.1.1.2
  have hvfit := hv.1.1.2
  have hspan : 2 ^ w.height ≤ b - a := by
    dsimp [Fits, midpoint2] at hufit hvfit
    omega
  have hwq : w ≠ q := by
    intro he
    subst w
    have hs := hi_le_knownLast_lo hq hv.1.1.1 hv.1.2
    dsimp [midpoint2] at hwv
    have := q.lo_lt_hi
    omega
  by_cases hside : midpoint2 w ≤ 2 * c
  · have hel : Eligible S a c (4 * (b - a)) w := by
      refine ⟨hw, ?_⟩
      dsimp [Fits] at hufit ⊢
      omega
    have hk := hu.2 w hel hwq
    have hmu := midpoint2_le_length u
    have hmw := midpoint2_le_length w
    simp only [key, ite_true] at hk
    omega
  · have her : Eligible S c b (4 * (b - a)) w := by
      refine ⟨hw, ?_⟩
      dsimp [Fits] at hvfit ⊢
      omega
    have hk := hv.2 w her hwq
    simp only [key, Bool.false_eq_true, ite_false] at hk
    omega

/-- Successful interior outputs of the actual paid program are consecutive
in the full intrinsic family, with no freely supplied list of delimiters. -/
theorem round_hulls_no_omitted {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b)
    {u v : DyadicNode L}
    (hu : (NodeProgram.run test (round L a c b q.lo)).1.1 = some (.hull u))
    (hv : (NodeProgram.run test (round L a c b q.lo)).1.2 = some (.hull v)) :
    Minimal S u ∧ Minimal S v ∧ u.hi ≤ v.lo ∧
      midpoint2 u < 2 * (c + 1) ∧ 2 * (c + 1) ≤ midpoint2 v ∧
      ¬ ∃ w, Minimal S w ∧ midpoint2 u < midpoint2 w ∧ midpoint2 w < midpoint2 v := by
  have hl := (left_hull_iff test hexact hmono hleaf hq a c b hac hcb u).mp hu
  have hr := (right_hull_iff test hexact hmono hleaf hq a c b hac hcb v).mp hv
  have hlf := hl.1.1.2
  have hrf := hr.1.1.2
  have hsep : midpoint2 u < midpoint2 v := by dsimp [Fits] at hlf hrf; omega
  refine ⟨hl.1.1.1, hr.1.1.1, separated_of_midpoint_lt hl.1.1.1 hr.1.1.1 hsep,
    ?_, ?_, unknown_extremes_no_omitted hq hac hcb hl hr⟩
  · exact (integer_pivot_ownership hleaf hl.1.1.1 c).1.mp hlf.2.1
  · exact (integer_pivot_ownership hleaf hr.1.1.1 c).2.mp hrf.1

/-- Strict index order in the actual physical enumeration gives strict
midpoint order, a fact derived from full-interval separation. -/
theorem physicalHull_midpoint_strict (S : DyadicNode L → Prop)
    (h : 0 < hullCount S) {i j : ℕ} (hij : i < j) (hj : j < hullCount S) :
    midpoint2 (physicalHull S h i) < midpoint2 (physicalHull S h j) := by
  have hi : i < hullCount S := by omega
  have hs := orderedHulls_separated S (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) hij
  rw [← physicalHull_eq S h hi, ← physicalHull_eq S h hj] at hs
  have hp := (physicalHull S h i).lo_lt_hi
  have hp' := (physicalHull S h j).lo_lt_hi
  dsimp [midpoint2]
  omega

/-- The actual paid interior round returns two consecutive physical source
labels. The indices exist only in the theorem: neither they nor `hullCount`
are inputs to the program. -/
theorem round_hulls_physical_neighbors {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    (h : 0 < hullCount S) {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b)
    {u v : DyadicNode L}
    (hu : (NodeProgram.run test (round L a c b q.lo)).1.1 = some (.hull u))
    (hv : (NodeProgram.run test (round L a c b q.lo)).1.2 = some (.hull v)) :
    ∃ i : ℕ, i + 1 < hullCount S ∧ physicalHull S h i = u ∧
      physicalHull S h (i + 1) = v := by
  obtain ⟨hum, hvm, hsep, hleft, hright, hno⟩ :=
    round_hulls_no_omitted test hexact hmono hleaf hq hac hcb hu hv
  obtain ⟨i, hi, _⟩ := (physicalHull_exact S h u).mp hum
  obtain ⟨j, hj, _⟩ := (physicalHull_exact S h v).mp hvm
  have hij : i.val < j.val := by
    by_contra hn
    by_cases he : i.val = j.val
    · have heq : u = v := hi.symm.trans ((congrArg (physicalHull S h) he).trans hj)
      rw [heq] at hleft
      omega
    · have hm := physicalHull_midpoint_strict S h (by omega : j.val < i.val) i.isLt
      rw [hi, hj] at hm
      omega
  have heq : j.val = i.val + 1 := by
    by_contra hn
    have hmid : i.val + 1 < j.val := by omega
    have hvalid : i.val + 1 < hullCount S := lt_trans hmid j.isLt
    have hl := physicalHull_midpoint_strict S h (Nat.lt_succ_self i.val) hvalid
    have hr := physicalHull_midpoint_strict S h hmid j.isLt
    rw [hi] at hl
    rw [hj] at hr
    exact hno ⟨physicalHull S h (i.val + 1), physicalHull_minimal S h _, hl, hr⟩
  exact ⟨i.val, by have := j.isLt; omega, hi, by simpa [heq] using hj⟩

/-- The retained rightmost node agrees with the final original physical
source label, rather than an independently chosen clipping point. -/
theorem knownLast_eq_physical_last {S : DyadicNode L → Prop}
    (h : 0 < hullCount S) {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q) :
    q = physicalHull S h (hullCount S - 1) := by
  apply hq.unique
  refine ⟨physicalHull_minimal S h _, ?_, ?_⟩
  · exact (positions_subset_window_iff _ _ _).mpr
      ⟨Nat.zero_le _, (physicalHull S h _).hi_le_length⟩
  · intro u hu _
    rcases physicalHull_last S h hu with he | hs
    · rw [he]
    · exact hs.trans (physicalHull S h _).lo_lt_hi.le

/-- The interior answers identify the true logical containing block on the
original physical source map, including ownership of a pivot exactly equal
to the right midpoint. Sentinel-containing blocks are not claimed here. -/
theorem round_hulls_containing_block {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    (h : 0 < hullCount S) {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b)
    {u v : DyadicNode L}
    (hu : (NodeProgram.run test (round L a c b q.lo)).1.1 = some (.hull u))
    (hv : (NodeProgram.run test (round L a c b q.lo)).1.2 = some (.hull v)) :
    ∃ i : ℕ, i + 1 < hullCount S - 1 ∧ physicalHull S h i = u ∧
      physicalHull S h (i + 1) = v ∧
      (c + 1 : ℝ) ∈ (physicalFamily S h).logicalBlock (i + 1) := by
  obtain ⟨i, hi, hiu, hiv⟩ :=
    round_hulls_physical_neighbors test hexact hmono hleaf hq h hac hcb hu hv
  have hr := (right_hull_iff test hexact hmono hleaf hq a c b hac hcb v).mp hv
  have hi' : i + 1 < hullCount S - 1 := by
    have hne : i + 1 ≠ hullCount S - 1 := by
      intro he
      apply hr.1.2
      rw [← hiv, he, ← knownLast_eq_physical_last h hq]
    omega
  have hh := round_hulls_no_omitted test hexact hmono hleaf hq hac hcb hu hv
  refine ⟨i, hi', hiu, hiv, ?_⟩
  change (physicalFamily S h).logicalCut (i + 1) < (c + 1 : ℝ) ∧
    (c + 1 : ℝ) ≤ (physicalFamily S h).logicalCut (i + 1 + 1)
  rw [(physicalFamily S h).logicalCut_succ (by omega),
    (physicalFamily S h).logicalCut_succ hi']
  change ((physicalHull S h i).lo + (physicalHull S h i).hi : ℝ) / 2 < (c + 1 : ℝ) ∧
    (c + 1 : ℝ) ≤ ((physicalHull S h (i + 1)).lo + (physicalHull S h (i + 1)).hi : ℝ) / 2
  rw [hiu, hiv]
  have hl : (u.lo : ℝ) + u.hi < 2 * (c + 1 : ℝ) := by
    exact_mod_cast hh.2.2.2.1
  have hr' : 2 * (c + 1 : ℝ) ≤ (v.lo : ℝ) + v.hi := by
    exact_mod_cast hh.2.2.2.2.1
  constructor <;> linarith

end MonoidProduct.DyadicNode.PaidBlockLocator
