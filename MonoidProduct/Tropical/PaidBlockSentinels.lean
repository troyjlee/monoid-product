import MonoidProduct.Tropical.PaidBlockLocatorCorrect

set_option linter.style.header false

/-! # Sentinel-complete physical labels for the paid locator

All indices below occur only in correctness statements. The executable paid
round still queries the original tree and never enumerates the hull family.
-/
namespace MonoidProduct.DyadicNode.PaidBlockLocator
open MidpointHullSearch WindowHullSearch
variable {L : ℕ}

/-- Exact original label of a logical cut, including the two sentinels.
The known final hull is deliberately not a logical delimiter. -/
noncomputable def physicalBoundary (S : DyadicNode L → Prop)
    (h : 0 < hullCount S) : ℕ → Boundary L
  | 0 => .left
  | j + 1 => if j < hullCount S - 1 then .hull (physicalHull S h j) else .right

/-- Doubled coordinates of the original labels equal the actual logical cuts. -/
theorem physicalBoundary_coordinate (S : DyadicNode L → Prop)
    (h : 0 < hullCount S) {j : ℕ} (hj : j ≤ hullCount S) :
    ((physicalBoundary S h j).coordinate : ℝ) = 2 * (physicalFamily S h).logicalCut j := by
  cases j with
  | zero => simp [physicalBoundary, Boundary.coordinate]
  | succ j =>
    by_cases hn : j < hullCount S - 1
    · rw [physicalBoundary, ite_eq_left hn, (physicalFamily S h).logicalCut_succ hn]
      simp [Boundary.coordinate, midpoint2,
        Tropical.PhysicalBlocks.HullFamily.midpoint, physicalFamily]
      ring
    · have he : j = hullCount S - 1 := by omega
      subst j
      rw [physicalBoundary, ite_eq_right (lt_irrefl _), (physicalFamily S h).logicalCut_last]
      simp [Boundary.coordinate]

/-- A minimal original hull other than the retained last one has a unique
unknown physical index, hence an exact logical boundary label. -/
theorem unknown_physical_index {S : DyadicNode L → Prop}
    (h : 0 < hullCount S) {q u : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    (hu : Minimal S u) (hne : u ≠ q) :
    ∃ j < hullCount S - 1, physicalHull S h j = u := by
  obtain ⟨j, hj, _⟩ := (physicalHull_exact S h u).mp hu
  refine ⟨j.val, ?_, hj⟩
  have hn : j.val ≠ hullCount S - 1 := by
    intro he
    apply hne
    rw [← hj, he, ← knownLast_eq_physical_last h hq]
  have := j.isLt
  omega

/-- Every unknown physical hull is distinct from the retained last hull. -/
theorem physicalHull_ne_knownLast {S : DyadicNode L → Prop}
    (h : 0 < hullCount S) {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    {j : ℕ} (hj : j < hullCount S - 1) : physicalHull S h j ≠ q := by
  rw [knownLast_eq_physical_last h hq]
  intro he
  have hm := physicalHull_midpoint_strict S h hj (by omega : hullCount S - 1 < hullCount S)
  rw [he] at hm
  exact (lt_irrefl _) hm

/-- Real midpoint coordinates of the unknown original physical hulls. -/
theorem physicalHull_midpoint_cast (S : DyadicNode L → Prop)
    (h : 0 < hullCount S) {j : ℕ} (hj : j < hullCount S - 1) :
    (midpoint2 (physicalHull S h j) : ℝ) = 2 * (physicalFamily S h).logicalCut (j + 1) := by
  simpa [physicalBoundary, hj, Boundary.coordinate] using
    physicalBoundary_coordinate S h (j := j + 1) (by omega)

/-- Every successful left answer has its exact physical cut index and is
nearest among all cap-eligible unknown hulls on the left. -/
theorem left_success_index {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    (h : 0 < hullCount S) {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b)
    {x : Boundary L} (hx : (NodeProgram.run test (round L a c b q.lo)).1.1 = some x) :
    ∃ i ≤ hullCount S - 1, physicalBoundary S h i = x ∧
      (a : ℝ) ≤ (physicalFamily S h).logicalCut i ∧
      (physicalFamily S h).logicalCut i < (c + 1 : ℝ) ∧
      ∀ j < hullCount S - 1,
        Eligible S a c (4 * (b - a)) (physicalHull S h j) →
        (physicalFamily S h).logicalCut (j + 1) ≤ (physicalFamily S h).logicalCut i := by
  cases x with
  | right =>
    rw [run_round] at hx
    change leftResult a _ = some .right at hx
    cases hs : search true test a (min c q.lo) (4 * (b - a)) <;>
      simp [leftResult, hs] at hx
  | left =>
    obtain ⟨ha, hn⟩ := (left_sentinel_iff test hexact hmono hleaf hq a c b hac hcb).mp hx
    refine ⟨0, Nat.zero_le _, rfl, ?_, ?_, ?_⟩
    · simp [ha]
    · simp only [Tropical.PhysicalBlocks.HullFamily.logicalCut_zero]; positivity
    · intro j hj he
      exact False.elim (hn ⟨_, he, physicalHull_ne_knownLast h hq hj⟩)
  | hull u =>
    have hu := (left_hull_iff test hexact hmono hleaf hq a c b hac hcb u).mp hx
    obtain ⟨i, hi, he⟩ := unknown_physical_index h hq hu.1.1.1 hu.1.2
    have hm := physicalHull_midpoint_cast S h hi
    rw [he] at hm
    have hf := hu.1.1.2
    have hlt := (integer_pivot_ownership hleaf hu.1.1.1 c).1.mp hf.2.1
    have hlo : (2 * a : ℕ) < midpoint2 u := hf.1
    have hlo' : 2 * (a : ℝ) < (midpoint2 u : ℝ) := by exact_mod_cast hlo
    have hlt' : (midpoint2 u : ℝ) < 2 * (c + 1 : ℝ) := by exact_mod_cast hlt
    refine ⟨i + 1, by omega, by simp [physicalBoundary, hi, he], by linarith,
      by linarith, ?_⟩
    intro j hj hjfit
    have hk := hu.2 _ hjfit (physicalHull_ne_knownLast h hq hj)
    have hmu := midpoint2_le_length u
    have hmj := midpoint2_le_length (physicalHull S h j)
    simp only [key, ite_true] at hk
    have hn : midpoint2 (physicalHull S h j) ≤ midpoint2 u := by omega
    have hn' : (midpoint2 (physicalHull S h j) : ℝ) ≤ (midpoint2 u : ℝ) := by
      exact_mod_cast hn
    rw [physicalHull_midpoint_cast S h hj, hm] at hn'
    linarith

/-- Every successful right answer has its exact physical cut index and is
nearest among all cap-eligible unknown hulls on the right. The pivot must
lie in the original word, which is necessary for right-sentinel ownership. -/
theorem right_success_index {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    (h : 0 < hullCount S) {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b)
    (hc : c < 2 ^ L)
    {x : Boundary L} (hx : (NodeProgram.run test (round L a c b q.lo)).1.2 = some x) :
    ∃ i ≤ hullCount S, physicalBoundary S h i = x ∧
      (physicalFamily S h).logicalCut i ≤ (b : ℝ) ∧
      (c + 1 : ℝ) ≤ (physicalFamily S h).logicalCut i ∧
      ∀ j < hullCount S - 1,
        Eligible S c b (4 * (b - a)) (physicalHull S h j) →
        (physicalFamily S h).logicalCut i ≤ (physicalFamily S h).logicalCut (j + 1) := by
  cases x with
  | left =>
    rw [run_round] at hx
    change rightResult L b _ = some .left at hx
    cases hs : search false test c (min b q.lo) (4 * (b - a)) <;>
      simp [rightResult, hs] at hx
  | right =>
    obtain ⟨hb, hn⟩ := (right_sentinel_iff test hexact hmono hleaf hq a c b hac hcb).mp hx
    have he : hullCount S = hullCount S - 1 + 1 := by omega
    refine ⟨hullCount S, le_rfl, ?_, ?_, ?_, ?_⟩
    · rw [he, physicalBoundary]; simp
    · rw [show (physicalFamily S h).logicalCut (hullCount S) = (physicalFamily S h).N by
        simpa only [← he] using (physicalFamily S h).logicalCut_last]
      change ((2 ^ L : ℕ) : ℝ) ≤ (b : ℝ)
      exact_mod_cast hb
    · rw [show (physicalFamily S h).logicalCut (hullCount S) = (physicalFamily S h).N by
        simpa only [← he] using (physicalFamily S h).logicalCut_last]
      change (c + 1 : ℝ) ≤ ((2 ^ L : ℕ) : ℝ)
      exact_mod_cast (by omega : c + 1 ≤ 2 ^ L)
    · intro j hj hjfit
      exact False.elim (hn ⟨_, hjfit, physicalHull_ne_knownLast h hq hj⟩)
  | hull u =>
    have hu := (right_hull_iff test hexact hmono hleaf hq a c b hac hcb u).mp hx
    obtain ⟨i, hi, he⟩ := unknown_physical_index h hq hu.1.1.1 hu.1.2
    have hm := physicalHull_midpoint_cast S h hi
    rw [he] at hm
    have hf := hu.1.1.2
    have hle := (integer_pivot_ownership hleaf hu.1.1.1 c).2.mp hf.1
    have hhi : midpoint2 u ≤ 2 * b := hf.2.1
    have hhi' : (midpoint2 u : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hhi
    have hle' : 2 * (c + 1 : ℝ) ≤ (midpoint2 u : ℝ) := by exact_mod_cast hle
    refine ⟨i + 1, by omega, by simp [physicalBoundary, hi, he], by linarith,
      by linarith, ?_⟩
    intro j hj hjfit
    have hk := hu.2 _ hjfit (physicalHull_ne_knownLast h hq hj)
    simp only [key, Bool.false_eq_true, ite_false] at hk
    have hn' : (midpoint2 u : ℝ) ≤ (midpoint2 (physicalHull S h j) : ℝ) := by
      exact_mod_cast hk
    rw [physicalHull_midpoint_cast S h hj, hm] at hn'
    linarith

/-- Any successful pair of the actual paid searches identifies consecutive
cuts of the intrinsic physical family, including first, final, and both-
sentinel cases. No cap-completeness or nearest-boundary premise is assumed. -/
theorem round_success_containing_block {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    (h : 0 < hullCount S) {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b)
    (hc : c < 2 ^ L) {x y : Boundary L}
    (hx : (NodeProgram.run test (round L a c b q.lo)).1.1 = some x)
    (hy : (NodeProgram.run test (round L a c b q.lo)).1.2 = some y) :
    ∃ i < hullCount S, physicalBoundary S h i = x ∧
      physicalBoundary S h (i + 1) = y ∧
      (c + 1 : ℝ) ∈ (physicalFamily S h).logicalBlock i := by
  obtain ⟨i, hi, hix, hia, hic, hnearL⟩ :=
    left_success_index test hexact hmono hleaf hq h hac hcb hx
  obtain ⟨j, hj, hjy, hjb, hcj, hnearR⟩ :=
    right_success_index test hexact hmono hleaf hq h hac hcb hc hy
  let F := physicalFamily S h
  have hij : i < j := by
    by_contra hn
    have hm := F.logicalCut_mono (by omega : j ≤ i) (by omega)
    dsimp [F] at hm
    linarith
  have heq : j = i + 1 := by
    by_contra hn
    have hgap : i + 1 < j := by omega
    have hin : i < hullCount S - 1 := by omega
    have hl := F.logicalCut_strict (Nat.lt_succ_self i) (by omega)
    have hr := F.logicalCut_strict hgap (by omega)
    have hlen := F.omitted_hull_length_le_separation
      (Nat.lt_succ_self i) hgap (by omega)
    have hm := physicalHull_midpoint_cast S h hin
    have hmass := physicalFamily_hullLength S h i
    have hab : a ≤ b := hac.trans hcb
    have hsub : ((b - a : ℕ) : ℝ) = (b : ℝ) - a := Nat.cast_sub hab
    have hcapR : ((2 ^ (physicalHull S h i).height : ℕ) : ℝ) ≤
        ((4 * (b - a) : ℕ) : ℝ) := by
      change (F.hullLength i) = _ at hmass
      rw [← hmass]
      push_cast
      rw [hsub]
      dsimp [F] at hl hr hlen ⊢
      have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith
    have hcap : 2 ^ (physicalHull S h i).height ≤ 4 * (b - a) := by
      exact_mod_cast hcapR
    have hlowR : 2 * (a : ℝ) < (midpoint2 (physicalHull S h i) : ℝ) := by
      dsimp [F] at hl
      linarith
    have hhighR : (midpoint2 (physicalHull S h i) : ℝ) ≤ 2 * (b : ℝ) := by
      dsimp [F] at hr
      linarith
    have hlow : 2 * a < midpoint2 (physicalHull S h i) := by exact_mod_cast hlowR
    have hhigh : midpoint2 (physicalHull S h i) ≤ 2 * b := by exact_mod_cast hhighR
    by_cases hside : midpoint2 (physicalHull S h i) ≤ 2 * c
    · have hel : Eligible S a c (4 * (b - a)) (physicalHull S h i) :=
        ⟨physicalHull_minimal S h i, hlow, hside, hcap⟩
      have hh := hnearL i hin hel
      exact (not_le_of_gt hl) hh
    · have her : Eligible S c b (4 * (b - a)) (physicalHull S h i) :=
        ⟨physicalHull_minimal S h i, by omega, hhigh, hcap⟩
      have hh := hnearR i hin her
      exact (not_le_of_gt hr) hh
  refine ⟨i, by omega, hix, ?_, hic, ?_⟩
  · simpa only [heq] using hjy
  · simpa only [heq] using hcj

/-- The block identified by a successful paid pair is unique among the
actual original blocks. This includes equality at a midpoint on the right. -/
theorem round_success_unique_block {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    (h : 0 < hullCount S) {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b)
    (hc : c < 2 ^ L) {x y : Boundary L}
    (hx : (NodeProgram.run test (round L a c b q.lo)).1.1 = some x)
    (hy : (NodeProgram.run test (round L a c b q.lo)).1.2 = some y) :
    ∃! i : Fin (hullCount S), physicalBoundary S h i = x ∧
      physicalBoundary S h (i + 1) = y ∧
      (c + 1 : ℝ) ∈ (physicalFamily S h).logicalBlock i := by
  obtain ⟨i, hi, hl, hr, hp⟩ :=
    round_success_containing_block test hexact hmono hleaf hq h hac hcb hc hx hy
  refine ⟨⟨i, hi⟩, ⟨hl, hr, hp⟩, ?_⟩
  intro j hj
  apply Fin.ext
  have hjp := hj.2.2
  by_contra hn
  change j.val ≠ i at hn
  change (physicalFamily S h).logicalCut j.val < (c + 1 : ℝ) ∧
    (c + 1 : ℝ) ≤ (physicalFamily S h).logicalCut (j.val + 1) at hjp
  change (physicalFamily S h).logicalCut i < (c + 1 : ℝ) ∧
    (c + 1 : ℝ) ≤ (physicalFamily S h).logicalCut (i + 1) at hp
  rcases lt_or_gt_of_ne hn with hji | hij
  · have hh := (physicalFamily S h).logicalCut_mono
      (by omega : j.val + 1 ≤ i) (by omega)
    linarith [hp.1, hjp.2]
  · have hh := (physicalFamily S h).logicalCut_mono
      (by omega : i + 1 ≤ j.val) (by have := j.isLt; omega)
    have hp' := hp.2
    have hjp' := hjp.1
    change (c + 1 : ℝ) ≤ (physicalFamily S h).logicalCut (i + 1) at hp'
    change (physicalFamily S h).logicalCut j.val < (c + 1 : ℝ) at hjp'
    linarith

/-- The left sentinel labels exactly cut zero; no physical hull is relabeled. -/
@[simp] theorem physicalBoundary_eq_left_iff (S : DyadicNode L → Prop)
    (h : 0 < hullCount S) (i : ℕ) : physicalBoundary S h i = .left ↔ i = 0 := by
  cases i with
  | zero => simp [physicalBoundary]
  | succ i => simp only [physicalBoundary]; split_ifs <;> simp

/-- Among valid logical cuts, only the final cut carries the right sentinel. -/
theorem physicalBoundary_eq_right_iff (S : DyadicNode L → Prop)
    (h : 0 < hullCount S) {i : ℕ} (hi : i ≤ hullCount S) :
    physicalBoundary S h i = .right ↔ i = hullCount S := by
  cases i with
  | zero =>
    constructor
    · intro he; cases he
    · intro he; omega
  | succ i =>
    simp only [physicalBoundary]
    split_ifs with hn <;> simp <;> omega

/-- If both actual searches return sentinels, the intrinsic family contains
only its retained last hull. The single block is the whole original word. -/
theorem round_both_sentinels_singleton {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    (h : 0 < hullCount S) {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b)
    (hc : c < 2 ^ L)
    (hx : (NodeProgram.run test (round L a c b q.lo)).1.1 = some .left)
    (hy : (NodeProgram.run test (round L a c b q.lo)).1.2 = some .right) :
    hullCount S = 1 ∧ (c + 1 : ℝ) ∈ (physicalFamily S h).logicalBlock 0 := by
  obtain ⟨i, hi, hl, hr, hp⟩ :=
    round_success_containing_block test hexact hmono hleaf hq h hac hcb hc hx hy
  have hiz := (physicalBoundary_eq_left_iff S h i).mp hl
  subst i
  have hn := (physicalBoundary_eq_right_iff S h (by omega : 0 + 1 ≤ hullCount S)).mp hr
  exact ⟨hn.symm, hp⟩

end MonoidProduct.DyadicNode.PaidBlockLocator
