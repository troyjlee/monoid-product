import MonoidProduct.Tropical.PhysicalBlocksLocator
set_option linter.style.header false

/-!
# Exact finite scans for capped physical locators

Given an already supplied `HullFamily`, this file constructs actual finite
searches of its logical boundary indices. The left scan visits indices in
reverse order and the right scan visits them in increasing order. Their
Boolean tests must decide capped eligibility and strict-left/inclusive-right
ownership exactly. Successful scans return precisely `NearestBrackets`, so
no eligible intermediate hull can be skipped.

This is an executable exact-search interface, relative to supplied Boolean
tests. It does not implement those tests from word queries, grant free
enumeration of hidden hulls, or establish paid, noisy, coherent, or quantum
query costs. In particular, the finite list contains the supplied family's
indices, not a discovery algorithm for that family.
-/

namespace MonoidProduct.Tropical.PhysicalBlocks.HullFamily

/-- Boolean tests supplied to the exact scanner. Their computational content
is separate from the real-coordinate correctness predicate `Exact`. -/
structure BoundaryTests where
  left : ℕ → Bool
  right : ℕ → Bool

namespace BoundaryTests

/-- Correctness contract for Boolean side tests, on all valid boundary
indices. The left endpoint is strict and the right endpoint inclusive.
This contract asserts exact answers, not a cost or implementation. -/
def Exact {n : ℕ} (tests : BoundaryTests) (F : HullFamily n) (p W : ℝ) : Prop :=
  (∀ j, j ≤ n + 1 → (tests.left j = true ↔
    F.Eligible p W j ∧ F.logicalCut j < p)) ∧
  (∀ j, j ≤ n + 1 → (tests.right j = true ↔
    F.Eligible p W j ∧ p ≤ F.logicalCut j))

/-- Executable greatest-index eligible left search on the supplied finite
family. Sentinels are included in the list and still must pass the test. -/
def scanLeft (tests : BoundaryTests) (n : ℕ) : Option ℕ :=
  (List.range (n + 2)).reverse.find? tests.left

/-- Executable least-index eligible right search on the supplied finite
family, with the endpoint ownership encoded by the Boolean test. -/
def scanRight (tests : BoundaryTests) (n : ℕ) : Option ℕ :=
  (List.range (n + 2)).find? tests.right

/-- Executable pair search. It fails if either side has no eligible
boundary. No classical choice or comparison of arbitrary reals is used. -/
def scan (tests : BoundaryTests) (n : ℕ) : Option (ℕ × ℕ) := do
  let a ← tests.scanLeft n
  let b ← tests.scanRight n
  pure (a, b)

private theorem find_extremal {α : Type*} {R : α → α → Prop}
    (hrefl : ∀ a, R a a) {xs : List α} {test : α → Bool} {a : α}
    (horder : xs.Pairwise R) (hfind : xs.find? test = some a) :
    ∀ b ∈ xs, test b = true → R a b := by
  induction xs with
  | nil => simp at hfind
  | cons x xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp horder
    by_cases hx : test x = true
    · have hxa : x = a := by simpa [hx] using hfind
      subst a
      intro b hb _
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hrefl _
      · exact hhead b hb
    · have htailfind : xs.find? test = some a := by simpa [hx] using hfind
      intro b hb htest
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (hx htest).elim
      · exact ih htail htailfind b hb htest

/-- A successful left scan returns the greatest tested index. -/
theorem scanLeft_spec {tests : BoundaryTests} {n a : ℕ}
    (h : tests.scanLeft n = some a) :
    a ≤ n + 1 ∧ tests.left a = true ∧
      ∀ j, j ≤ n + 1 → tests.left j = true → j ≤ a := by
  have hm := List.mem_of_find?_eq_some h
  have ha : a ≤ n + 1 := by simp only [List.mem_reverse, List.mem_range] at hm; omega
  refine ⟨ha, List.find?_some h, ?_⟩
  intro j hj htest
  apply find_extremal (R := fun a b : ℕ => b ≤ a) (fun _ => le_rfl)
    (List.pairwise_reverse.mpr List.pairwise_le_range) h j
  · simpa using (show j < n + 2 by omega)
  · exact htest

/-- A successful right scan returns the least tested index. -/
theorem scanRight_spec {tests : BoundaryTests} {n b : ℕ}
    (h : tests.scanRight n = some b) :
    b ≤ n + 1 ∧ tests.right b = true ∧
      ∀ j, j ≤ n + 1 → tests.right j = true → b ≤ j := by
  have hm := List.mem_of_find?_eq_some h
  have hb : b ≤ n + 1 := by simp only [List.mem_range] at hm; omega
  refine ⟨hb, List.find?_some h, ?_⟩
  intro j hj htest
  apply find_extremal (R := (· ≤ ·)) (fun _ => le_rfl)
    List.pairwise_le_range h j
  · simpa using (show j < n + 2 by omega)
  · exact htest

/-- The left scan fails exactly when no valid boundary passes its test. -/
theorem scanLeft_eq_none_iff (tests : BoundaryTests) (n : ℕ) :
    tests.scanLeft n = none ↔ ∀ j, j ≤ n + 1 → tests.left j = false := by
  simp [scanLeft, List.find?_eq_none, Nat.lt_succ_iff]

/-- The right scan fails exactly when no valid boundary passes its test. -/
theorem scanRight_eq_none_iff (tests : BoundaryTests) (n : ℕ) :
    tests.scanRight n = none ↔ ∀ j, j ≤ n + 1 → tests.right j = false := by
  simp [scanRight, List.find?_eq_none, Nat.lt_succ_iff]

/-- Pair success is equivalent to success of both finite side scans. -/
theorem scan_eq_some_iff (tests : BoundaryTests) (n a b : ℕ) :
    tests.scan n = some (a, b) ↔
      tests.scanLeft n = some a ∧ tests.scanRight n = some b := by
  cases hl : tests.scanLeft n <;> cases hr : tests.scanRight n <;>
    simp [scan, hl, hr]

/-- Scan a bounded list of successive radius indices and return the first
one for which both boundary searches succeed. For doubling, callers supply
tests for radii `2^t`. A budget of `rounds` tries `0, ..., rounds - 1`.
This is a finite exact driver, not a query-cost certificate. -/
def firstSuccessful (tests : ℕ → BoundaryTests) (n rounds : ℕ) : Option ℕ :=
  (List.range rounds).find? (fun t => ((tests t).scan n).isSome)

/-- A returned round is within budget, has a successful bracket scan, and
all earlier rounds failed. This characterizes the first-success policy. -/
theorem firstSuccessful_spec {tests : ℕ → BoundaryTests} {n rounds t : ℕ} :
    firstSuccessful tests n rounds = some t ↔
      t < rounds ∧ ((tests t).scan n).isSome = true ∧
        ∀ s, s < t → (tests s).scan n = none := by
  simp [firstSuccessful, List.find?_range_eq_some, and_left_comm]

/-- A known successful round within budget ensures the driver returns a
successful round no later than that witness. -/
theorem firstSuccessful_complete {tests : ℕ → BoundaryTests} {n rounds t a b : ℕ}
    (ht : t < rounds) (hscan : (tests t).scan n = some (a, b)) :
    ∃ s, s ≤ t ∧ firstSuccessful tests n rounds = some s := by
  cases hfirst : firstSuccessful tests n rounds with
  | none =>
    have hnone := List.find?_eq_none.mp hfirst t (List.mem_range.mpr ht)
    simp [hscan] at hnone
  | some s =>
    have hs := firstSuccessful_spec.mp hfirst
    refine ⟨s, ?_, rfl⟩
    by_contra hnot
    have hfail := hs.2.2 t (by omega)
    simp [hscan] at hfail

end BoundaryTests

variable {n : ℕ} (F : HullFamily n)

/-- Exact side tests turn the concrete finite scan into nearest eligible
brackets. Sorted supplied indices are the only enumeration used here. -/
theorem scan_nearest_sound {tests : BoundaryTests} {p W : ℝ} {a b : ℕ}
    (htests : tests.Exact F p W) (hscan : tests.scan n = some (a, b)) :
    F.NearestBrackets p W a b := by
  obtain ⟨hl, hr⟩ := (tests.scan_eq_some_iff n a b).mp hscan
  obtain ⟨ha, hla, hmax⟩ := BoundaryTests.scanLeft_spec hl
  obtain ⟨hb, hrb, hmin⟩ := BoundaryTests.scanRight_spec hr
  obtain ⟨hae, hap⟩ := (htests.1 a ha).mp hla
  obtain ⟨hbe, hbp⟩ := (htests.2 b hb).mp hrb
  refine ⟨hae, hbe, hap, hbp, ?_, ?_⟩
  · intro j hje hjp
    exact F.logicalCut_mono (hmax j hje.1 ((htests.1 j hje.1).mpr ⟨hje, hjp⟩)) ha
  · intro j hje hpj
    exact F.logicalCut_mono (hmin j hje.1 ((htests.2 j hje.1).mpr ⟨hje, hpj⟩)) hje.1

/-- On valid indices, strict logical cut order makes a nearest bracket
pair unique, independently of the cap and radius. -/
theorem nearest_brackets_unique {p W : ℝ} {a b c d : ℕ}
    (h : F.NearestBrackets p W a b) (h' : F.NearestBrackets p W c d) :
    a = c ∧ b = d := by
  have hl := h.nearest_left c h'.left_eligible h'.left_lt
  have hl' := h'.nearest_left a h.left_eligible h.left_lt
  have hr := h.nearest_right d h'.right_eligible h'.le_right
  have hr' := h'.nearest_right b h.right_eligible h.le_right
  constructor
  · rcases lt_trichotomy a c with hac | hac | hca
    · exact (not_lt_of_ge hl (F.logicalCut_strict hac h'.left_eligible.1)).elim
    · exact hac
    · exact (not_lt_of_ge hl' (F.logicalCut_strict hca h.left_eligible.1)).elim
  · rcases lt_trichotomy b d with hbd | hbd | hdb
    · exact (not_lt_of_ge hr' (F.logicalCut_strict hbd h'.right_eligible.1)).elim
    · exact hbd
    · exact (not_lt_of_ge hr (F.logicalCut_strict hdb h.right_eligible.1)).elim

/-- Every mathematically valid nearest bracket pair is returned by the
finite scan. Both searches therefore have soundness and completeness. -/
theorem scan_nearest_complete {tests : BoundaryTests} {p W : ℝ} {a b : ℕ}
    (htests : tests.Exact F p W) (h : F.NearestBrackets p W a b) :
    tests.scan n = some (a, b) := by
  have hleft : ∃ c, tests.scanLeft n = some c := by
    cases hs : tests.scanLeft n with
    | none =>
      have hfalse := (tests.scanLeft_eq_none_iff n).mp hs a h.left_eligible.1
      have htrue := (htests.1 a h.left_eligible.1).mpr ⟨h.left_eligible, h.left_lt⟩
      simp_all
    | some c => exact ⟨c, rfl⟩
  have hright : ∃ d, tests.scanRight n = some d := by
    cases hs : tests.scanRight n with
    | none =>
      have hfalse := (tests.scanRight_eq_none_iff n).mp hs b h.right_eligible.1
      have htrue := (htests.2 b h.right_eligible.1).mpr ⟨h.right_eligible, h.le_right⟩
      simp_all
    | some d => exact ⟨d, rfl⟩
  obtain ⟨c, hc⟩ := hleft
  obtain ⟨d, hd⟩ := hright
  have hscan := (tests.scan_eq_some_iff n c d).mpr ⟨hc, hd⟩
  obtain ⟨rfl, rfl⟩ := F.nearest_brackets_unique h (F.scan_nearest_sound htests hscan)
  exact hscan

/-- Full correctness of the executable pair scan under exact side tests. -/
theorem scan_nearest_iff {tests : BoundaryTests} {p W : ℝ} {a b : ℕ}
    (htests : tests.Exact F p W) :
    tests.scan n = some (a, b) ↔ F.NearestBrackets p W a b :=
  ⟨F.scan_nearest_sound htests, F.scan_nearest_complete htests⟩

/-- Any successful nonnegative-radius scan identifies the actual containing
logical block; it cannot silently merge blocks across an omitted hull. -/
theorem scan_identifies_block {tests : BoundaryTests} {p W : ℝ} {a b : ℕ}
    (htests : tests.Exact F p W) (hW : 0 ≤ W)
    (hscan : tests.scan n = some (a, b)) :
    a ≤ n ∧ b = a + 1 ∧ p ∈ F.logicalBlock a :=
  F.capped_nearest_identifies_block hW (F.scan_nearest_sound htests hscan)

/-- Once the radius reaches the containing block's mass, exact finite
search returns its two real boundaries, including sentinel cases. -/
theorem scan_containing_block {tests : BoundaryTests} {p W : ℝ} {i : ℕ}
    (htests : tests.Exact F p W) (hi : i ≤ n)
    (hp : p ∈ F.logicalBlock i) (hW : F.mass i ≤ W) :
    tests.scan n = some (i, i + 1) :=
  F.scan_nearest_complete htests (F.containing_block_nearest hi hp hW)

private theorem logicalBlock_index_unique {p : ℝ} {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n)
    (hpi : p ∈ F.logicalBlock i) (hpj : p ∈ F.logicalBlock j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hji
  · have hcut := F.logicalCut_mono (by omega : i + 1 ≤ j) (by omega)
    exact (not_lt_of_ge (hpi.2.trans hcut) hpj.1).elim
  · exact hij
  · have hcut := F.logicalCut_mono (by omega : j + 1 ≤ i) (by omega)
    exact (not_lt_of_ge (hpj.2.trans hcut) hpi.1).elim

/-- Even when a scan succeeds before the radius reaches the block mass,
its returned pair is exactly the containing block's two endpoints. -/
theorem scan_success_is_containing_block {tests : BoundaryTests} {p W : ℝ}
    {i a b : ℕ} (htests : tests.Exact F p W) (hW : 0 ≤ W)
    (hi : i ≤ n) (hp : p ∈ F.logicalBlock i)
    (hscan : tests.scan n = some (a, b)) : a = i ∧ b = i + 1 := by
  obtain ⟨ha, hb, hpa⟩ := F.scan_identifies_block htests hW hscan
  have hai := F.logicalBlock_index_unique ha hi hpa hp
  exact ⟨hai, by omega⟩

/-- A finite doubling driver with a budget reaching the containing block's
mass terminates, returns that exact block, and stops at its first successful
round. Exact tests are supplied separately for each radius. -/
theorem bounded_doubling_terminates {tests : ℕ → BoundaryTests} {p : ℝ} {i T : ℕ}
    (htests : ∀ t, (tests t).Exact F p ((2 : ℝ) ^ t)) (hi : i ≤ n)
    (hp : p ∈ F.logicalBlock i) (hT : F.mass i ≤ (2 : ℝ) ^ T) :
    ∃ t, t ≤ T ∧ BoundaryTests.firstSuccessful tests n (T + 1) = some t ∧
      (tests t).scan n = some (i, i + 1) ∧
      ∀ s, s < t → (tests s).scan n = none := by
  have hscan := F.scan_containing_block (htests T) hi hp hT
  obtain ⟨t, ht, hfirst⟩ :=
    BoundaryTests.firstSuccessful_complete (rounds := T + 1) (by omega) hscan
  have hspec := BoundaryTests.firstSuccessful_spec.mp hfirst
  obtain ⟨⟨a, b⟩, hab⟩ := Option.isSome_iff_exists.mp hspec.2.1
  obtain ⟨rfl, rfl⟩ := F.scan_success_is_containing_block (htests t)
    (by positivity) hi hp hab
  exact ⟨t, ht, hfirst, hab, hspec.2.2⟩

/-- Under a unit-length own hull, a finite first-success doubling scan has
a sufficient budget whose final radius is at most `4D`, where `D` is the
true logical block mass. The actual successful radius is no larger.
This proves exact termination and output, not paid or quantum query cost. -/
theorem bounded_doubling_unit_hull {tests : ℕ → BoundaryTests} {p : ℝ} {i : ℕ}
    (htests : ∀ t, (tests t).Exact F p ((2 : ℝ) ^ t)) (hi : i ≤ n)
    (hp : p ∈ F.logicalBlock i) (hunit : 1 ≤ F.hullLength i) :
    ∃ T t, t ≤ T ∧ (2 : ℝ) ^ T ≤ 4 * F.mass i ∧
      (2 : ℝ) ^ t ≤ 4 * F.mass i ∧
      BoundaryTests.firstSuccessful tests n (T + 1) = some t ∧
      (tests t).scan n = some (i, i + 1) ∧
      ∀ s, s < t → (tests s).scan n = none := by
  obtain ⟨T, hT, hbound, _⟩ := F.doubling_radius_suffices_unit_hull hi hp hunit
  obtain ⟨t, ht, hfirst, hscan, hprior⟩ := F.bounded_doubling_terminates htests hi hp hT
  have hpow : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ T := pow_le_pow_right₀ (by norm_num) ht
  exact ⟨T, t, ht, hbound, hpow.trans hbound, hfirst, hscan, hprior⟩

end MonoidProduct.Tropical.PhysicalBlocks.HullFamily
