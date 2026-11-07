import MonoidProduct.Stock.ColoredPrimary
import MonoidProduct.Stock.ColoredPrimaryDefs
import MonoidProduct.Stock.ColoredFinishBandCorrectness


/-! Averaging canonical band costs over the central physical pivots. -/
namespace MonoidProduct.ColoredInversion
variable {n : ℕ} {V : Type} [Fintype V] [LinearOrder V]

/-- All physical pivots in the central quarter, with the source's one-based convention. -/
def centralPivots (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun p => 3 * n ≤ 8 * (p.val + 1) ∧ 8 * (p.val + 1) ≤ 5 * n

/-- Membership agrees with the primary validity predicate's central-pivot condition. -/
@[simp] theorem mem_centralPivots (p : Fin n) : p ∈ centralPivots n ↔ CentralPivot n p := by
  simp [centralPivots, CentralPivot]

/-- Beyond the base case, at least one eighth of all positions are central pivots. -/
theorem centralPivots_card (hn : 16 < n) : n ≤ 8 * (centralPivots n).card := by
  have hsub : interval n (3 * n / 8 + 1) (5 * n / 8) ⊆ centralPivots n := by
    intro p hp
    rw [mem_centralPivots]
    have hp' := mem_interval.mp hp
    unfold CentralPivot
    omega
  have hc := Finset.card_le_card hsub
  rw [card_interval (show 5 * n / 8 ≤ n by omega)] at hc
  omega

/-- A nonempty central-pivot set is available above the base case. -/
theorem centralPivots_nonempty (hn : 16 < n) : (centralPivots n).Nonempty := by
  apply Finset.card_pos.mp
  have := centralPivots_card hn
  omega

/-- Mean central-band root size is bounded by sixteen times potential per position. -/
theorem central_band_average (hn : 16 < n) (x : CWord n V) :
    (∑ p ∈ centralPivots n, Real.sqrt (bandSize x p)) / (centralPivots n).card ≤
      16 * potential x / n := by
  have hc : (0 : ℝ) < (centralPivots n).card := by
    exact_mod_cast Finset.card_pos.mpr (centralPivots_nonempty hn)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcard : (n : ℝ) ≤ 8 * (centralPivots n).card := by exact_mod_cast centralPivots_card hn
  have hs : (∑ p ∈ centralPivots n, Real.sqrt (bandSize x p)) ≤ 2 * potential x := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun p _ _ => Real.sqrt_nonneg _))
    exact average_band_size x
  have hp : 0 ≤ potential x := by
    have hsum : 0 ≤ ∑ p : Fin n, Real.sqrt (bandSize x p) :=
      Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
    linarith [average_band_size x]
  apply (div_le_div_iff₀ hc hn').mpr
  nlinarith [mul_le_mul_of_nonneg_right hs hn'.le,
    mul_le_mul_of_nonneg_left hcard (show 0 ≤ 2 * potential x by positivity)]

open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

/-- Uniform classical pivot distribution on the central quarter. -/
noncomputable def centralPivotWeight (n : ℕ) (p : Fin n) : ℝ :=
  if p ∈ centralPivots n then ((centralPivots n).card : ℝ)⁻¹ else 0

/-- The pivot weights are nonnegative. -/
theorem centralPivotWeight_nonneg (p : Fin n) : 0 ≤ centralPivotWeight n p := by
  unfold centralPivotWeight
  split_ifs <;> positivity

/-- Weighted sums are precisely central-pivot averages. -/
theorem centralPivotWeight_sum (f : Fin n → ℝ) :
    (∑ p, centralPivotWeight n p * f p) =
      (∑ p ∈ centralPivots n, f p) / (centralPivots n).card := by
  classical
  simp only [centralPivotWeight, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun p => p ∈ centralPivots n) = centralPivots n := by
    ext p; simp
  rw [he, ← Finset.mul_sum]
  simp only [div_eq_mul_inv, mul_comm]

/-- The central-pivot seed has total probability one. -/
theorem centralPivotWeight_total (hn : 16 < n) : ∑ p, centralPivotWeight n p = 1 := by
  have hc : ((centralPivots n).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (centralPivots_nonempty hn)).ne'
  simpa [hc] using centralPivotWeight_sum (n := n) (fun _ => 1)

/-- The primary algorithm samples one central pivot, then runs its two-sided preparation. -/
noncomputable def primaryPreparation (hn : 16 < n) :
    Preparation (Fin n) (CRecord V) (PrimaryLabel n) :=
  Preparation.mixture (centralPivotWeight n) centralPivotWeight_nonneg
    (centralPivotWeight_total hn) primaryAtPivot

/-- Expected primary query work is a fixed constant times potential per position. -/
theorem primaryPreparation_cost (hn : 16 < n) (x : CWord n V) :
    (primaryPreparation hn).cost x ≤
      2720000 * (49 * uniformExtractionConstant + 1) * potential x / n := by
  rw [primaryPreparation, mixture_cost]
  let C : ℝ := 49 * uniformExtractionConstant + 1
  have hC : 0 ≤ C := by dsimp [C]; unfold uniformExtractionConstant; positivity
  calc
    _ ≤ ∑ p, centralPivotWeight n p * (170000 * C * Real.sqrt (bandSize x p)) := by
      apply Finset.sum_le_sum
      intro p _
      exact mul_le_mul_of_nonneg_left (primaryAtPivot_cost p x) (centralPivotWeight_nonneg p)
    _ = 170000 * C * ((∑ p ∈ centralPivots n, Real.sqrt (bandSize x p)) /
        (centralPivots n).card) := by
      rw [← centralPivotWeight_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _; ring
    _ ≤ 170000 * C * (16 * potential x / n) :=
      mul_le_mul_of_nonneg_left (central_band_average hn x) (by positivity)
    _ = _ := by dsimp [C]; ring

/-- Expected primary verifier scale has the same potential-per-position bound. -/
theorem primaryPreparation_scale_moment (hn : 16 < n) (x : CWord n V) :
    prepExpectation (primaryPreparation hn) x primaryVerifierScale ≤ 320 * potential x / n := by
  rw [primaryPreparation, mixture, prepExpectation_bind]
  simp_rw [classicalSeed_prob]
  calc
    _ ≤ ∑ p, centralPivotWeight n p * (20 * Real.sqrt (bandSize x p)) := by
      apply Finset.sum_le_sum
      intro p _
      exact mul_le_mul_of_nonneg_left (primaryAtPivot_scale_moment p x) (centralPivotWeight_nonneg p)
    _ = 20 * ((∑ p ∈ centralPivots n, Real.sqrt (bandSize x p)) /
        (centralPivots n).card) := by
      rw [← centralPivotWeight_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _; ring
    _ ≤ 20 * (16 * potential x / n) :=
      mul_le_mul_of_nonneg_left (central_band_average hn x) (by norm_num)
    _ = _ := by ring

/-- At a central pivot, the primary preparation assigns at least 97/100 mass
 to labels satisfying the full exact primary validity predicate. -/
theorem primaryAtPivot_valid_mass (p : Fin n) (hp : CentralPivot n p) (x : CWord n V) :
    (97 / 100 : ℝ) ≤ prepExpectation (primaryAtPivot p) x
      (fun o => if primaryValid x o then 1 else 0) := by
  classical
  have hv : primaryValid x (primaryCanonicalOutput x p) = true :=
    (primaryValid_eq_true _ _).mpr (canonicalPrimaryLabel_valid x p hp)
  apply (primaryAtPivot_correct p x).trans
  have hh := Finset.single_le_sum (s := Finset.univ)
    (f := fun o => (primaryAtPivot p).prob x o * (if primaryValid x o then 1 else 0 : ℝ))
    (a := primaryCanonicalOutput x p)
    (fun o _ => mul_nonneg (prob_nonneg _ _ _) (by split_ifs <;> norm_num))
    (Finset.mem_univ _)
  simpa only [prepExpectation, hv, Bool.true_eq, ite_true, mul_one] using hh

/-- The actual uniformly mixed primary preparation has full-validity success at least 97/100. -/
theorem primaryPreparation_valid_mass (hn : 16 < n) (x : CWord n V) :
    (97 / 100 : ℝ) ≤ prepExpectation (primaryPreparation hn) x
      (fun o => if primaryValid x o then 1 else 0) := by
  classical
  rw [primaryPreparation, mixture, prepExpectation_bind]
  simp_rw [classicalSeed_prob]
  calc
    (97 / 100 : ℝ) = ∑ p, centralPivotWeight n p * (97 / 100) := by
      rw [← Finset.sum_mul, centralPivotWeight_total hn, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : p ∈ centralPivots n
      · exact mul_le_mul_of_nonneg_left (primaryAtPivot_valid_mass p (mem_centralPivots p |>.mp hp) x)
          (centralPivotWeight_nonneg p)
      · simp [centralPivotWeight, hp]

/-- Every erasure emitted by the mixed preparation has a central pivot and a
 nonempty interval containing it, regardless of validity. -/
theorem primaryPreparation_erase_support (hn : 16 < n) (x : CWord n V)
    (q : Fin n) (a b : Fin (n + 1))
    (ho : 0 < (primaryPreparation hn).prob x (.erase q a b)) :
    CentralPivot n q ∧ a.val ≤ q.val ∧ q.val < b.val := by
  unfold primaryPreparation mixture at ho
  obtain ⟨p, hp, hq⟩ := bind_support _ _ x (PrimaryLabel.erase q a b) ho
  rw [classicalSeed_prob] at hp
  have hcentral : CentralPivot n p := by
    by_contra h
    have hnmem : p ∉ centralPivots n := by simpa using h
    simp [centralPivotWeight, hnmem] at hp
  obtain ⟨he, ha, hb⟩ := primaryAtPivot_erase_support p x q a b hq
  subst q
  exact ⟨hcentral, ha, hb⟩

/-- Input-uniform expected Gram-cost cap for the mixed primary preparation.
This is an expected-load bound, not a worst-branch query-depth assertion. -/
theorem primaryPreparation_cost_cap (hn : 16 < n) (x : CWord n V) :
    (primaryPreparation hn).cost x ≤
      2720000 * (49 * uniformExtractionConstant + 1) * Real.sqrt (n : ℝ) := by
  apply (primaryPreparation_cost hn x).trans
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (div_le_iff₀ hn').mpr
  have h := mul_le_mul_of_nonneg_left (potential_le x)
    (show 0 ≤ 2720000 * (49 * uniformExtractionConstant + 1) by
      unfold uniformExtractionConstant; positivity)
  nlinarith
end MonoidProduct.ColoredInversion
