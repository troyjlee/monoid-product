import MonoidProduct.Dyck.M2.EligibleLowCost
import MonoidProduct.Infix.SeparatorSampling

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Inputwise volume cost of the high eligible separator branch

A successful pivot is uniform on eligible active coordinates. Disjoint physical
successor gaps enter only this expected-cost inequality; reciprocal child
vector scalings will use public eligible counts, never input-dependent volume.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

/-- The sum of actual outgoing gaps over active list entries is the list volume. -/
theorem activeListVolume_sum_real {n k : ℕ} (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) :
    (∑ i ∈ activeListSet e x, (successorDistance x (e i) : ℝ)) = activeListVolume e x := by
  simp only [activeListSet, Finset.sum_filter, activeListVolume, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_zero]

/-- Cauchy--Schwarz for the physical eligible outgoing distances. -/
theorem activeList_sqrt_sum {n k : ℕ} (e : Fin k → Fin n) (x : Fin n → LazyLetter) :
    (∑ i ∈ activeListSet e x, Real.sqrt (successorDistance x (e i) : ℝ)) ≤
      Real.sqrt (activeListCount e x : ℝ) * Real.sqrt (activeListVolume e x : ℝ) := by
  have h := Real.sum_sqrt_mul_sqrt_le (activeListSet e x)
    (f := fun _ => (1 : ℝ)) (g := fun i => (successorDistance x (e i) : ℝ))
    (fun _ => zero_le_one) (fun _ => Nat.cast_nonneg _)
  simpa only [Real.sqrt_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one,
    activeListSet_card, activeListVolume_sum_real] using h

/-- The uniform square-root outgoing-gap average is controlled by `sqrt(V/s)`. -/
theorem activeList_sqrt_average {n k : ℕ} (e : Fin k → Fin n) (x : Fin n → LazyLetter)
    (hs : 0 < activeListCount e x) :
    (∑ i ∈ activeListSet e x, Real.sqrt (successorDistance x (e i) : ℝ)) /
      activeListCount e x ≤ Real.sqrt ((activeListVolume e x : ℝ) / activeListCount e x) := by
  have hsR : (0 : ℝ) < activeListCount e x := by exact_mod_cast hs
  apply (div_le_iff₀ hsR).mpr
  convert activeList_sqrt_sum e x using 1
  rw [Real.sqrt_div (Nat.cast_nonneg _)]
  have hne : Real.sqrt (activeListCount e x : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsR)
  field_simp
  rw [Real.sq_sqrt hsR.le]

/-- Failed pivot searches contribute zero to the outgoing-distance charge;
every supported successful position has its exact uniform weight. -/
theorem eligiblePivot_root_average {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) (hs : 0 < activeListCount e x) :
    (∑ i, (eligibleStep hk e ∅).prob x (some i) * Real.sqrt (successorDistance x (e i) : ℝ)) ≤
      Real.sqrt ((activeListVolume e x : ℝ) / activeListCount e x) := by
  have hsR : (0 : ℝ) < activeListCount e x := by exact_mod_cast hs
  have hrem : MarkedEnumeration.remaining (activeWord e x) ∅ = activeListCount e x := by
    simpa [activeListCount] using MarkedEnumeration.remaining_add_card
      (x := activeWord e x) (E := ∅) (by simp [MarkedEnumeration.ValidSet])
  have hpoint (i : Fin k) (hi : x (e i) ≠ none) :
      (eligibleStep hk e ∅).prob x (some i) ≤ 1 / (activeListCount e x : ℝ) := by
    have h := eligibleStep_uniform hk e ∅ x i hi (by simp)
    rw [hrem] at h
    apply (le_div_iff₀ hsR).mpr
    have hp := (eligibleStep hk e ∅).prob_nonneg x none
    nlinarith
  have hzero (i : Fin k) (hi : x (e i) = none) :
      (eligibleStep hk e ∅).prob x (some i) = 0 := by
    by_contra h
    exact (eligibleStep_verified hk e ∅ x i h).1 hi
  calc
    _ = ∑ i ∈ activeListSet e x, (eligibleStep hk e ∅).prob x (some i) *
        Real.sqrt (successorDistance x (e i) : ℝ) := by
      rw [activeListSet, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : x (e i) = none <;> simp [hi, hzero i]
    _ ≤ ∑ i ∈ activeListSet e x, (1 / (activeListCount e x : ℝ)) *
        Real.sqrt (successorDistance x (e i) : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hpoint i (Finset.mem_filter.mp hi).2) (Real.sqrt_nonneg _)
    _ = (∑ i ∈ activeListSet e x, Real.sqrt (successorDistance x (e i) : ℝ)) /
        activeListCount e x := by rw [← Finset.mul_sum]; ring
    _ ≤ _ := activeList_sqrt_average e x hs

/-- The complete high branch's work, including repeated physical endpoint
reads, has the precise eligible-count/volume scale needed by the induction. -/
theorem eligibleHigh_cost {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) (hs : 0 < activeListCount e x) :
    (eligibleHigh hk e).cost x ≤
      120000000 * Real.sqrt (((k : ℝ) + activeListVolume e x) / ((activeListCount e x : ℝ) + 1)) := by
  let s := activeListCount e x
  let V := activeListVolume e x
  let R := Real.sqrt (((k : ℝ) + V) / ((s : ℝ) + 1))
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hV : (0 : ℝ) ≤ V := Nat.cast_nonneg _
  have hsk : s ≤ k := by
    change activeListCount e x ≤ k
    rw [← activeListSet_card]
    calc
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = k := by simp
  have hskR : (s : ℝ) ≤ k := by exact_mod_cast hsk
  have hrem : MarkedEnumeration.remaining (activeWord e x) ∅ = s := by
    simpa [s, activeListCount] using MarkedEnumeration.remaining_add_card
      (x := activeWord e x) (E := ∅) (by simp [MarkedEnumeration.ValidSet])
  have hp := eligibleStep_cost hk e ∅ x s hrem.ge
  have hrootk : Real.sqrt ((k : ℝ) / ((s : ℝ) + 1)) ≤ R := by
    dsimp [R]; gcongr; linarith
  have hrootV : Real.sqrt ((V : ℝ) / s) ≤ 2 * R := by
    have hratio : (V : ℝ) / s ≤ 4 * (((k : ℝ) + V) / ((s : ℝ) + 1)) := by
      apply (div_le_iff₀ hs0).mpr
      rw [show 4 * (((k : ℝ) + V) / ((s : ℝ) + 1)) * s =
        (4 * ((k : ℝ) + V) * s) / ((s : ℝ) + 1) by ring]
      apply (le_div_iff₀ (by linarith : (0 : ℝ) < s + 1)).mpr
      nlinarith
    have h := Real.sqrt_le_sqrt hratio
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at h
    norm_num at h
    simpa only [Real.sqrt_div (Nat.cast_nonneg V), R] using h
  have hR1 : 1 ≤ 2 * R := by
    have hq : (1 / 4 : ℝ) ≤ ((k : ℝ) + V) / ((s : ℝ) + 1) := by
      apply (le_div_iff₀ (by linarith : (0 : ℝ) < s + 1)).mpr
      nlinarith
    have h := Real.sqrt_le_sqrt hq
    change Real.sqrt (1 / 4 : ℝ) ≤ R at h
    norm_num at h
    linarith
  rw [eligibleHigh, bind_cost, Fintype.sum_option]
  simp only [Preparation.pure, mul_zero, zero_add]
  have htail : (∑ i, (eligibleStep hk e ∅).prob x (some i) * (eligibleAfterPivot (e i)).cost x) ≤
      56623116 * Real.sqrt ((V : ℝ) / s) + 2 := by
    have hbound := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (eligibleAfterPivot_cost (e i) x)
        ((eligibleStep hk e ∅).prob_nonneg x (some i)))
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hbound
    have hav := eligiblePivot_root_average hk e x hs
    have hmass := (eligibleStep hk e ∅).sum_prob x
    rw [Fintype.sum_option] at hmass
    have hnone := (eligibleStep hk e ∅).prob_nonneg x none
    have he : (∑ i, (eligibleStep hk e ∅).prob x (some i) *
        (56623116 * Real.sqrt (successorDistance x (e i) : ℝ))) =
        56623116 * ∑ i, (eligibleStep hk e ∅).prob x (some i) *
          Real.sqrt (successorDistance x (e i) : ℝ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [he] at hbound
    change _ ≤ Real.sqrt ((V : ℝ) / s) at hav
    linarith
  change _ ≤ 120000000 * R
  have hR := Real.sqrt_nonneg (((k : ℝ) + V) / ((s : ℝ) + 1))
  change 0 ≤ R at hR
  nlinarith

end MonoidProduct.M2
