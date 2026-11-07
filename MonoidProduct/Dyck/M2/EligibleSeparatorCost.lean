import MonoidProduct.Dyck.M2.EligibleHighCost
import MonoidProduct.Dyck.M2.EligibleLowPair

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

/-!
# Expected physical cost of the concrete eligible separator

The expensive low branch is charged by its actual probability, including
erroneous early exits. All constants are absolute and independent of the host
length, the public eligibility mask, and the input volume.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

/-- The probability of entering the actual low branch. -/
noncomputable def eligibleLowMass {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) : ℝ :=
  ∑ F, (eligibleCollect hk e 128).prob x (F, true)

/-- The low-branch probability is a genuine subprobability. -/
theorem eligibleLowMass_bounds {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) : 0 ≤ eligibleLowMass hk e x ∧ eligibleLowMass hk e x ≤ 1 := by
  have hs := (eligibleCollect hk e 128).sum_prob x
  rw [Fintype.sum_prod_type] at hs
  simp only [Fintype.sum_bool] at hs
  constructor
  · exact Finset.sum_nonneg fun F _ => (eligibleCollect hk e 128).prob_nonneg x (F, true)
  · have hn := Finset.sum_nonneg (s := Finset.univ)
      (fun F _ => (eligibleCollect hk e 128).prob_nonneg x (F, false))
    dsimp [eligibleLowMass]
    rw [Finset.sum_add_distrib] at hs
    linarith

/-- On large eligible-active counts the low probability is at most `1/(s+1)`.
This is weaker than the verified search's inverse-square estimate and suffices
for all preparation and ZERO-verification charges. -/
theorem eligibleLowMass_high {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) (hs : 256 ≤ activeListCount e x) :
    eligibleLowMass hk e x ≤ 1 / ((activeListCount e x : ℝ) + 1) := by
  have h := eligibleCollect_low_probability hk e 128 x (by norm_num) hs
  norm_num at h
  apply h.trans
  have hs0 : (0 : ℝ) ≤ activeListCount e x := Nat.cast_nonneg _
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

/-- The weighted square-root count factor is uniformly bounded even at low counts. -/
theorem eligibleLowMass_root {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) :
    eligibleLowMass hk e x * Real.sqrt ((activeListCount e x : ℝ) + 1) ≤ 16 := by
  let s := activeListCount e x
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hroot := Real.sqrt_nonneg ((s : ℝ) + 1)
  by_cases hs : 256 ≤ s
  · have hm := eligibleLowMass_high hk e x hs
    have hr : Real.sqrt ((s : ℝ) + 1) ≤ s + 1 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith⟩
    have h := mul_le_mul_of_nonneg_right hm hroot
    have h' := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 1 / (s + 1))
    have he : 1 / ((s : ℝ) + 1) * (s + 1) = 1 := by field_simp
    change _ ≤ 16
    nlinarith
  · have hsR : (s : ℝ) + 1 ≤ 256 := by
      have hnat : s + 1 ≤ 256 := by omega
      exact_mod_cast hnat
    have hr : Real.sqrt ((s : ℝ) + 1) ≤ 16 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by norm_num, by norm_num; exact hsR⟩
    have hm := (eligibleLowMass_bounds hk e x).2
    have h := mul_le_mul_of_nonneg_right hm hroot
    nlinarith

/-- Multiplying by the count root exactly restores the total volume root. -/
theorem eligibleScale_mul_root {n k : ℕ} (e : Fin k → Fin n) (x : Fin n → LazyLetter) :
    Real.sqrt (((k : ℝ) + activeListVolume e x) / ((activeListCount e x : ℝ) + 1)) *
      Real.sqrt ((activeListCount e x : ℝ) + 1) =
        Real.sqrt ((k : ℝ) + activeListVolume e x) := by
  have hd : (0 : ℝ) < activeListCount e x + 1 := by positivity
  rw [Real.sqrt_div (by positivity), div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hd))]

/-- The enumeration itself has the desired inputwise eligible-count saving. -/
theorem eligibleCollect_cost_profile {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) :
    (eligibleCollect hk e 128).cost x ≤
      33554432 * Real.sqrt (((k : ℝ) + activeListVolume e x) /
        ((activeListCount e x : ℝ) + 1)) := by
  let s := activeListCount e x
  let V := activeListVolume e x
  let R := Real.sqrt (((k : ℝ) + V) / ((s : ℝ) + 1))
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hV0 : (0 : ℝ) ≤ V := Nat.cast_nonneg _
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have he := eligibleScale_mul_root e x
  change R * Real.sqrt ((s : ℝ) + 1) = Real.sqrt ((k : ℝ) + V) at he
  by_cases hs : 256 ≤ s
  · have hc := eligibleCollect_cost_high hk e 128 x (le_trans (by norm_num : 128 ≤ 256) hs)
    have ht : (0 : ℝ) < (s - 128 : ℕ) + 1 := by positivity
    have hsub : ((s - 128 : ℕ) : ℝ) = s - 128 := by rw [Nat.cast_sub (le_trans (by norm_num : 128 ≤ 256) hs)]; norm_num
    have hratio : (k : ℝ) / ((s - 128 : ℕ) + 1 : ℝ) ≤
        4 * (((k : ℝ) + V) / ((s : ℝ) + 1)) := by
      rw [show 4 * (((k : ℝ) + V) / ((s : ℝ) + 1)) =
        (4 * ((k : ℝ) + V)) / ((s : ℝ) + 1) by ring]
      apply (div_le_div_iff₀ ht (by positivity)).mpr
      rw [hsub]
      have hsR : (256 : ℝ) ≤ s := by exact_mod_cast hs
      nlinarith
    have hr := Real.sqrt_le_sqrt hratio
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hr
    norm_num at hr hc
    change _ ≤ 33554432 * R
    change _ ≤ 2 * R at hr
    nlinarith
  · have hc := eligibleCollect_cost_coarse hk e 128 x
    have hr : Real.sqrt ((s : ℝ) + 1) ≤ 16 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by norm_num, ?_⟩
      have h : (s : ℝ) + 1 ≤ 256 := by
        have hnat : s + 1 ≤ 256 := by omega
        exact_mod_cast hnat
      norm_num; exact h
    have hkV : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + V) :=
      Real.sqrt_le_sqrt (by linarith)
    have hh := mul_le_mul_of_nonneg_left hr hR
    norm_num at hc
    change _ ≤ 33554432 * R
    nlinarith

/-- Every supported low list has the same physical-volume cost, including
lists selected by an erroneous early search exit. -/
theorem eligibleLow_supported_cost {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) (o : Finset (Fin k) × Bool)
    (hp : (eligibleCollect hk e 128).prob x o ≠ 0) :
    (lowPairList (o.1.toList.map e)).cost x ≤
      7300000000 * Real.sqrt ((k : ℝ) + activeListVolume e x) := by
  obtain ⟨hv, hsize, _⟩ := eligibleCollect_support hk e 128 x o.1 o.2 hp
  have hc := lowPairList_cost_volume (o.1.toList.map e) x (activeListVolume e x) (by
    intro j hj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
    exact distance_le_activeListVolume e x a (hv a (Finset.mem_toList.mp ha)))
  simp only [List.length_map, Finset.length_toList] at hc
  have hl : (o.1.card : ℝ) ≤ 128 := by exact_mod_cast hsize
  have hroot : Real.sqrt (activeListVolume e x : ℝ) ≤
      Real.sqrt ((k : ℝ) + activeListVolume e x) := by
    apply Real.sqrt_le_sqrt
    have := Nat.cast_nonneg k (α := ℝ)
    linarith
  have hone : 1 ≤ Real.sqrt ((k : ℝ) + activeListVolume e x) := by
    apply Real.one_le_sqrt.mpr
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hV := Nat.cast_nonneg (activeListVolume e x) (α := ℝ)
    linarith
  have h := mul_le_mul_of_nonneg_right hl
    (by positivity : 0 ≤ 56623116 * Real.sqrt (activeListVolume e x : ℝ) + 2)
  nlinarith

/-- The complete actual separator has the inputwise expected physical-query
bound required for the volume-sensitive eligible-existence dual. -/
theorem eligibleSeparator_cost {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) :
    (eligibleSeparator hk e).cost x ≤
      200000000000 * Real.sqrt (((k : ℝ) + activeListVolume e x) /
        ((activeListCount e x : ℝ) + 1)) := by
  let P := eligibleCollect hk e 128
  let R := Real.sqrt (((k : ℝ) + activeListVolume e x) / ((activeListCount e x : ℝ) + 1))
  let D := Real.sqrt ((k : ℝ) + activeListVolume e x)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hlo : (∑ F, P.prob x (F, true) * (lowPairList (F.toList.map e)).cost x) ≤
      eligibleLowMass hk e x * (7300000000 * D) := by
    rw [eligibleLowMass, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro F _
    by_cases hp : P.prob x (F, true) = 0
    · change _ ≤ P.prob x (F, true) * _
      simp [hp]
    · exact mul_le_mul_of_nonneg_left (eligibleLow_supported_cost hk e x (F, true) hp)
        (P.prob_nonneg x (F, true))
  have hhi : (∑ F, P.prob x (F, false) * (eligibleHigh hk e).cost x) ≤ 120000000 * R := by
    by_cases hs : 0 < activeListCount e x
    · have hc := eligibleHigh_cost hk e x hs
      have hm : (∑ F, P.prob x (F, false)) ≤ 1 := by
        have h := P.sum_prob x
        rw [Fintype.sum_prod_type] at h
        simp only [Fintype.sum_bool, Finset.sum_add_distrib] at h
        have hn := (eligibleLowMass_bounds hk e x).1
        change 0 ≤ ∑ F, P.prob x (F, true) at hn
        linarith
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_left hc (Finset.sum_nonneg fun F _ => P.prob_nonneg x (F, false))).trans
        (by have h := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 120000000 * R); simpa using h)
    · have hz : activeListCount e x < 128 := by omega
      have hp (F : Finset (Fin k)) : P.prob x (F, false) = 0 := eligibleCollect_no_full hk e 128 x hz F
      simp only [hp, zero_mul, Finset.sum_const_zero]
      positivity
  have hm := eligibleLowMass_root hk e x
  have he := eligibleScale_mul_root e x
  change R * Real.sqrt ((activeListCount e x : ℝ) + 1) = D at he
  have hh := mul_le_mul_of_nonneg_left hm hR
  have hc := eligibleCollect_cost_profile hk e x
  rw [eligibleSeparator, bind_cost, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false, Finset.sum_add_distrib]
  change P.cost x + _ ≤ 200000000000 * R
  change P.cost x ≤ 33554432 * R at hc
  have hweighted : eligibleLowMass hk e x * D ≤ 16 * R := by
    calc
      _ = R * (eligibleLowMass hk e x * Real.sqrt ((activeListCount e x : ℝ) + 1)) := by rw [← he]; ring
      _ ≤ R * 16 := hh
      _ = _ := by ring
  nlinarith

end MonoidProduct.M2
