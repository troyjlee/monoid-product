import MonoidProduct.Dyck.M2.EligibleSeparatorCost
import MonoidProduct.Dyck.M2.EligibleValidity

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Probability-weighted physical verifier spans

Every emitted pair and split is charged, including nonnearest successors on
error paths. ZERO is charged separately by its actual rare low-branch mass.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

/-- Square-root physical width of pair and split labels, zero on other labels. -/
noncomputable def eligiblePairScale {n : ℕ} : EligibleLabel n → ℝ
  | .pair i j _ => Real.sqrt (pairWidth i j : ℝ)
  | .split i j => Real.sqrt (pairWidth i j : ℝ)
  | _ => 0

/-- Pair-span charges are nonnegative. -/
theorem eligiblePairScale_nonneg {n : ℕ} (p : EligibleLabel n) : 0 ≤ eligiblePairScale p := by
  cases p <;> simp only [eligiblePairScale] <;> positivity

/-- Physical classification cannot increase the source endpoint span. -/
theorem classifyEligible_pairScale {n : ℕ} (i j : Fin n) (a b : LazyLetter) :
    eligiblePairScale (classifyEligible i j a b) ≤ Real.sqrt (pairWidth i j : ℝ) := by
  unfold classifyEligible
  split_ifs
  · cases a <;> cases b <;> simp only [eligiblePairScale]
    · positivity
    · positivity
    · positivity
    · split_ifs <;> simp [eligiblePairScale]
  · exact Real.sqrt_nonneg _

/-- Exact endpoint reads retain the deterministic classification span. -/
theorem classifyPreparation_pairScale {n : ℕ} (i j : Fin n) (x : Fin n → LazyLetter) :
    prepExpectation (classifyPreparation i j) x eligiblePairScale ≤
      Real.sqrt (pairWidth i j : ℝ) := by
  unfold prepExpectation
  simp only [classifyPreparation_prob, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
  simpa using classifyEligible_pairScale i j (x i) (x j)

/-- The expected verifier span includes every incorrect nonnearest successor. -/
theorem eligibleAfterPivot_pairScale {n : ℕ} (i : Fin n) (x : Fin n → LazyLetter) :
    prepExpectation (eligibleAfterPivot i) x eligiblePairScale ≤
      20 * Real.sqrt (successorDistance x i : ℝ) := by
  rw [eligibleAfterPivot, prepExpectation_bind, Fintype.sum_option]
  simp only [prepExpectation_pure, eligiblePairScale, mul_zero, zero_add]
  apply le_trans _ (physicalSuccessor_pairReward i x)
  unfold SuccessorWindows.pairReward
  apply Finset.sum_le_sum
  intro j _
  by_cases hp : (physicalSuccessor i).prob x (some j) = 0
  · simp [hp]
  · have hij := (physicalSuccessor_verified i j x hp).1
    have hw : pairWidth i j = j.val - (i.val + 1) + 2 := by
      dsimp [pairWidth]
      change i.val < j.val at hij
      omega
    rw [← hw]
    exact mul_le_mul_of_nonneg_left (classifyPreparation_pairScale i j x)
      ((physicalSuccessor i).prob_nonneg x (some j))

/-- The low list's all-output span charge is bounded by the sum of its actual
successor scales, without conditioning on correctness. -/
theorem lowPairList_pairScale {n : ℕ} (xs : List (Fin n)) (x : Fin n → LazyLetter)
    (V : ℕ) (hV : ∀ i ∈ xs, successorDistance x i ≤ V) :
    prepExpectation (lowPairList xs) x eligiblePairScale ≤
      (xs.length : ℝ) * (20 * Real.sqrt (V : ℝ)) := by
  induction xs with
  | nil => simp [lowPairList, prepExpectation_pure, eligiblePairScale]
  | cons i xs ih =>
    have ht := ih (fun j hj => hV j (by simp [hj]))
    have ht0 : 0 ≤ prepExpectation (lowPairList xs) x eligiblePairScale :=
      Finset.sum_nonneg fun p _ => mul_nonneg ((lowPairList xs).prob_nonneg x p)
        (eligiblePairScale_nonneg p)
    have hc := (eligibleAfterPivot_pairScale i x).trans (show
        20 * Real.sqrt (successorDistance x i : ℝ) ≤ 20 * Real.sqrt (V : ℝ) by
      gcongr
      exact_mod_cast hV i (by simp))
    rw [lowPairList, prepExpectation_bind]
    have h : (∑ p, (eligibleAfterPivot i).prob x p *
        prepExpectation (if p.isPair then Preparation.pure p else lowPairList xs) x eligiblePairScale) ≤
        prepExpectation (eligibleAfterPivot i) x eligiblePairScale +
          prepExpectation (lowPairList xs) x eligiblePairScale := by
      calc
        _ ≤ ∑ p, (eligibleAfterPivot i).prob x p *
            (eligiblePairScale p + prepExpectation (lowPairList xs) x eligiblePairScale) := by
          apply Finset.sum_le_sum
          intro p _
          apply mul_le_mul_of_nonneg_left _ ((eligibleAfterPivot i).prob_nonneg x p)
          split_ifs
          · rw [prepExpectation_pure]; linarith
          · linarith [eligiblePairScale_nonneg p]
        _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_prob, one_mul]
          rfl
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- The fresh high-branch pivot has a volume-sensitive all-output verifier charge. -/
theorem eligibleHigh_pairScale {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) (hs : 0 < activeListCount e x) :
    prepExpectation (eligibleHigh hk e) x eligiblePairScale ≤
      20 * Real.sqrt ((activeListVolume e x : ℝ) / activeListCount e x) := by
  rw [eligibleHigh, prepExpectation_bind, Fintype.sum_option]
  simp only [prepExpectation_pure, eligiblePairScale, mul_zero, zero_add]
  calc
    _ ≤ ∑ i, (eligibleStep hk e ∅).prob x (some i) *
        (20 * Real.sqrt (successorDistance x (e i) : ℝ)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (eligibleAfterPivot_pairScale (e i) x)
        ((eligibleStep hk e ∅).prob_nonneg x (some i))
    _ = 20 * ∑ i, (eligibleStep hk e ∅).prob x (some i) *
        Real.sqrt (successorDistance x (e i) : ℝ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (eligiblePivot_root_average hk e x hs) (by norm_num)

/-- A positive eligible-active count converts the mean-gap scale to the
inductive preparation scale, with an absolute factor two. -/
theorem eligibleMeanVolume_scale {n k : ℕ} (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) (hs : 0 < activeListCount e x) :
    Real.sqrt ((activeListVolume e x : ℝ) / activeListCount e x) ≤
      2 * Real.sqrt (((k : ℝ) + activeListVolume e x) / ((activeListCount e x : ℝ) + 1)) := by
  let s := activeListCount e x
  let V := activeListVolume e x
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hV0 : (0 : ℝ) ≤ V := Nat.cast_nonneg _
  have hratio : (V : ℝ) / s ≤ 4 * (((k : ℝ) + V) / ((s : ℝ) + 1)) := by
    rw [show 4 * (((k : ℝ) + V) / ((s : ℝ) + 1)) =
      (4 * ((k : ℝ) + V)) / ((s : ℝ) + 1) by ring]
    apply (div_le_div_iff₀ hs0 (by positivity)).mpr
    nlinarith
  have h := Real.sqrt_le_sqrt hratio
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at h
  have hfour : Real.sqrt (4 : ℝ) = 2 := by norm_num
  rw [hfour] at h
  exact h

/-- A general expected readout bound for the actual low/high branching law. -/
theorem eligibleSeparator_expectation_le {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) (f : EligibleLabel n → ℝ) {B H : ℝ}
    (hH : 0 ≤ H)
    (hlo : ∀ F b, (eligibleCollect hk e 128).prob x (F, b) ≠ 0 →
      prepExpectation (lowPairList (F.toList.map e)) x f ≤ B)
    (hhi : 0 < activeListCount e x → prepExpectation (eligibleHigh hk e) x f ≤ H) :
    prepExpectation (eligibleSeparator hk e) x f ≤ eligibleLowMass hk e x * B + H := by
  let P := eligibleCollect hk e 128
  have hl : (∑ F, P.prob x (F, true) * prepExpectation (lowPairList (F.toList.map e)) x f) ≤
      eligibleLowMass hk e x * B := by
    rw [eligibleLowMass, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro F _
    by_cases hp : P.prob x (F, true) = 0
    · change _ ≤ P.prob x (F, true) * B
      simp [hp]
    · exact mul_le_mul_of_nonneg_left (hlo F true hp) (P.prob_nonneg x (F, true))
  have hh : (∑ F, P.prob x (F, false) * prepExpectation (eligibleHigh hk e) x f) ≤ H := by
    by_cases hs : 0 < activeListCount e x
    · have hm : (∑ F, P.prob x (F, false)) ≤ 1 := by
        have ht := P.sum_prob x
        rw [Fintype.sum_prod_type] at ht
        simp only [Fintype.sum_bool, Finset.sum_add_distrib] at ht
        have hn := (eligibleLowMass_bounds hk e x).1
        change 0 ≤ ∑ F, P.prob x (F, true) at hn
        linarith
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_left (hhi hs)
        (Finset.sum_nonneg fun F _ => P.prob_nonneg x (F, false))).trans
        (by have h := mul_le_mul_of_nonneg_right hm hH; simpa using h)
    · have hp (F : Finset (Fin k)) : P.prob x (F, false) = 0 :=
        eligibleCollect_no_full hk e 128 x (by omega) F
      simp only [hp, zero_mul, Finset.sum_const_zero]
      exact hH
  rw [eligibleSeparator, prepExpectation_bind, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, Finset.sum_add_distrib]
  exact add_le_add hl hh

/-- The complete separator's all-output pair/split verification span is at the
same inputwise count/volume scale as its actual preparation cost. -/
theorem eligibleSeparator_pairScale {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) :
    prepExpectation (eligibleSeparator hk e) x eligiblePairScale ≤
      41000 * Real.sqrt (((k : ℝ) + activeListVolume e x) / ((activeListCount e x : ℝ) + 1)) := by
  let R := Real.sqrt (((k : ℝ) + activeListVolume e x) / ((activeListCount e x : ℝ) + 1))
  let D := Real.sqrt ((k : ℝ) + activeListVolume e x)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hlo : ∀ F b, (eligibleCollect hk e 128).prob x (F, b) ≠ 0 →
      prepExpectation (lowPairList (F.toList.map e)) x eligiblePairScale ≤ 2560 * D := by
    intro F b hp
    obtain ⟨hv, hc, _⟩ := eligibleCollect_support hk e 128 x F b hp
    have ht := lowPairList_pairScale (F.toList.map e) x (activeListVolume e x) (by
      intro i hi
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
      exact distance_le_activeListVolume e x a (hv a (Finset.mem_toList.mp ha)))
    simp only [List.length_map, Finset.length_toList] at ht
    have hcR : (F.card : ℝ) ≤ 128 := by exact_mod_cast hc
    have hroot : Real.sqrt (activeListVolume e x : ℝ) ≤ D := by
      apply Real.sqrt_le_sqrt
      have := Nat.cast_nonneg k (α := ℝ)
      linarith
    have hm := mul_le_mul_of_nonneg_right hcR
      (by positivity : 0 ≤ 20 * Real.sqrt (activeListVolume e x : ℝ))
    nlinarith
  have hhi (hs : 0 < activeListCount e x) :
      prepExpectation (eligibleHigh hk e) x eligiblePairScale ≤ 40 * R := by
    have h := eligibleHigh_pairScale hk e x hs
    have hr := eligibleMeanVolume_scale e x hs
    change _ ≤ 2 * R at hr
    linarith
  have h := eligibleSeparator_expectation_le hk e x eligiblePairScale
    (by positivity : 0 ≤ 40 * R) hlo hhi
  have hm := mul_le_mul_of_nonneg_left (eligibleLowMass_root hk e x) hR
  have he := eligibleScale_mul_root e x
  change R * Real.sqrt ((activeListCount e x : ℝ) + 1) = D at he
  have hw : eligibleLowMass hk e x * D ≤ 16 * R := by
    calc
      _ = R * (eligibleLowMass hk e x * Real.sqrt ((activeListCount e x : ℝ) + 1)) := by rw [← he]; ring
      _ ≤ R * 16 := hm
      _ = _ := by ring
  change _ ≤ 41000 * R
  nlinarith

/-- Endpoint classification never fabricates a ZERO label. -/
theorem classifyPreparation_no_zero {n : ℕ} (i j : Fin n) (x : Fin n → LazyLetter) :
    (classifyPreparation i j).prob x .zero = 0 := by
  rw [classifyPreparation_prob]
  have hne : classifyEligible i j (x i) (x j) ≠ .zero := by
    unfold classifyEligible
    split_ifs
    · cases x i <;> cases x j <;> simp
      split_ifs <;> simp
    · simp
  simp [hne]

/-- ZERO is impossible in the actual high branch. -/
theorem eligibleHigh_no_zero {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) : (eligibleHigh hk e).prob x .zero = 0 := by
  have hafter (i : Fin n) : (eligibleAfterPivot i).prob x .zero = 0 := by
    rw [eligibleAfterPivot, bind_prob, Fintype.sum_option]
    simp only [pure_prob, reduceCtorEq, ite_false, mul_zero, classifyPreparation_no_zero,
      Finset.sum_const_zero, add_zero]
  rw [eligibleHigh, bind_prob, Fintype.sum_option]
  simp only [pure_prob, reduceCtorEq, ite_false, mul_zero, hafter, Finset.sum_const_zero, add_zero]

/-- Every ZERO output, valid or invalid, is charged by the actual low-branch probability. -/
theorem eligibleSeparator_zero_mass {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) :
    (eligibleSeparator hk e).prob x .zero ≤ eligibleLowMass hk e x := by
  rw [eligibleSeparator, bind_prob, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, eligibleHigh_no_zero,
    mul_zero, add_zero]
  apply Finset.sum_le_sum
  intro F _
  exact (mul_le_mul_of_nonneg_left ((lowPairList (F.toList.map e)).prob_le_one x .zero)
    ((eligibleCollect hk e 128).prob_nonneg x (F, true))).trans_eq (mul_one _)

end MonoidProduct.M2
