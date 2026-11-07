import MonoidProduct.Dyck.M2.EligibleFinderRightmost
import MonoidProduct.Dyck.M2.EligibleVerifierCharge
import MonoidProduct.Dyck.M2.EligibleLowProgress

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Authenticated amplified pivot checks and bounded base-case scans -/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

/-- Actual amplified successor search followed by two exact endpoint queries. -/
noncomputable def finderAfterPivotRaw {n : ℕ} (t : ℕ) (i : Fin n) :
    Preparation (Fin n) LazyLetter (EligibleLabel n) :=
  (finderSuccessor t i).bind fun o => match o with
    | none => Preparation.pure .fail
    | some j => classifyPreparation i j

/-- The raw amplified check agrees with its canonical successor classification. -/
theorem finderAfterPivotRaw_correct {n : ℕ} (t : ℕ) (i : Fin n) (x : M2Word n) :
    1 - (1 / 6561 : ℝ) ^ (t + 1) ≤
      (finderAfterPivotRaw t i).prob x (canonicalEligibleLabel x i) := by
  by_cases hn : nextCoordinate x i < n
  · let j : Fin n := ⟨nextCoordinate x i, hn⟩
    have hP := finderSuccessor_correct t i j x rfl
    have hQ : 1 - (0 : ℝ) ≤ (classifyPreparation i j).prob x
        (classifyEligible i j (x i) (x j)) := by simp [classifyPreparation_prob]
    have h := bind_correct_of_label (finderSuccessor t i)
      (fun o => match o with | none => Preparation.pure .fail | some j => classifyPreparation i j)
      x (some j) (classifyEligible i j (x i) (x j)) (by norm_num : (0 : ℝ) ≤ 0) hP hQ
    simpa only [sub_zero, canonicalEligibleLabel, dite_eq_left hn, finderAfterPivotRaw, j] using h
  · have he : nextCoordinate x i = n := by have := (nextCoordinate_spec x i).2.1; omega
    have hP : 1 - (0 : ℝ) ≤ (finderSuccessor t i).prob x none := by
      rw [finderSuccessor_empty t i x he]; norm_num
    have hQ : 1 - (0 : ℝ) ≤ (Preparation.pure (EligibleLabel.fail (n := n))).prob x .fail := by
      simp [pure_prob]
    have h := bind_correct_of_label (finderSuccessor t i)
      (fun o => match o with | none => Preparation.pure .fail | some j => classifyPreparation i j)
      x none .fail (by norm_num : (0 : ℝ) ≤ 0) hP hQ
    have hnon : 0 ≤ (1 / 6561 : ℝ) ^ (t + 1) := by positivity
    simp only [sub_zero] at h
    simp only [canonicalEligibleLabel, dite_eq_right hn]
    change 1 ≤ (finderAfterPivotRaw t i).prob x .fail at h
    linarith

/-- Raw classification adds only two exact endpoint queries. -/
theorem finderAfterPivotRaw_cost {n : ℕ} (t : ℕ) (i : Fin n) (x : M2Word n) :
    (finderAfterPivotRaw t i).cost x ≤
      (t + 1 : ℕ) * (56623116 * Real.sqrt (successorDistance x i : ℝ)) + 2 := by
  apply bind_cost_le (finderSuccessor t i)
  · exact finderSuccessor_cost t i x
  · intro o
    cases o with
    | none => change (0 : ℝ) ≤ 2; norm_num
    | some j => rw [classifyPreparation_cost]

/-- Every raw output, including erroneous nonminimum pairs, is charged at the actual pivot scale. -/
theorem finderAfterPivotRaw_pairScale {n : ℕ} (t : ℕ) (i : Fin n) (x : M2Word n) :
    prepExpectation (finderAfterPivotRaw t i) x eligiblePairScale ≤
      (t + 1 : ℕ) * (20 * Real.sqrt (successorDistance x i : ℝ)) := by
  rw [finderAfterPivotRaw, prepExpectation_bind, Fintype.sum_option]
  simp only [prepExpectation_pure, eligiblePairScale, mul_zero, zero_add]
  apply le_trans _ (finderSuccessor_pairReward t i x)
  unfold SuccessorWindows.pairReward
  apply Finset.sum_le_sum
  intro j _
  by_cases hp : (finderSuccessor t i).prob x (some j) = 0
  · simp [hp]
  · have hij := (finderSuccessor_verified t i j x
      (lt_of_le_of_ne ((finderSuccessor t i).prob_nonneg x _) (Ne.symm hp))).1
    have hw : pairWidth i j = j.val - (i.val + 1) + 2 := by
      dsimp [pairWidth]
      change i.val < j.val at hij
      omega
    rw [← hw]
    exact mul_le_mul_of_nonneg_left (classifyPreparation_pairScale i j x)
      ((finderSuccessor t i).prob_nonneg x (some j))

/-- Authenticate the pivot before starting any physical successor search. -/
noncomputable def finderAfterPivot {n : ℕ} (t : ℕ) (i : Fin n) :
    Preparation (Fin n) LazyLetter (EligibleLabel n) :=
  (readPhysical i).bind fun a => if a = none then Preparation.pure .fail else finderAfterPivotRaw t i

/-- The authenticated check's actual measured law has no successor work on idle pivots. -/
theorem finderAfterPivot_prob {n : ℕ} (t : ℕ) (i : Fin n) (x : M2Word n) (p : EligibleLabel n) :
    (finderAfterPivot t i).prob x p =
      (if x i = none then Preparation.pure .fail else finderAfterPivotRaw t i).prob x p := by
  rw [finderAfterPivot, bind_prob]
  simp only [readPhysical_prob, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
  simp

/-- Idle pivots have a canonical failure classification. -/
theorem canonicalEligibleLabel_idle {n : ℕ} (x : M2Word n) (i : Fin n) (hi : x i = none) :
    canonicalEligibleLabel x i = .fail := by
  unfold canonicalEligibleLabel
  split_ifs <;> simp [classifyEligible, hi]

/-- Authentication preserves the exponentially accurate canonical successor specification. -/
theorem finderAfterPivot_correct {n : ℕ} (t : ℕ) (i : Fin n) (x : M2Word n) :
    1 - (1 / 6561 : ℝ) ^ (t + 1) ≤
      (finderAfterPivot t i).prob x (canonicalEligibleLabel x i) := by
  rw [finderAfterPivot_prob]
  split_ifs with hi
  · rw [canonicalEligibleLabel_idle x i hi, pure_prob]
    simp only [ite_true]
    have hnon : 0 ≤ (1 / 6561 : ℝ) ^ (t + 1) := by positivity
    linarith
  · exact finderAfterPivotRaw_correct t i x

/-- The exact actual expected cost separates authentication from active-pivot continuation. -/
theorem finderAfterPivot_cost_eq {n : ℕ} (t : ℕ) (i : Fin n) (x : M2Word n) :
    (finderAfterPivot t i).cost x = 1 +
      if x i = none then 0 else (finderAfterPivotRaw t i).cost x := by
  rw [finderAfterPivot, bind_cost, readPhysical_cost]
  simp only [readPhysical_prob, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  split_ifs <;> rfl

/-- An arbitrary authenticated pivot has a uniform physical-volume cost cap. -/
theorem finderAfterPivot_cost_volume {n : ℕ} (t : ℕ) (i : Fin n) (x : M2Word n) (V : ℕ)
    (hV : x i ≠ none → successorDistance x i ≤ V) :
    (finderAfterPivot t i).cost x ≤ 3 + (t + 1 : ℕ) * (56623116 * Real.sqrt (V : ℝ)) := by
  rw [finderAfterPivot_cost_eq]
  split_ifs with hi
  · have hh : 0 ≤ (t + 1 : ℕ) * (56623116 * Real.sqrt (V : ℝ)) := by positivity
    linarith
  · have hc := finderAfterPivotRaw_cost t i x
    have hs := Real.sqrt_le_sqrt (show (successorDistance x i : ℝ) ≤ V by exact_mod_cast hV hi)
    have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ (t + 1 : ℕ) * (56623116 : ℝ) by positivity)
    nlinarith

/-- The bounded base case checks every public eligible pivot and stops only on a reported pair. -/
noncomputable def finderBase {n : ℕ} (t : ℕ) : List (Fin n) →
    Preparation (Fin n) LazyLetter (EligibleLabel n)
  | [] => Preparation.pure .zero
  | i :: xs => (finderAfterPivot t i).bind fun o =>
      if o.isPair then Preparation.pure o else finderBase t xs

/-- At most one amplified successor error is charged for every base-case pivot. -/
theorem finderBase_correct {n : ℕ} (t : ℕ) (xs : List (Fin n)) (x : M2Word n) :
    1 - xs.length * (1 / 6561 : ℝ) ^ (t + 1) ≤
      (finderBase t xs).prob x (canonicalLowLabel x xs) := by
  induction xs with
  | nil => simp [finderBase, canonicalLowLabel, pure_prob]
  | cons i xs ih =>
      let o := canonicalEligibleLabel x i
      let Q : EligibleLabel n → Preparation (Fin n) LazyLetter (EligibleLabel n) :=
        fun a => if a.isPair then Preparation.pure a else finderBase t xs
      have hQ : 1 - xs.length * (1 / 6561 : ℝ) ^ (t + 1) ≤
          (Q o).prob x (canonicalLowLabel x (i :: xs)) := by
        by_cases ho : o.isPair = true
        · simp only [Q, canonicalLowLabel, show (canonicalEligibleLabel x i).isPair = true from ho,
            ho, ite_true, pure_prob, o, ite_eq_left rfl]
          have hn : 0 ≤ (xs.length : ℝ) * (1 / 6561 : ℝ) ^ (t + 1) := by positivity
          linarith
        · have hf : o.isPair = false := Bool.eq_false_of_not_eq_true ho
          simpa [Q, canonicalLowLabel,
            show (canonicalEligibleLabel x i).isPair = false from hf, hf] using ih
      have h := bind_correct_of_label (finderAfterPivot t i) Q x o
        (canonicalLowLabel x (i :: xs)) (by positivity : 0 ≤
          (xs.length : ℝ) * (1 / 6561 : ℝ) ^ (t + 1)) (finderAfterPivot_correct t i x) hQ
      change _ ≤ ((finderAfterPivot t i).bind Q).prob x (canonicalLowLabel x (i :: xs))
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- The base scan's expected work is bounded on every input, not only correct paths. -/
theorem finderBase_cost_volume {n : ℕ} (t : ℕ) (xs : List (Fin n)) (x : M2Word n)
    (V : ℕ) (hV : ∀ i ∈ xs, x i ≠ none → successorDistance x i ≤ V) :
    (finderBase t xs).cost x ≤
      xs.length * (3 + (t + 1 : ℕ) * (56623116 * Real.sqrt (V : ℝ))) := by
  induction xs with
  | nil => simp [finderBase, Preparation.pure]
  | cons i xs ih =>
      have hc := finderAfterPivot_cost_volume t i x V (hV i (by simp))
      have ht := ih (fun j hj => hV j (by simp [hj]))
      have h := bind_cost_le
        (D := xs.length * (3 + (t + 1 : ℕ) * (56623116 * Real.sqrt (V : ℝ))))
        (finderAfterPivot t i)
        (fun o => if o.isPair then Preparation.pure o else finderBase t xs) x hc (by
          intro o
          split_ifs
          · change (0 : ℝ) ≤ (xs.length : ℝ) * _; positivity
          · exact ht)
      change ((finderAfterPivot t i).bind _).cost x ≤ _
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h ⊢
      nlinarith

end MonoidProduct.M2
