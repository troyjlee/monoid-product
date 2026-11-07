import MonoidProduct.Dyck.M2.EligibleFinder

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual query plus all-output verifier-span accounting for the shrinking finder -/
namespace MonoidProduct.M2
open MonoidProduct.Infix MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

/-- Expected physical queries plus the probability-weighted span of every returned pair. -/
noncomputable def finderWork {n : ℕ} (P : Preparation (Fin n) LazyLetter (EligibleLabel n))
    (x : M2Word n) : ℝ := P.cost x + prepExpectation P x eligiblePairScale

/-- Actual finder work is nonnegative on every source input. -/
theorem finderWork_nonneg {n : ℕ} (P : Preparation (Fin n) LazyLetter (EligibleLabel n))
    (x : M2Word n) : 0 ≤ finderWork P x := add_nonneg (P.cost_nonneg x)
  (Finset.sum_nonneg fun p _ => mul_nonneg (P.prob_nonneg x p) (eligiblePairScale_nonneg p))

/-- Exact adaptive work accounting charges the intermediate query cost and the actual
conditional final-output work, without dropping erroneous histories. -/
theorem finderWork_bind {n : ℕ} {O : Type} [Fintype O] [DecidableEq O]
    (P : Preparation (Fin n) LazyLetter O)
    (Q : O → Preparation (Fin n) LazyLetter (EligibleLabel n)) (x : M2Word n) :
    finderWork (P.bind Q) x = P.cost x + ∑ o, P.prob x o * finderWork (Q o) x := by
  simp only [finderWork, bind_cost, prepExpectation_bind, mul_add, Finset.sum_add_distrib]
  ring

/-- A supported-branch work cap suffices; zero-probability malformed branches are irrelevant. -/
theorem finderWork_bind_le {n : ℕ} {O : Type} [Fintype O] [DecidableEq O]
    (P : Preparation (Fin n) LazyLetter O)
    (Q : O → Preparation (Fin n) LazyLetter (EligibleLabel n)) (x : M2Word n)
    (C : ℝ) (hC : ∀ o, 0 < P.prob x o → finderWork (Q o) x ≤ C) :
    finderWork (P.bind Q) x ≤ P.cost x + C := by
  rw [finderWork_bind]
  exact add_le_add le_rfl (prepExpectation_le_of_support P x (fun o => finderWork (Q o) x) C hC)

/-- A pure label has no query cost and only its final span charge. -/
theorem finderWork_pure {n : ℕ} (p : EligibleLabel n) (x : M2Word n) :
    finderWork (Preparation.pure p) x = eligiblePairScale p := by
  rw [finderWork, prepExpectation_pure]
  change 0 + _ = _
  ring

/-- Stopping on a reported pair charges its actual span; all other labels may continue
at a common work cap. -/
theorem finderWork_stop_pair {n : ℕ}
    (P Q : Preparation (Fin n) LazyLetter (EligibleLabel n)) (x : M2Word n) :
    finderWork (P.bind fun p => if p.isPair then Preparation.pure p else Q) x ≤
      finderWork P x + finderWork Q x := by
  rw [finderWork_bind]
  have hs : (∑ p, P.prob x p * finderWork
      (if p.isPair then Preparation.pure p else Q) x) ≤
      ∑ p, P.prob x p * (eligiblePairScale p + finderWork Q x) := by
    apply Finset.sum_le_sum
    intro p _
    apply mul_le_mul_of_nonneg_left _ (P.prob_nonneg x p)
    split_ifs
    · rw [finderWork_pure]
      exact le_add_of_nonneg_right (finderWork_nonneg Q x)
    · exact le_add_of_nonneg_left (eligiblePairScale_nonneg p)
  have he : (∑ p, P.prob x p * (eligiblePairScale p + finderWork Q x)) =
      prepExpectation P x eligiblePairScale + finderWork Q x := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_prob, one_mul,
      prepExpectation]
  rw [he] at hs
  change P.cost x + _ ≤ (P.cost x + prepExpectation P x eligiblePairScale) + finderWork Q x
  linarith

/-- Pivot authentication removes every successor-span charge on an idle pivot. -/
theorem finderAfterPivot_pairScale_eq {n : ℕ} (t : ℕ) (i : Fin n) (x : M2Word n) :
    prepExpectation (finderAfterPivot t i) x eligiblePairScale =
      if x i = none then 0 else prepExpectation (finderAfterPivotRaw t i) x eligiblePairScale := by
  rw [finderAfterPivot, prepExpectation_bind]
  simp only [readPhysical_prob, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  split_ifs <;> simp [prepExpectation_pure, eligiblePairScale]

/-- Every eligible base pivot has an all-input combined query/span cap after physical authentication. -/
theorem finderAfterPivot_work_volume {n : ℕ} (t : ℕ) (i : Fin n) (x : M2Word n) (V : ℕ)
    (hV : x i ≠ none → successorDistance x i ≤ V) :
    finderWork (finderAfterPivot t i) x ≤
      3 + (t + 1 : ℕ) * (56623136 * Real.sqrt (V : ℝ)) := by
  rw [finderWork, finderAfterPivot_cost_eq, finderAfterPivot_pairScale_eq]
  split_ifs with hi
  · have hp : 0 ≤ (t + 1 : ℕ) * (56623136 * Real.sqrt (V : ℝ)) := by positivity
    linarith
  · have hc := finderAfterPivotRaw_cost t i x
    have hr := finderAfterPivotRaw_pairScale t i x
    have hs := Real.sqrt_le_sqrt (show (successorDistance x i : ℝ) ≤ V by exact_mod_cast hV hi)
    have hh := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (t + 1))
    nlinarith

/-- The entire base scan charges all output spans, on all source inputs. -/
theorem finderBase_work_volume {n : ℕ} (t : ℕ) (xs : List (Fin n)) (x : M2Word n)
    (V : ℕ) (hV : ∀ i ∈ xs, x i ≠ none → successorDistance x i ≤ V) :
    finderWork (finderBase t xs) x ≤
      xs.length * (3 + (t + 1 : ℕ) * (56623136 * Real.sqrt (V : ℝ))) := by
  induction xs with
  | nil => simp [finderBase, finderWork_pure, eligiblePairScale]
  | cons i xs ih =>
      have hc := finderAfterPivot_work_volume t i x V (hV i (by simp))
      have ht := ih (fun j hj => hV j (by simp [hj]))
      have hs := finderWork_stop_pair (finderAfterPivot t i) (finderBase t xs) x
      change finderWork ((finderAfterPivot t i).bind _) x ≤ _
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hc ht hs ⊢
      nlinarith

/-- Physical translation preserves every reported endpoint width, including incorrect pairs. -/
theorem eligiblePairScale_window_map {n : ℕ} (J : Window) (hhi : J.hi ≤ n)
    (p : EligibleLabel J.length) : eligiblePairScale (p.map (windowEmb J hhi)) = eligiblePairScale p := by
  cases p <;> simp only [EligibleLabel.map, eligiblePairScale, pairWidth, windowEmb_val]
  all_goals congr 2 <;> omega

/-- Exact query and verifier-span work survives public physical-coordinate lifting. -/
theorem finderWork_lift {n : ℕ} (J : Window) (hhi : J.hi ≤ n)
    (P : Preparation (Fin J.length) LazyLetter (EligibleLabel J.length)) (x : M2Word n) :
    finderWork (finderLift J hhi P) x = finderWork P (physicalWindowWord (extendWord x) J) := by
  rw [finderWork, finderLift_cost]
  congr 1
  rw [finderLift, prepExpectation_relabel]
  simp only [prepExpectation, Function.comp_apply, eligiblePairScale_window_map, pullback_prob,
    ← physicalWindowWord_comp]

/-- Any authenticated source-host pivot has distance at most the minimum of host size and eligible volume. -/
theorem eligibleFinder_host_pivot_distance {n : ℕ} (x : M2Word n) (S : Finset ℕ)
    (i : Fin n) (hi : i.val ∈ S) (ha : x i ≠ none) :
    successorDistance x i ≤ min n (localVolume x (hostWindow n) S) := by
  apply le_min
  · unfold successorDistance
    have := (nextCoordinate_spec x i).2.1
    omega
  · exact successorDistance_le_volume x S i hi ha

end MonoidProduct.M2
