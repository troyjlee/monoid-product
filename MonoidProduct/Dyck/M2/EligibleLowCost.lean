import MonoidProduct.Dyck.M2.EligibleLowTotal

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Inputwise volume cost of the total ZERO verifier

All erroneous enumeration paths remain charged using their physically
verified active starts. The exactification bound applies to this one total
algorithm, not to a separately chosen algorithm for each input.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion
open scoped Matrix

/-- Sum of actual outgoing gaps over active entries of the public eligible list. -/
noncomputable def activeListVolume {n k : ℕ} (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) : ℕ :=
  ∑ i, if x (e i) ≠ none then successorDistance x (e i) else 0

/-- Every authenticated eligible-active start is charged within the list volume. -/
theorem distance_le_activeListVolume {n k : ℕ} (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) (i : Fin k) (hi : x (e i) ≠ none) :
    successorDistance x (e i) ≤ activeListVolume e x := by
  have h := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) =>
    Nat.zero_le (if x (e j) ≠ none then successorDistance x (e j) else 0)) (Finset.mem_univ i)
  simpa only [if_pos hi, activeListVolume] using h

/-- A list of starts with distance at most `V` has the all-error-path expected
cost obtained by charging every check. -/
theorem checkResetList_cost_volume {n : ℕ} (xs : List (Fin n)) (x : Fin n → LazyLetter)
    (V : ℕ) (hV : ∀ i ∈ xs, successorDistance x i ≤ V) :
    (checkResetList xs).cost x ≤
      (xs.length : ℝ) * (56623116 * Real.sqrt (V : ℝ) + 2) := by
  induction xs with
  | nil => simp [checkResetList, Preparation.pure]
  | cons i xs ih =>
    have hc := (checkReset_cost i x).trans (show
        56623116 * Real.sqrt (successorDistance x i : ℝ) + 2 ≤
        56623116 * Real.sqrt (V : ℝ) + 2 by
      gcongr
      exact_mod_cast hV i (by simp))
    have ht := ih (fun j hj => hV j (by simp [hj]))
    have h := bind_cost_le (checkReset i)
      (fun b => (checkResetList xs).relabel (fun c => b || c)) x hc (fun _ => ht)
    change _ ≤ _ at h
    simp only [checkResetList, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- Every supported enumeration outcome obeys the same volume-cost bound,
including incomplete lists and an erroneously selected low branch. -/
theorem lowListContinuation_cost {n k : ℕ} (hk : 0 < k) (M : ℕ) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) (o : Finset (Fin k) × Bool)
    (hp : (eligibleCollect hk e M).prob x o ≠ 0) :
    (lowListContinuation M e o).cost x ≤
      (M : ℝ) * (56623116 * Real.sqrt (activeListVolume e x : ℝ) + 2) := by
  obtain ⟨hv, hsize, _⟩ := eligibleCollect_support hk e M x o.1 o.2 hp
  unfold lowListContinuation
  split_ifs with hsmall
  · have h := checkResetList_cost_volume (o.1.toList.map e) x (activeListVolume e x) (by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
      exact distance_le_activeListVolume e x i (hv i (Finset.mem_toList.mp hi)))
    have hlen : ((o.1.toList.map e).length : ℝ) ≤ M := by
      simpa only [List.length_map, Finset.length_toList] using
        (show (o.1.card : ℝ) ≤ M by exact_mod_cast hsize)
    exact h.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
  · change (0 : ℝ) ≤ _
    positivity

/-- The total ZERO verifier has pointwise expected physical cost
`O_M(sqrt(k+V))`, including inputs outside its accepting condition. -/
theorem lowListAlgorithm_cost {n k : ℕ} (hk : 0 < k) (M : ℕ) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) :
    (lowListAlgorithm hk M e).cost x ≤
      56631310 * M * Real.sqrt ((k : ℝ) + activeListVolume e x) := by
  rw [lowListAlgorithm, bind_cost]
  have htail : (∑ o, (eligibleCollect hk e M).prob x o * (lowListContinuation M e o).cost x) ≤
      (M : ℝ) * (56623116 * Real.sqrt (activeListVolume e x : ℝ) + 2) := by
    apply prepExpectation_le_of_support
    intro o ho
    exact lowListContinuation_cost hk M e x o ho.ne'
  have hc := eligibleCollect_cost_coarse hk e M x
  have hrootk : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + activeListVolume e x) := by
    apply Real.sqrt_le_sqrt
    have : (0 : ℝ) ≤ activeListVolume e x := Nat.cast_nonneg _
    linarith
  have hrootv : Real.sqrt (activeListVolume e x : ℝ) ≤
      Real.sqrt ((k : ℝ) + activeListVolume e x) := by
    apply Real.sqrt_le_sqrt
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  have hone : 1 ≤ Real.sqrt ((k : ℝ) + activeListVolume e x) := by
    apply Real.one_le_sqrt.mpr
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (0 : ℝ) ≤ activeListVolume e x := Nat.cast_nonneg _
    linarith
  have hm : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hrootk hm
  have h2 := mul_le_mul_of_nonneg_left hrootv hm
  have h3 := mul_le_mul_of_nonneg_left hone hm
  nlinarith

/-- Exact total ZERO-validity Gram factors with the claimed inputwise volume
load. This discharges the candidate's bounded-error exactification prerequisite. -/
theorem exists_lowListZero_gram {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n) :
    ∃ G : Matrix (GramIdxOn (Fin n → LazyLetter) (Fin n))
        (GramIdxOn (Fin n → LazyLetter) (Fin n)) ℝ,
      G.PosSemidef ∧ gramROn id G = dualTargetOn (lowListZero 128 e) ∧
      ∀ b x, gramCostOn G b x ≤
        57990461440 * Real.sqrt ((k : ℝ) + activeListVolume e x) := by
  obtain ⟨G, hG, hR, hC⟩ := exists_inputwiseBooleanGram (lowListAlgorithm hk 128 e)
    (lowListZero 128 e) (lowListAlgorithm_correct_128 hk e)
  refine ⟨G, hG, hR, ?_⟩
  intro b x
  have hc := lowListAlgorithm_cost hk 128 e x
  have h := hC b x
  norm_num at hc
  nlinarith

end MonoidProduct.M2
