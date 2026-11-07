import MonoidProduct.Dyck.M2.EligibleLow
import MonoidProduct.Dyck.M2.InputwiseExactification

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# A total low-eligible-count Boolean algorithm

This is the ZERO validity algorithm of the stratified proof. It is defined
on every input and explicitly accounts for incomplete verified enumeration.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

/-- A failed intermediate event costs only its actual probability mass. -/
theorem bind_correct_except {I S O R : Type} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Preparation I S O) (Q : O → Preparation I S R) (x : I → S) (r : R)
    (bad : O → Prop) [DecidablePred bad] {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hbad : (∑ o, if bad o then P.prob x o else 0) ≤ ε)
    (hQ : ∀ o, P.prob x o ≠ 0 → ¬bad o → 1 - δ ≤ (Q o).prob x r) :
    1 - ε - δ ≤ (P.bind Q).prob x r := by
  have hp (o : O) : P.prob x o * (1 - δ) ≤
      P.prob x o * (Q o).prob x r + if bad o then P.prob x o else 0 := by
    by_cases hz : P.prob x o = 0
    · simp [hz]
    by_cases hb : bad o
    · rw [if_pos hb]
      have hn := mul_nonneg (P.prob_nonneg x o) ((Q o).prob_nonneg x r)
      have hd := mul_nonneg (P.prob_nonneg x o) hδ
      nlinarith
    · rw [if_neg hb, add_zero]
      exact mul_le_mul_of_nonneg_left (hQ o hz hb) (P.prob_nonneg x o)
  have hs := Finset.sum_le_sum (fun o (_ : o ∈ Finset.univ) => hp o)
  rw [← Finset.sum_mul, P.sum_prob, one_mul, Finset.sum_add_distrib, ← bind_prob] at hs
  linarith

/-- Identity positions cannot begin a reset. -/
theorem resetAt_of_inactive {n : ℕ} (x : Fin n → LazyLetter) (i : Fin n) (hi : x i = none) :
    resetAt x i = false := by
  unfold resetAt
  split_ifs with h
  · simp [classifyEligible, hi, EligibleLabel.isPair]
  · rfl

/-- The actual active positions in the public eligible list. -/
def activeListSet {n k : ℕ} (e : Fin k → Fin n) (x : Fin n → LazyLetter) : Finset (Fin k) :=
  Finset.univ.filter fun i => x (e i) ≠ none

/-- The active-list cardinality matches the marked enumeration count. -/
theorem activeListSet_card {n k : ℕ} (e : Fin k → Fin n) (x : Fin n → LazyLetter) :
    (activeListSet e x).card = activeListCount e x := by
  unfold activeListSet activeListCount twoCount
  congr 1
  ext i
  simp [activeWord]

/-- All eligible physical starts are checked semantically in the ZERO predicate. -/
noncomputable def anyEligibleReset {n k : ℕ} (e : Fin k → Fin n) (x : Fin n → LazyLetter) : Bool :=
  (Finset.univ.toList.map e).any (resetAt x)

/-- A valid collected set with the full true active count equals that active set. -/
theorem collected_eq_active {n k : ℕ} (e : Fin k → Fin n) (x : Fin n → LazyLetter)
    (F : Finset (Fin k)) (hF : ∀ i ∈ F, x (e i) ≠ none)
    (hcard : F.card = activeListCount e x) : F = activeListSet e x := by
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF i hi⟩
  · rw [activeListSet_card, hcard]

/-- An exactly complete active list has the same OR truth as all eligible
positions, since an inactive source coordinate cannot begin a reset. -/
theorem listResetTruth_complete {n k : ℕ} (e : Fin k → Fin n) (x : Fin n → LazyLetter)
    (F : Finset (Fin k)) (hF : F = activeListSet e x) :
    listResetTruth x (F.toList.map e) = anyEligibleReset e x := by
  subst F
  apply Bool.eq_iff_iff.mpr
  simp only [listResetTruth, anyEligibleReset, List.any_eq_true, List.mem_map,
    Finset.mem_toList]
  constructor
  · rintro ⟨j, ⟨i, hi, rfl⟩, hr⟩
    exact ⟨e i, ⟨i, Finset.mem_univ _, rfl⟩, hr⟩
  · rintro ⟨j, ⟨i, _, rfl⟩, hr⟩
    have ha : x (e i) ≠ none := by
      intro hz
      rw [resetAt_of_inactive x (e i) hz] at hr
      contradiction
    exact ⟨e i, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩, hr⟩

/-- The exact total predicate used by a low-count zero certificate. -/
noncomputable def lowListZero {n k : ℕ} (M : ℕ) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) : Bool :=
  decide (activeListCount e x < M) && !(anyEligibleReset e x)

/-- Check the enumerated list unless it has already reached the public cutoff. -/
noncomputable def lowListContinuation {n k : ℕ} (M : ℕ) (e : Fin k → Fin n)
    (o : Finset (Fin k) × Bool) : Preparation (Fin n) LazyLetter Bool :=
  if o.1.card < M then (checkResetList (o.1.toList.map e)).relabel (!·)
  else Preparation.pure false

/-- A concrete total ZERO-validity algorithm, without any volume promise. -/
noncomputable def lowListAlgorithm {n k : ℕ} (hk : 0 < k) (M : ℕ) (e : Fin k → Fin n) :
    Preparation (Fin n) LazyLetter Bool :=
  (eligibleCollect hk e M).bind (lowListContinuation M e)

/-- Good enumeration outputs have the correct branch and at most `M` physical
successor checks, giving an explicit conditional correctness bound. -/
theorem lowListContinuation_correct {n k : ℕ} (hk : 0 < k) (M : ℕ) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) (o : Finset (Fin k) × Bool)
    (hp : (eligibleCollect hk e M).prob x o ≠ 0)
    (hgood : ¬o.1.card < min (activeListCount e x) M) :
    1 - (M : ℝ) / 6561 ≤ (lowListContinuation M e o).prob x (lowListZero M e x) := by
  obtain ⟨hvalid, hsize, hfull⟩ := eligibleCollect_support hk e M x o.1 o.2 hp
  have hsub : o.1 ⊆ activeListSet e x := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid i hi⟩
  have hc : o.1.card ≤ activeListCount e x := by
    simpa only [activeListSet_card] using Finset.card_le_card hsub
  by_cases hs : activeListCount e x < M
  · have he : o.1.card = activeListCount e x := by rw [min_eq_left hs.le] at hgood; omega
    have hF := collected_eq_active e x o.1 hvalid he
    have ht := listResetTruth_complete e x o.1 hF
    have hcheck := checkResetList_correct (o.1.toList.map e) x
    have hrel := relabel_prob_ge (checkResetList (o.1.toList.map e)) (!·) x
      (listResetTruth x (o.1.toList.map e))
    have hlen : (o.1.toList.map e).length = o.1.card := by simp
    rw [hlen] at hcheck
    have hm : (o.1.card : ℝ) ≤ M := by exact_mod_cast hsize
    have htarget : lowListZero M e x = !(listResetTruth x (o.1.toList.map e)) := by
      simp [lowListZero, hs, ht]
    rw [lowListContinuation, if_pos (by omega), htarget]
    linarith
  · have he : o.1.card = M := by rw [min_eq_right (by omega)] at hgood; omega
    simp only [lowListContinuation, he, lt_self_iff_false, if_false, lowListZero,
      hs, decide_false, Bool.false_and, pure_prob, if_true]
    have hm : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    linarith

/-- Total success is at least one minus the two explicit enumeration and
successor-list error budgets, on every physical input. -/
theorem lowListAlgorithm_correct {n k : ℕ} (hk : 0 < k) (M : ℕ) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) :
    1 - 2 * (M : ℝ) / 6561 ≤ (lowListAlgorithm hk M e).prob x (lowListZero M e x) := by
  classical
  have hbad : (∑ o, if o.1.card < min (activeListCount e x) M then
      (eligibleCollect hk e M).prob x o else 0) ≤ (M : ℝ) / 6561 := by
    have h := eligibleCollect_defect_le hk e M x
    simpa only [prepExpectation, enumerationDefect, mul_ite, mul_one, mul_zero] using h
  have h := bind_correct_except (eligibleCollect hk e M) (lowListContinuation M e) x
    (lowListZero M e x) (fun o => o.1.card < min (activeListCount e x) M)
    (by positivity : (0 : ℝ) ≤ M / 6561) hbad
    (fun o hp hg => lowListContinuation_correct hk M e x o hp hg)
  change _ ≤ ((eligibleCollect hk e M).bind (lowListContinuation M e)).prob x _
  linarith

/-- The fixed cutoff 128 gives the fifteen-sixteenths correctness needed for
inputwise Boolean exactification. -/
theorem lowListAlgorithm_correct_128 {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) :
    (15 / 16 : ℝ) ≤ (lowListAlgorithm hk 128 e).prob x (lowListZero 128 e x) := by
  have h := lowListAlgorithm_correct hk 128 e x
  norm_num at h
  linarith

end MonoidProduct.M2
