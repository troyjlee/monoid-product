import MonoidProduct.Dyck.M2.EligibleGeometry
import MonoidProduct.Infix.SuccessorWindows

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Actual physical successor preparation and sentinel-volume accounting

The successor finder is the existing capped dyadic-window quantum routine.
The comparison is to the actual next active source coordinate (or the physical
right sentinel), never to an assumed successor oracle.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

/-- Extend a finite word by public identity symbols beyond its endpoint. -/
def extendWord {n : ℕ} (x : Fin n → LazyLetter) (j : ℕ) : LazyLetter :=
  if h : j < n then x ⟨j, h⟩ else none

@[simp] theorem extendWord_fin {n : ℕ} (x : Fin n → LazyLetter) (j : Fin n) :
    extendWord x j = x j := by simp [extendWord, j.isLt]

/-- The finite word's physical host window. -/
def hostWindow (n : ℕ) : Window := ⟨0, n⟩

/-- A genuine successor or the physical right sentinel always exists. -/
theorem exists_next {n : ℕ} (x : Fin n → LazyLetter) (i : Fin n) :
    ∃ j : ℕ, i.val < j ∧ (j = n ∨ (j < n ∧ extendWord x j ≠ none)) :=
  ⟨n, i.isLt, Or.inl rfl⟩

/-- Least active coordinate strictly after the pivot, or the right sentinel. -/
noncomputable def nextCoordinate {n : ℕ} (x : Fin n → LazyLetter) (i : Fin n) : ℕ :=
  Nat.find (exists_next x i)

/-- The selected successor is strictly later and does not exceed the sentinel. -/
theorem nextCoordinate_spec {n : ℕ} (x : Fin n → LazyLetter) (i : Fin n) :
    i.val < nextCoordinate x i ∧ nextCoordinate x i ≤ n ∧
      (nextCoordinate x i < n → extendWord x (nextCoordinate x i) ≠ none) := by
  have hspec : i.val < nextCoordinate x i ∧
      (nextCoordinate x i = n ∨ (nextCoordinate x i < n ∧ extendWord x (nextCoordinate x i) ≠ none)) :=
    Nat.find_spec (exists_next x i)
  obtain ⟨hi, h⟩ := hspec
  refine ⟨hi, ?_, ?_⟩
  · rcases h with h | ⟨h, _⟩ <;> omega
  · intro hn
    rcases h with h | ⟨_, ha⟩
    · exact (by omega : False).elim
    · exact ha

/-- Every physical source coordinate before the least successor is identity. -/
theorem nextCoordinate_gap {n : ℕ} (x : Fin n → LazyLetter) (i : Fin n)
    (t : ℕ) (hi : i.val < t) (ht : t < nextCoordinate x i) : extendWord x t = none := by
  by_contra h
  have hn : t < n := lt_of_lt_of_le ht (nextCoordinate_spec x i).2.1
  have hm := Nat.find_min (exists_next x i) ht
  exact hm ⟨hi, Or.inr ⟨hn, h⟩⟩

/-- Exact outgoing-cell representation of the successor/sentinel distance. -/
theorem outgoingCells_host {n : ℕ} (x : Fin n → LazyLetter) (i : Fin n) :
    outgoingCells (extendWord x) (hostWindow n) i = Finset.Ico i.val (nextCoordinate x i) := by
  classical
  ext t
  simp only [mem_outgoingCells, hostWindow, Finset.mem_Ico]
  constructor
  · rintro ⟨hit, htn, hg⟩
    refine ⟨hit, ?_⟩
    by_contra hlt
    have hle : nextCoordinate x i ≤ t := by omega
    have hn : nextCoordinate x i < n := hle.trans_lt htn
    exact (nextCoordinate_spec x i).2.2 hn
      (hg _ (nextCoordinate_spec x i).1 hle)
  · rintro ⟨hit, htn⟩
    exact ⟨hit, htn.trans_le (nextCoordinate_spec x i).2.1,
      fun q hiq hqt => nextCoordinate_gap x i q hiq (hqt.trans_lt htn)⟩

/-- The exact outgoing distance, positive even at the final active position. -/
noncomputable def successorDistance {n : ℕ} (x : Fin n → LazyLetter) (i : Fin n) : ℕ :=
  nextCoordinate x i - i.val

/-- Outgoing gap cardinality agrees with its actual physical distance. -/
theorem successorDistance_eq_card {n : ℕ} (x : Fin n → LazyLetter) (i : Fin n) :
    successorDistance x i = (outgoingCells (extendWord x) (hostWindow n) i).card := by
  rw [outgoingCells_host, Nat.card_Ico]
  rfl

/-- A single physically authenticated eligible-active start has distance at most
the total eligible outgoing volume, including all idle positions. -/
theorem successorDistance_le_volume {n : ℕ} (x : Fin n → LazyLetter) (S : Finset ℕ)
    (i : Fin n) (hi : i.val ∈ S) (ha : x i ≠ none) :
    successorDistance x i ≤ eligibleVolume (extendWord x) (hostWindow n) S := by
  rw [successorDistance_eq_card]
  apply Finset.card_le_card
  apply Finset.subset_biUnion_of_mem
  apply mem_eligibleActive.mpr
  exact ⟨mem_eligible.mpr ⟨hi, Nat.zero_le _, i.isLt⟩, by simpa using ha⟩

/-- The public physical predicate for an active source letter. -/
def activePredicate {n : ℕ} (_ : Fin n) (a : LazyLetter) : Bool := decide (a ≠ none)

/-- Actual finite dyadic-window successor search from strictly after a pivot. -/
noncomputable def physicalSuccessor {n : ℕ} (i : Fin n) :
    Preparation (Fin n) LazyLetter (Option (Fin n)) :=
  SuccessorWindows.successor activePredicate (i.val + 1) (by omega)

/-- The existing routine's expected query count is controlled by the true
successor/sentinel distance, on every source input. -/
theorem physicalSuccessor_cost {n : ℕ} (i : Fin n) (x : Fin n → LazyLetter) :
    (physicalSuccessor i).cost x ≤ 56623116 * Real.sqrt (successorDistance x i : ℝ) := by
  have hs := nextCoordinate_spec x i
  by_cases hn : nextCoordinate x i < n
  · let j : Fin n := ⟨nextCoordinate x i, hn⟩
    have hj : activePredicate j (x j) = true := by
      simp only [activePredicate, decide_eq_true_eq]
      simpa [j, extendWord, hn] using hs.2.2 hn
    have hg (k : Fin n) (hik : i.val + 1 ≤ k.val) (hkj : k < j) :
        activePredicate k (x k) = false := by
      simp only [activePredicate, decide_eq_false_iff_not, not_not]
      simpa using nextCoordinate_gap x i k.val (by omega) hkj
    have h := SuccessorWindows.successor_cost_of_exists activePredicate (i.val + 1)
      (by omega) x j (by dsimp [j]; omega) hj hg
    have he : j.val - (i.val + 1) + 1 = successorDistance x i := by
      dsimp [j, successorDistance]; omega
    rw [he] at h
    exact h.trans (by gcongr <;> norm_num)
  · have he : nextCoordinate x i = n := by omega
    have h := SuccessorWindows.successor_cost_of_empty activePredicate (i.val + 1)
      (by omega) x
    have hd : n - (i.val + 1) + 1 = successorDistance x i := by
      unfold successorDistance; rw [he]; have := i.isLt; omega
    simpa only [physicalSuccessor, hd] using h

/-- Returned endpoints are genuine active source coordinates after the pivot,
even if they are not its nearest successor on an erroneous run. -/
theorem physicalSuccessor_verified {n : ℕ} (i j : Fin n) (x : Fin n → LazyLetter)
    (hp : (physicalSuccessor i).prob x (some j) ≠ 0) : i < j ∧ x j ≠ none := by
  constructor
  · by_contra h
    exact hp (SuccessorWindows.run_verified activePredicate (i.val + 1)
      (by omega) 0 _ x j (Or.inl (by omega)))
  · intro h
    exact hp (SuccessorWindows.run_verified activePredicate (i.val + 1)
      (by omega) 0 _ x j (Or.inr (by simp [activePredicate, h])))

/-- The actual successor is returned with high constant probability. -/
theorem physicalSuccessor_correct {n : ℕ} (i j : Fin n) (x : Fin n → LazyLetter)
    (hj : nextCoordinate x i = j.val) :
    1 - (1 / 6561 : ℝ) ≤ (physicalSuccessor i).prob x (some j) := by
  have hs := nextCoordinate_spec x i
  apply SuccessorWindows.successor_correct activePredicate (i.val + 1) (by omega) x j
  · omega
  · simp only [activePredicate, decide_eq_true_eq]
    have ha := hs.2.2 (by rw [hj]; exact j.isLt)
    simpa [hj] using ha
  · intro k hik hkj
    simp only [activePredicate, decide_eq_false_iff_not, not_not]
    simpa using nextCoordinate_gap x i k.val (by omega) (by rw [hj]; exact hkj)

/-- If the sentinel is the next boundary, the routine returns none exactly. -/
theorem physicalSuccessor_empty {n : ℕ} (i : Fin n) (x : Fin n → LazyLetter)
    (hi : nextCoordinate x i = n) : (physicalSuccessor i).prob x none = 1 := by
  apply SuccessorWindows.run_empty
  intro k hk
  simp only [activePredicate, decide_eq_false_iff_not, not_not]
  simpa using nextCoordinate_gap x i k.val (by omega) (by rw [hi]; exact k.isLt)

/-- All returned-pair verification spans, including nonminimum erroneous
outputs, have an expected square-root charge at the true successor scale. -/
theorem physicalSuccessor_pairReward {n : ℕ} (i : Fin n) (x : Fin n → LazyLetter) :
    SuccessorWindows.pairReward (i.val + 1) (physicalSuccessor i) x ≤
      20 * Real.sqrt (successorDistance x i : ℝ) := by
  have hs := nextCoordinate_spec x i
  by_cases hn : nextCoordinate x i < n
  · let j : Fin n := ⟨nextCoordinate x i, hn⟩
    have hj : activePredicate j (x j) = true := by
      simp only [activePredicate, decide_eq_true_eq]
      simpa [j, extendWord, hn] using hs.2.2 hn
    have hg (k : Fin n) (hik : i.val + 1 ≤ k.val) (hkj : k < j) :
        activePredicate k (x k) = false := by
      simp only [activePredicate, decide_eq_false_iff_not, not_not]
      simpa using nextCoordinate_gap x i k.val (by omega) hkj
    have h := SuccessorWindows.successor_pairReward_of_exists activePredicate (i.val + 1)
      (by omega) x j (by dsimp [j]; omega) hj hg
    have he : j.val - (i.val + 1) + 1 = successorDistance x i := by
      dsimp [j, successorDistance]; omega
    simpa only [physicalSuccessor, he] using h
  · have he : nextCoordinate x i = n := by omega
    have hempty (k : Fin n) (hk : i.val + 1 ≤ k.val) : activePredicate k (x k) = false := by
      simp only [activePredicate, decide_eq_false_iff_not, not_not]
      simpa using nextCoordinate_gap x i k.val (by omega) (by rw [he]; exact k.isLt)
    have h := SuccessorWindows.successor_pairReward_empty activePredicate (i.val + 1)
      (by omega) x hempty
    change SuccessorWindows.pairReward (i.val + 1)
      (SuccessorWindows.successor activePredicate (i.val + 1) _) x ≤ _
    rw [h]
    positivity

end MonoidProduct.M2
