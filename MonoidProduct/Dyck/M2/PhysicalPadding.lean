import MonoidProduct.Dyck.M2.PreparationAlphabet
import MonoidProduct.Dyck.M2.ResetGeometryReindex

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Public identity padding in the physical-query model

Padding preserves every physical reset. Public padding
coordinates are simulated by constant-output alphabet maps; they are not
assumed to be extra input oracles.
-/
namespace MonoidProduct.M2
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

/-- Restrict the known identity extension to a public padded length. -/
def paddedWord {n : ℕ} (N : ℕ) (x : M2Word n) : M2Word N := fun i => extendWord x i.val

/-- Padding then extending is exactly the original identity extension. -/
theorem extend_paddedWord {n N : ℕ} (hN : n ≤ N) (x : M2Word n) :
    extendWord (paddedWord N x) = extendWord x := by
  funext t
  by_cases ht : t < N
  · simp only [extendWord, dif_pos ht, paddedWord]
  · have hn : ¬ t < n := by omega
    simp [extendWord, ht, hn]

/-- Every active coordinate of an extended finite word is still an original source coordinate. -/
theorem extendWord_active_lt {n : ℕ} (x : M2Word n) {i : ℕ}
    (hi : extendWord x i ≠ none) : i < n := by
  by_contra hn
  simp [extendWord, hn] at hi

/-- Public identity padding neither creates nor deletes physical resets. -/
theorem resetCount_paddedWord {n N : ℕ} (hN : n ≤ N) (x : M2Word n) :
    resetCount (paddedWord N x) = resetCount x := by
  unfold resetCount eligibleResetCount
  rw [extend_paddedWord hN]
  congr 1
  ext i
  simp only [mem_eligibleResets, IsEligibleReset]
  constructor
  · rintro ⟨hi, j, hj, hp, he⟩
    have hin := extendWord_active_lt x hp.2.1
    have hjn := extendWord_active_lt x hp.2.2.1
    exact ⟨mem_eligible.mpr ⟨Finset.mem_range.mpr hin, Nat.zero_le _, hin⟩,
      j, mem_positions.mpr ⟨Nat.zero_le _, hjn⟩, hp, he⟩
  · rintro ⟨hi, j, hj, hp, he⟩
    have hin := extendWord_active_lt x hp.2.1
    have hjn := extendWord_active_lt x hp.2.2.1
    exact ⟨mem_eligible.mpr ⟨Finset.mem_range.mpr (hin.trans_le hN), Nat.zero_le _, hin.trans_le hN⟩,
      j, mem_positions.mpr ⟨Nat.zero_le _, hjn.trans_le hN⟩, hp, he⟩

/-- The full physical reset-start set itself is unchanged by known identity padding. -/
theorem eligibleResets_paddedWord {n N : ℕ} (hN : n ≤ N) (x : M2Word n) :
    eligibleResets (extendWord (paddedWord N x)) (hostWindow N) (Finset.range N) =
      eligibleResets (extendWord x) (hostWindow n) (Finset.range n) := by
  rw [extend_paddedWord hN]
  ext i
  simp only [mem_eligibleResets, IsEligibleReset]
  constructor
  · rintro ⟨hi, j, hj, hp, he⟩
    have hin := extendWord_active_lt x hp.2.1
    have hjn := extendWord_active_lt x hp.2.2.1
    exact ⟨mem_eligible.mpr ⟨Finset.mem_range.mpr hin, Nat.zero_le _, hin⟩,
      j, mem_positions.mpr ⟨Nat.zero_le _, hjn⟩, hp, he⟩
  · rintro ⟨hi, j, hj, hp, he⟩
    have hin := extendWord_active_lt x hp.2.1
    have hjn := extendWord_active_lt x hp.2.2.1
    exact ⟨mem_eligible.mpr ⟨Finset.mem_range.mpr (hin.trans_le hN), Nat.zero_le _, hin.trans_le hN⟩,
      j, mem_positions.mpr ⟨Nat.zero_le _, hjn.trans_le hN⟩, hp, he⟩

/-- Prefix ranks are preserved as natural physical coordinates under identity padding. -/
theorem resetPrefixRank_paddedWord {n N : ℕ} (hN : n ≤ N) (x : M2Word n) (i : ℕ) :
    resetPrefixRank (extendWord (paddedWord N x)) (hostWindow N) (Finset.range N) i =
      resetPrefixRank (extendWord x) (hostWindow n) (Finset.range n) i := by
  unfold resetPrefixRank
  rw [eligibleResets_paddedWord hN]

/-- A total public coordinate map used only to simulate padded input accesses. -/
def paddedReadCoordinate {n : ℕ} (hn : 0 < n) (N : ℕ) (i : Fin N) : Fin n :=
  if hi : i.val < n then ⟨i.val, hi⟩ else ⟨0, hn⟩

/-- Native padded preparations use only the original physical source oracle. -/
noncomputable def simulatePaddedPreparation {n N : ℕ} {O : Type} [Fintype O] [DecidableEq O]
    (hn : 0 < n) (P : Preparation (Fin N) LazyLetter O) : Preparation (Fin n) LazyLetter O :=
  (mapPreparationAlphabet P (fun i a => if i.val < n then a else none)).pullback
    (paddedReadCoordinate hn N)

/-- The simulated oracle is exactly the padded physical word, on every input. -/
theorem padded_oracle_eq {n N : ℕ} (hn : 0 < n) (x : M2Word n) :
    (fun i : Fin N => if i.val < n then x (paddedReadCoordinate hn N i) else none) = paddedWord N x := by
  funext i
  by_cases hi : i.val < n <;> simp [paddedReadCoordinate, paddedWord, extendWord, hi]

/-- Every padded preparation output keeps exactly its original probability law. -/
theorem simulatePaddedPreparation_prob {n N : ℕ} {O : Type} [Fintype O] [DecidableEq O]
    (hn : 0 < n) (P : Preparation (Fin N) LazyLetter O) (x : M2Word n) (o : O) :
    (simulatePaddedPreparation hn P).prob x o = P.prob (paddedWord N x) o := by
  simp only [simulatePaddedPreparation, pullback_prob, mapPreparationAlphabet_prob,
    Function.comp_apply, padded_oracle_eq]

/-- Padding has only the constant physical oracle-simulation overhead. -/
theorem simulatePaddedPreparation_cost {n N : ℕ} {O : Type} [Fintype O] [DecidableEq O]
    (hn : 0 < n) (P : Preparation (Fin N) LazyLetter O) (x : M2Word n) :
    (simulatePaddedPreparation hn P).cost x = 2 * P.cost (paddedWord N x) := by
  simp only [simulatePaddedPreparation, pullback_cost, mapPreparationAlphabet_cost,
    Function.comp_apply, padded_oracle_eq]

/-- A positive number of complete blocks, allowing one extra public identity block. -/
def paddingBlocks (n b : ℕ) : ℕ := n / b + 1

/-- Public block-aligned physical length. -/
def blockPaddedLength (n b : ℕ) : ℕ := paddingBlocks n b * b

/-- There is always at least one complete block. -/
theorem paddingBlocks_pos (n b : ℕ) : 0 < paddingBlocks n b := Nat.succ_pos _

/-- Block padding is at least the input length and adds at most one block. -/
theorem blockPaddedLength_bounds (n : ℕ) {b : ℕ} (hb : 0 < b) :
    n ≤ blockPaddedLength n b ∧ blockPaddedLength n b ≤ n + b := by
  have h := Nat.mod_add_div n b
  have hmod := Nat.mod_lt n hb
  have hn := Nat.zero_le (n % b)
  dsimp [blockPaddedLength, paddingBlocks]
  constructor <;> nlinarith

/-- A public block-size cap gives a uniform constant physical-length overhead. -/
theorem blockPaddedLength_le_multiple (n C : ℕ) {b : ℕ} (hb : 0 < b) (hc : b ≤ C * n) :
    blockPaddedLength n b ≤ (C + 1) * n := by
  have h := (blockPaddedLength_bounds n hb).2
  nlinarith

end MonoidProduct.M2
