import MonoidProduct.Dyck.M2.StratifiedIsolationProbability
import MonoidProduct.Dyck.M2.PhysicalPadding

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Returning signed reset labels through public identity padding -/
namespace MonoidProduct.M2
open MonoidProduct.Infix MonoidProduct.Infix.SeparatorRanks

/-- A total output map discards labels outside the original input.
Correct signed pairs never use a public identity-padding coordinate. -/
def unpadResetOutput {N : ℕ} (n : ℕ) : EligibleLabel N → ResetOutput n
  | .pair i j b =>
      if hi : i.val < n then
        if hj : j.val < n then some (.inl (⟨i.val, hi⟩, ⟨j.val, hj⟩, b)) else none
      else none
  | _ => none

/-- Every valid padded reset uses only original physical coordinates and keeps its exact sign. -/
theorem unpad_valid_reset {n N : ℕ} (hN : n ≤ N) (x : M2Word n) (p : ResetLabel N)
    (hp : resetLabelValid (paddedWord N x) p) :
    ∃ q : ResetLabel n, unpadResetOutput n (.pair p.1 p.2.1 p.2.2) = some (.inl q) ∧
      q.1.val = p.1.val ∧ q.2.1.val = p.2.1.val ∧ q.2.2 = p.2.2 ∧ resetLabelValid x q := by
  have hn := hp.1
  rw [extend_paddedWord hN] at hn
  have hi := extendWord_active_lt x hn.2.1
  have hj := extendWord_active_lt x hn.2.2.1
  let q : ResetLabel n := (⟨p.1.val, hi⟩, ⟨p.2.1.val, hj⟩, p.2.2)
  refine ⟨q, ?_, rfl, rfl, rfl, hn, ?_, ?_⟩
  · simp only [unpadResetOutput, dite_eq_left hi, dite_eq_left hj, q]
  · simpa only [paddedWord, extendWord, dite_eq_left hi, q] using hp.2.1
  · simpa only [paddedWord, extendWord, dite_eq_left hj, q] using hp.2.2

/-- Central physical reset ranks and strict-child progress survive removal of known padding. -/
theorem unpad_central_progress {n N : ℕ} (hN : n ≤ N) (M : ℕ) (x : M2Word n)
    (p : EligibleLabel N) (hp : CentralResetEvent (paddedWord N x) p) :
    resetOutputValid M x (unpadResetOutput n p) ∧
      ResetProgress M x (unpadResetOutput n p) := by
  cases p with
  | zero => contradiction
  | fail => contradiction
  | split i j => contradiction
  | pair i j b =>
    obtain ⟨q, hq, hqi, hqj, hqb, hv⟩ := unpad_valid_reset hN x (i,j,b) hp.1
    change q.1.val = i.val at hqi
    change q.2.1.val = j.val at hqj
    rw [hq]
    refine ⟨hv, ?_⟩
    by_cases hm : resetCount x < M
    · exact resetProgress_small x _ hm hv
    · have hc := centralMarks_spec hp.2
      rw [resetMarker_count, resetMarker_rank,
        resetCount_paddedWord hN, resetPrefixRank_paddedWord hN] at hc
      have hr : q.1.val ∈ eligibleResets (extendWord x) (hostWindow n) (Finset.range n) := by
        apply signed_pair_mem_resets
          (mem_positions.mpr ⟨Nat.zero_le _, q.1.isLt⟩)
          (mem_positions.mpr ⟨Nat.zero_le _, q.2.1.isLt⟩)
          (Finset.mem_range.mpr q.1.isLt) hv.1
        · simpa using hv.2.1
        · simpa using hv.2.2
      have hcount : eligibleResetCount (extendWord x) (hostWindow n) (Finset.range n) =
          resetCount x := rfl
      have hbal := central_half_reset_children
        (mem_positions.mpr ⟨Nat.zero_le _, q.1.isLt⟩ : q.1.val ∈ (hostWindow n).positions)
        (mem_positions.mpr ⟨Nat.zero_le _, q.2.1.isLt⟩) hv.1.1 hr
        (by rw [hcount, hqi]; omega) (by rw [hcount, hqi]; omega)
      apply resetProgress_large x q (by omega)
      · simpa only [resetCount_leftWord, hcount] using hbal.1
      · simpa only [resetCount_rightWord, hcount] using hbal.2

end MonoidProduct.M2
