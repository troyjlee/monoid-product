import MonoidProduct.Dyck.M2.ResetWitnessCorrect
import MonoidProduct.Dyck.M2.BoundaryFamily

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 10

/-! # Total square-root reset witness on arbitrary finite physical words -/

namespace MonoidProduct.M2
open QuantumQueryComplexity

/-- Convert physical natural coordinates to the finite source type. -/
def finiteReset (n : ℕ) : Option (ℕ × ℕ × Bool) → Option (ResetLabel n)
  | none => none
  | some p => if h : p.1 < n ∧ p.2.1 < n then
      some (⟨p.1, h.1⟩, ⟨p.2.1, h.2⟩, p.2.2) else none

/-- A total witness function: either a signed eligible reset or exact absence. -/
def resetWitness {n : ℕ} (S : Finset ℕ) (x : M2Word n) : Option (ResetLabel n) :=
  finiteReset n (traceResult (Nat.clog 2 n) 0 S (resetTrace (Nat.clog 2 n) 0 S x))

theorem extendWord_active_lt {n : ℕ} (x : M2Word n) {i : ℕ}
    (hi : extendWord x i ≠ none) : i < n := by
  by_contra h
  exact hi (by simp [extendWord, h])

private theorem trace_pair_lt {n : ℕ} (d lo : ℕ) (S : Finset ℕ) (x : M2Word n)
    {p : ℕ × ℕ × Bool} (hp : traceResult d lo S (resetTrace d lo S x) = some p) :
    p.1 < n ∧ p.2.1 < n := by
  have hs := traceResult_sound d lo S x p hp
  exact ⟨extendWord_active_lt x hs.2.2.1.2.1, extendWord_active_lt x hs.2.2.1.2.2.1⟩

/-- Every returned finite label is a correctly signed physically consecutive pair. -/
theorem resetWitness_sound {n : ℕ} (S : Finset ℕ) (x : M2Word n) (p : ResetLabel n)
    (hp : resetWitness S x = some p) : resetLabelValid x p ∧ p.1.val ∈ S := by
  unfold resetWitness at hp
  cases ht : traceResult (Nat.clog 2 n) 0 S (resetTrace (Nat.clog 2 n) 0 S x) with
  | none => simp [ht, finiteReset] at hp
  | some q =>
    have hq := trace_pair_lt _ _ S x ht
    simp only [ht, finiteReset, dite_eq_left hq, Option.some.injEq] at hp
    subst p
    have hs := traceResult_sound _ _ S x q ht
    exact ⟨⟨hs.2.2.1, by simpa only [extendWord, dite_eq_left hq.1] using hs.2.2.2.1,
      by simpa only [extendWord, dite_eq_left hq.2] using hs.2.2.2.2⟩,
      (mem_eligible.mp hs.1).1⟩

private theorem reset_exists_dyadic_iff {n : ℕ} (S : Finset ℕ) (x : M2Word n) :
    (∃ i, IsEligibleReset (extendWord x) (dyadicWindow 0 (Nat.clog 2 n)) S i) ↔
      ∃ i, IsEligibleReset (extendWord x) (hostWindow n) S i := by
  have hn : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by omega) _
  constructor
  · rintro ⟨i, hi, j, hj, hp, he⟩
    refine ⟨i, mem_eligible.mpr ⟨(mem_eligible.mp hi).1, Nat.zero_le _,
      extendWord_active_lt x hp.2.1⟩, j,
      mem_positions.mpr ⟨Nat.zero_le _, extendWord_active_lt x hp.2.2.1⟩, hp, he⟩
  · rintro ⟨i, hi, j, hj, hp, he⟩
    obtain ⟨hiS, _, hiN⟩ := mem_eligible.mp hi
    have hjN := (mem_positions.mp hj).2
    refine ⟨i, mem_eligible.mpr ⟨hiS, Nat.zero_le _, ?_⟩, j,
      mem_positions.mpr ⟨Nat.zero_le _, ?_⟩, hp, he⟩
    · exact hiN.trans_le (by simpa [hostWindow, dyadicWindow] using hn)
    · exact hjN.trans_le (by simpa [hostWindow, dyadicWindow] using hn)

/-- The no-witness answer is an exact absence certificate on the original word. -/
theorem resetWitness_none_iff {n : ℕ} (S : Finset ℕ) (x : M2Word n) :
    resetWitness S x = none ↔ ¬ ∃ i, IsEligibleReset (extendWord x) (hostWindow n) S i := by
  rw [← reset_exists_dyadic_iff S x, ← traceResult_none_iff]
  unfold resetWitness
  cases ht : traceResult (Nat.clog 2 n) 0 S (resetTrace (Nat.clog 2 n) 0 S x) with
  | none => simp [finiteReset]
  | some p => simp [finiteReset, trace_pair_lt _ _ S x ht]

/-- Fixed coefficient for the total finite reset witness. -/
def resetWitnessConstant : ℝ := 4 * resetTraceConstant

/-- The exact witness function has an unconditional square-root dual. -/
theorem resetWitness_hasDual (n : ℕ) (S : Finset ℕ) :
    HasDual (resetWitness (n := n) S) (resetWitnessConstant * Real.sqrt (n : ℝ)) := by
  by_cases hn : n = 0
  · subst n
    simpa using (hasDual_const (f := resetWitness (n := 0) S)
      (fun x y => congrArg _ (Subsingleton.elim x y)))
  · have hc : 0 ≤ resetTraceConstant * Real.sqrt ((2 ^ Nat.clog 2 n : ℕ) : ℝ) := by
      unfold resetTraceConstant witnessDescriptorConstant eligibleResetSqrtConstant
      norm_num [Infix.infixSqrtConstant]
    have h := (resetTrace_hasDual n (Nat.clog 2 n) 0 S).postcomp hc
      (fun t => finiteReset n (traceResult (Nat.clog 2 n) 0 S t))
    apply (h.ofEq (g := resetWitness S) (fun _ => rfl)).mono
    have hs : Real.sqrt ((2 ^ Nat.clog 2 n : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      simpa only [Infix.SuccessorWindowBounds.scale, Nat.cast_pow, Nat.cast_ofNat] using
        Infix.SuccessorWindows.scale_clog_le (show 0 < n by omega)
    have hc' : 0 ≤ resetTraceConstant := by
      unfold resetTraceConstant witnessDescriptorConstant eligibleResetSqrtConstant
      norm_num [Infix.infixSqrtConstant]
    have := mul_le_mul_of_nonneg_left hs hc'
    unfold resetWitnessConstant
    nlinarith

end MonoidProduct.M2
