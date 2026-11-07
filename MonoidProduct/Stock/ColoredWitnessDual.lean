import MonoidProduct.Stock.ColoredWitnessDefs
import MonoidProduct.Stock.ColoredWitnessPrimitives
import MonoidProduct.Stock.ColoredRecursion

/-!
# Exact dual for the retained canonical witness transcript

Only one balanced child is called at each node. The full descriptor chain is
retained, so additive adaptive composition introduces no recursive projection
factor. Both child square roots contract by at most seven eighths; the full
transcript therefore has an absolute square-root query-dual bound.
-/
namespace MonoidProduct.ColoredInversion

open QuantumQueryComplexity

variable {V : Type} [Fintype V] [LinearOrder V] {n : ℕ}

set_option synthInstance.maxSize 2048

/-- The already-proved colored decision coefficient is nonnegative. -/
theorem witnessDecisionConstant_nonneg : 0 ≤ coloredSqrtConstant := by
  unfold coloredSqrtConstant
  nlinarith [coloredProfileConstant_ge_one]

/-- One node's decision and two exact indexed extrema have square-root dual cost. -/
theorem witnessDescriptor_hasDual (hn : 1 < n) :
    HasDual (witnessDescriptor (V := V) hn)
      ((coloredSqrtConstant + 100) * Real.sqrt n) := by
  classical
  letI : Nonempty (Fin (n / 2)) := ⟨⟨0, by omega⟩⟩
  letI : Nonempty (Fin (n - n / 2)) := ⟨⟨0, by omega⟩⟩
  have hd : HasDual (fun x : CWord n V => CIP (n / 2) (witnessLeft x))
      (coloredSqrtConstant * Real.sqrt (n / 2 : ℕ)) := by
    exact ((hasDual_CIP_sqrt (V := V) (n / 2)).pullback
      (childLeftIndex_injective (n / 2) (Nat.div_le_self n 2))).ofEq (fun _ => rfl)
  have hr : HasDual (fun x : CWord n V =>
      extremumRecord (fun _ : Fin (n / 2) => redMinimumScore) (witnessLeft x))
      (50 * Real.sqrt (n / 2 : ℕ)) := by
    have hh := (extremumRecord_hasDual (fun _ : Fin (n / 2) => redMinimumScore (V := V))).pullback
      (childLeftIndex_injective (n / 2) (Nat.div_le_self n 2))
    rw [Fintype.card_fin] at hh
    exact hh.ofEq (fun _ => rfl)
  have hb : HasDual (fun x : CWord n V =>
      extremumRecord (fun _ : Fin (n - n / 2) => blueMaximumScore) (witnessRight x))
      (50 * Real.sqrt (n - n / 2 : ℕ)) := by
    have hh := (extremumRecord_hasDual (fun _ : Fin (n - n / 2) => blueMaximumScore (V := V))).pullback
      (childRightIndex_injective (n := n) (n / 2))
    rw [Fintype.card_fin] at hh
    exact hh.ofEq (fun _ => rfl)
  have hh := hd.adaptiveCall_const (hr.adaptiveCall_const hb)
  have hh' : HasDual (witnessDescriptor (V := V) hn)
      (coloredSqrtConstant * Real.sqrt (n / 2 : ℕ) +
        (50 * Real.sqrt (n / 2 : ℕ) + 50 * Real.sqrt (n - n / 2 : ℕ))) := by
    exact hh.ofEq (fun _ => rfl)
  apply hh'.mono
  have hl := Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.div_le_self n 2) :
    ((n / 2 : ℕ) : ℝ) ≤ n)
  have hr' := Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le n (n / 2)) :
    ((n - n / 2 : ℕ) : ℝ) ≤ n)
  nlinarith [mul_le_mul_of_nonneg_left hl witnessDecisionConstant_nonneg]

/-- Uniform coefficient for the entire retained descriptor path. -/
noncomputable def witnessTranscriptConstant : ℝ := 8 * (coloredSqrtConstant + 100)

/-- The transcript coefficient is positive and independent of alphabet size. -/
theorem witnessTranscriptConstant_pos : 0 < witnessTranscriptConstant := by
  unfold witnessTranscriptConstant
  linarith [witnessDecisionConstant_nonneg]

/-- Once the current descriptor is fixed, exactly one recursive child remains. -/
noncomputable def witnessContinuation (d : WitnessDescriptor n V) (x : CWord n V) :
    List (WitnessNode V) :=
  if d.1 then witnessTranscript (n / 2) (witnessLeft x)
  else if witnessCross d then []
  else witnessTranscript (n - n / 2) (witnessRight x)

/-- The canonical transcript has an unconditional square-root exact dual.
Retaining every descriptor, rather than projecting at each node, is essential. -/
theorem witnessTranscript_hasDual (n : ℕ) :
    HasDual (witnessTranscript (V := V) n) (witnessTranscriptConstant * Real.sqrt n) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n ≤ 1
      · apply (hasDual_const (f := witnessTranscript (V := V) n) (fun x y => by
          rw [witnessTranscript, dif_pos hn]
          rw [witnessTranscript, dif_pos hn])).mono
        exact mul_nonneg witnessTranscriptConstant_pos.le (Real.sqrt_nonneg _)
      · have hn' : 1 < n := by omega
        have hl : n / 2 < n := by omega
        have hr : n - n / 2 < n := by omega
        have hsL := sqrt_three_quarters_le (show 4 * (n / 2) ≤ 3 * n by omega)
        have hsR := sqrt_three_quarters_le (show 4 * (n - n / 2) ≤ 3 * n by omega)
        have hleft : HasDual
            (fun x : CWord n V => witnessTranscript (n / 2) (witnessLeft x))
            (witnessTranscriptConstant * ((7 / 8 : ℝ) * Real.sqrt n)) := by
          have hh := (ih (n / 2) hl).pullback
            (childLeftIndex_injective (n / 2) (Nat.div_le_self n 2))
          apply (hh.ofEq (fun _ => rfl)).mono
          exact mul_le_mul_of_nonneg_left hsL witnessTranscriptConstant_pos.le
        have hright : HasDual
            (fun x : CWord n V => witnessTranscript (n - n / 2) (witnessRight x))
            (witnessTranscriptConstant * ((7 / 8 : ℝ) * Real.sqrt n)) := by
          have hh := (ih (n - n / 2) hr).pullback
            (childRightIndex_injective (n := n) (n / 2))
          apply (hh.ofEq (fun _ => rfl)).mono
          exact mul_le_mul_of_nonneg_left hsR witnessTranscriptConstant_pos.le
        have hbranch (d : WitnessDescriptor n V) : HasDual (witnessContinuation d)
            (witnessTranscriptConstant * ((7 / 8 : ℝ) * Real.sqrt n)) := by
          unfold witnessContinuation
          split_ifs
          · exact hleft
          · exact (hasDual_const (fun _ _ => rfl)).mono
              (mul_nonneg witnessTranscriptConstant_pos.le (by positivity))
          · exact hright
        have hpair := (witnessDescriptor_hasDual (V := V) hn').adaptiveCall hbranch
        have hrec : HasDual (witnessTranscript (V := V) n)
            ((coloredSqrtConstant + 100) * Real.sqrt n +
              witnessTranscriptConstant * ((7 / 8 : ℝ) * Real.sqrt n)) := by
          apply hpair.ofKer
          intro x y
          rw [witnessTranscript_step hn' x, witnessTranscript_step hn' y]
          change _ ↔ witnessNodeOf (witnessDescriptor hn' x) ::
            witnessContinuation (witnessDescriptor hn' x) x =
            witnessNodeOf (witnessDescriptor hn' y) :: witnessContinuation (witnessDescriptor hn' y) y
          rw [List.cons.injEq, Prod.mk.injEq]
          exact and_congr witnessNodeOf_injective.eq_iff.symm Iff.rfl
        apply hrec.mono
        unfold witnessTranscriptConstant
        ring_nf
        exact le_rfl

end MonoidProduct.ColoredInversion
