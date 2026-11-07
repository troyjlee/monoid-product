import MonoidProduct.Stock.ColoredPartialSummary
import MonoidProduct.Stock.ColoredGeometry

/-! Concrete one-sided compatibility tests used by geometric prefix growth. -/
namespace MonoidProduct.ColoredInversion
open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
variable {n : ℕ} {V : Type} [LinearOrder V] [Fintype V]

/-- Depth-five authentic extrema give a test on every finite set, including empty sets. -/
noncomputable def setIncompatibilityTest (S : Finset (Fin n)) :
    Preparation (Fin n) (CRecord V) Bool :=
  (psSummaryOnSet S 5).relabel psIncompatible

/-- A positive test result is always a genuine incompatibility certificate. -/
theorem setIncompatibilityTest_sound (S : Finset (Fin n)) (x : CWord n V)
    (h : 0 < (setIncompatibilityTest S).prob x true) : ¬Compatible x S := by
  classical
  rw [setIncompatibilityTest, relabel_prob] at h
  by_contra hc
  have hz : (∑ s, if psIncompatible s = true then (psSummaryOnSet S 5).prob x s else 0) ≤ 0 := by
    apply Finset.sum_nonpos
    intro s _
    split_ifs with he
    · exact le_of_not_gt fun hs => psIncompatible_sound (psSummaryOnSet_honest S 5 x s hs) he hc
    · exact le_rfl
  linarith

/-- Compatible sets never cause a false positive. -/
theorem setIncompatibilityTest_compatible (S : Finset (Fin n)) (x : CWord n V)
    (hc : Compatible x S) : (setIncompatibilityTest S).prob x true = 0 := by
  apply le_antisymm _ ((setIncompatibilityTest S).prob_nonneg x true)
  exact le_of_not_gt fun h => setIncompatibilityTest_sound S x h hc

/-- The fixed test misses an incompatible set with probability at most 1/40000. -/
theorem setIncompatibilityTest_miss (S : Finset (Fin n)) (x : CWord n V)
    (hc : ¬Compatible x S) : (setIncompatibilityTest S).prob x false ≤ 1/40000 := by
  classical
  have he := (psIncompatible_iff_not_compatible (psExactSummary_exact x S)).mpr hc
  have hp : (psSummaryOnSet S 5).prob x (psExactSummary x S) ≤
      (setIncompatibilityTest S).prob x true := by
    rw [setIncompatibilityTest, relabel_prob]
    have h := Finset.single_le_sum (s := Finset.univ) (a := psExactSummary x S)
      (f := fun s => if psIncompatible s = true then (psSummaryOnSet S 5).prob x s else 0)
      (fun s _ => by split_ifs; exact (psSummaryOnSet S 5).prob_nonneg x s; rfl)
      (Finset.mem_univ _)
    simpa [he] using h
  have hs := psSummaryOnSet_success S 5 x
  have ht := (setIncompatibilityTest S).sum_prob x
  simp only [Fintype.sum_bool] at ht
  norm_num at hs
  linarith

/-- The physical query charge is bounded by 96 times the extrema constant times root size. -/
theorem setIncompatibilityTest_cost (S : Finset (Fin n)) (x : CWord n V) :
    (setIncompatibilityTest S).cost x ≤
      96 * (49 * uniformExtractionConstant + 1) * Real.sqrt S.card := by
  simpa only [setIncompatibilityTest, relabel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    show (16 : ℝ) * (5 + 1) = 96 by norm_num] using psSummaryOnSet_cost S 5 x
end MonoidProduct.ColoredInversion
