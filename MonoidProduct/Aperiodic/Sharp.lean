import MonoidProduct.Aperiodic.Sharp.Envelope
import MonoidProduct.Aperiodic.Sharp.Estimate
import MonoidProduct.Aperiodic.Sharp.RegularHeight
import MonoidProduct.Aperiodic.Sharp.Transition
import MonoidProduct.Aperiodic.Sharp.Witness

set_option linter.style.header false

/-!
# Sharp cube-root dependence for aperiodic product

For every finite aperiodic monoid of order N, the full product of n letters
has query complexity at most min(n, 2^(19215 N^(1/3)) √n). Adjoining a unit
extends the theorem to nonempty semigroup words. Both the native and one-hot
oracle bounds use error 1/3. The constants here are explicit upper bounds.

The dual bound is uniform over the letter map. The matching lower bound
`Sharp.cubeRoot_inverse_witness` uses one inverse monoid for all sufficiently
long words at a given size budget. The two-sided envelope estimate also
covers shorter words by reducing the size budget.
-/

namespace MonoidProduct

open BlockTriangular QuantumQueryComplexity

private theorem exponentConst_eq : Sharp.exponentConst 16 = 19215 := by
  norm_num [Sharp.exponentConst]

section Monoid
variable {M : Type} [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M] {n : ℕ}

/-- A square-root dual family for every finite letter map into an aperiodic monoid. -/
theorem aperiodic_root_sharp :
    DiagonalRootFamily M
      (2 ^ (19200 * (Fintype.card M : ℝ) ^ (1 / 3 : ℝ))) := by
  have h := Sharp.solve_real (M := M) Sharp.ideal_estimate
  simpa only [show (200 : ℝ) * ((16 : ℕ) + (80 : ℝ)) = 19200 by norm_num] using h

/-- The sharp size exponent for the full monoid product, with a whole letter per query. -/
theorem aperiodic_qQuery_sharp :
    (qQuery (orderedProd : (Fin n → M) → M) (1 / 3) : ℝ) ≤
      min (n : ℝ) ((2 : ℝ) ^ (19215 * (Fintype.card M : ℝ) ^ (1 / 3 : ℝ)) * Real.sqrt n) := by
  simpa only [wordProd, id_eq, Sharp.upper, exponentConst_eq] using
    Sharp.qQuery_bound (M := M) (n := n) Sharp.ideal_estimate

/-- The same bound for the one-hot XOR oracle. -/
theorem aperiodic_oneHotQQuery_sharp :
    (oneHotQQuery (orderedProd : (Fin n → M) → M) (1 / 3) : ℝ) ≤
      min (n : ℝ) ((2 : ℝ) ^ (19215 * (Fintype.card M : ℝ) ^ (1 / 3 : ℝ)) * Real.sqrt n) := by
  simpa only [wordProd, id_eq, Sharp.upper, exponentConst_eq] using
    Sharp.oneHotQQuery_bound (M := M) (n := n) Sharp.ideal_estimate

end Monoid

section Semigroup
variable {S : Type} [Semigroup S] [Fintype S] [DecidableEq S] [IsAperiodicSemigroup S]
  [Nonempty S] {n : ℕ}

/-- The sharp size exponent for nonempty words over an aperiodic semigroup.
The extra element in the order bound is the adjoined identity. -/
theorem aperiodic_semigroup_qQuery_sharp :
    (qQuery (semigroupProd n : (Fin (n + 1) → S) → S) (1 / 3) : ℝ) ≤
      min ((n + 1 : ℕ) : ℝ)
        ((2 : ℝ) ^ (19215 * ((Fintype.card S : ℝ) + 1) ^ (1 / 3 : ℝ)) *
          Real.sqrt (n + 1 : ℕ)) := by
  simpa only [Sharp.upper, exponentConst_eq, Nat.cast_add, Nat.cast_one] using
    Sharp.semigroup_qQuery_bound (S := S) (n := n) Sharp.ideal_estimate

/-- The nonempty semigroup product bound for the one-hot XOR oracle. -/
theorem aperiodic_semigroup_oneHotQQuery_sharp :
    (oneHotQQuery (semigroupProd n : (Fin (n + 1) → S) → S) (1 / 3) : ℝ) ≤
      min ((n + 1 : ℕ) : ℝ)
        ((2 : ℝ) ^ (19215 * ((Fintype.card S : ℝ) + 1) ^ (1 / 3 : ℝ)) *
          Real.sqrt (n + 1 : ℕ)) := by
  simpa only [Sharp.upper, exponentConst_eq, Nat.cast_add, Nat.cast_one] using
    Sharp.semigroup_oneHotQQuery_bound (S := S) (n := n) Sharp.ideal_estimate

end Semigroup

/-- Worst-case upper bound over all finite aperiodic monoids of order at most N. -/
theorem aperiodicEnvelope_le_sharp {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    aperiodicEnvelope N n ≤
      min (n : ℝ) ((2 : ℝ) ^ (19215 * (N : ℝ) ^ (1 / 3 : ℝ)) * Real.sqrt n) := by
  simpa only [Sharp.upper, exponentConst_eq] using
    Sharp.envelope_upper Sharp.ideal_estimate hN n

/-- For sufficiently large size and length, the logarithm of the worst-case overhead
over square-root cost is within absolute factors of the smaller of ∛N and log₂ n. -/
theorem aperiodic_envelope_sharp {N n : ℕ} (hN : 2 ^ 27 ≤ N) (hn : 2 ^ 2048 ≤ n) :
    Sharp.envelopeScale N n / 160 ≤ Real.logb 2 (aperiodicEnvelope N n / Real.sqrt n) ∧
    Real.logb 2 (aperiodicEnvelope N n / Real.sqrt n) ≤ 19215 * Sharp.envelopeScale N n := by
  simpa only [exponentConst_eq] using Sharp.envelope_log_bounds Sharp.ideal_estimate hN hn

end MonoidProduct
