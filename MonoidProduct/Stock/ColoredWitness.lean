import MonoidProduct.Stock.ColoredWitnessNative

/-!
# Unconditional native colored-inversion witness bound

The attained query count is bounded by an absolute constant times `sqrt n`.
The canonical function reports `none` exactly on negative inputs. The actual
verified algorithm never emits a false pair, reports `none` with certainty on
negative inputs, and finds a genuine pair with probability at least `15/16`
on positive inputs. Its empty-input query count is zero.
-/
namespace MonoidProduct.ColoredInversion

open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

variable {V : Type} [Fintype V] [LinearOrder V] {n : ℕ}

/-- An attained native query count for the exact finite canonical witness,
including its final physical pair-verification queries. -/
theorem witness_queryCounts (n : ℕ) :
    ∃ q : ℕ, q ∈ QueryCounts (id : CWord n V → CWord n V) (witnessCanonical n) (1 / 16) ∧
      (q : ℝ) ≤ witnessQueryConstant * Real.sqrt n := by
  obtain ⟨q, W, hW, hdW, A, hcap, hcorrect, _⟩ := exists_verifiedWitnessAlgorithm (V := V) n
  letI := hW
  letI := hdW
  refine ⟨q, ⟨W, inferInstance, inferInstance, A, ?_⟩, hcap⟩
  intro x
  change 1 - (1 / 16 : ℝ) ≤ A.prob x q (witnessCanonical n x)
  convert hcorrect x using 1 <;> norm_num

/-- Standard bounded-error native query complexity of returning an actual
canonical witness is uniformly `O(sqrt n)`. -/
theorem witness_qQuery_le (n : ℕ) :
    (qQuery (witnessCanonical (V := V) n) (1 / 3) : ℝ) ≤
      witnessQueryConstant * Real.sqrt n := by
  obtain ⟨q, hq, hcap⟩ := witness_queryCounts (V := V) n
  have hh : qQuery (witnessCanonical (V := V) n) (1 / 3) ≤ q :=
    Nat.sInf_le (queryCounts_mono (by norm_num) hq)
  exact (Nat.cast_le.mpr hh).trans hcap

/-- Physical verification forces a negative input's output to be `none` with certainty. -/
theorem verifiedWitness_negative_none {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (CRecord V) (Option (Fin n × Fin n)) W) (q : ℕ)
    (hsound : ∀ x p, 0 < A.prob x q (some p) → IsWitness x p.1 p.2)
    (x : CWord n V) (hx : CIP n x = false) : A.prob x q none = 1 := by
  have hz (p : Fin n × Fin n) : A.prob x q (some p) = 0 := by
    apply le_antisymm _ (A.prob_nonneg x q (some p))
    by_contra hn
    have hw := hsound x p (lt_of_not_ge hn)
    have hh := (cip_eq_true x).mpr ⟨p.1, p.2, hw⟩
    simp [hx] at hh
  have hs := (Preparation.ofQAlg A q).sum_prob x
  simp only [ofQAlg_prob, Fintype.sum_option, hz, Finset.sum_const_zero, add_zero] at hs
  exact hs

/-- Correct canonical output already supplies the promised positive-input
success mass, even if other error outcomes happen to be valid witnesses too. -/
theorem verifiedWitness_positive_mass {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (CRecord V) (Option (Fin n × Fin n)) W) (q : ℕ)
    (hcorrect : ∀ x, (15 / 16 : ℝ) ≤ A.prob x q (witnessCanonical n x))
    (x : CWord n V) (hx : CIP n x = true) :
    (15 / 16 : ℝ) ≤ ∑ p : Fin n × Fin n, A.prob x q (some p) := by
  cases hc : witnessCanonical n x with
  | none =>
      have hn := (witnessCanonical_none_iff x).mp hc
      simp [hx] at hn
  | some p =>
      have hh := hcorrect x
      rw [hc] at hh
      exact hh.trans (Finset.single_le_sum (fun b _ => A.prob_nonneg x q (some b))
        (Finset.mem_univ p))

/-- Genuine one-sided native witness search: a literal square-root query cap,
no false emitted pairs on any branch, certainty on negative inputs, and at least
`15/16` witness-finding probability on positive inputs. -/
theorem exists_oneSidedWitnessAlgorithm (n : ℕ) :
    ∃ (q : ℕ) (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Fin n) (CRecord V) (Option (Fin n × Fin n)) W),
      (q : ℝ) ≤ witnessQueryConstant * Real.sqrt n ∧
      (∀ x, CIP n x = false → A.prob x q none = 1) ∧
      (∀ x, CIP n x = true →
        (15 / 16 : ℝ) ≤ ∑ p : Fin n × Fin n, A.prob x q (some p)) ∧
      (∀ x p, 0 < A.prob x q (some p) → IsWitness x p.1 p.2) := by
  obtain ⟨q, W, hW, hdW, A, hcap, hcorrect, hverified⟩ := exists_verifiedWitnessAlgorithm (V := V) n
  letI := hW
  letI := hdW
  exact ⟨q, W, inferInstance, inferInstance, A, hcap,
    verifiedWitness_negative_none A q hverified,
    verifiedWitness_positive_mass A q hcorrect, hverified⟩

end MonoidProduct.ColoredInversion
