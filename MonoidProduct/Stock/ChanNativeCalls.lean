import MonoidProduct.Stock.ChanProgram
import QuantumQueryComplexity.Quantum.UniformHasDual
import QuantumQueryComplexity.Quantum.Plurality

/-!
# Native quantum calls for the Chan optimizer

These constructors retain an actual native `QAlg` witness behind every call.
Uniform dual extraction gives error `1/16`, and a proved plurality circuit
provides exponentially small depth error with linear amplification overhead.
-/

namespace MonoidProduct.Stock.Chan

open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {I S O : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O]

namespace Call

/-- Bundle a literal native fixed-budget quantum algorithm as a prepared call. -/
def ofQAlg {W : Type} [Fintype W] [DecidableEq W] (A : QAlg I S O W) (q : ℕ) :
    Call I S O where
  preparation := Preparation.ofQAlg A q
  cap := q
  cost_le _ := le_rfl

/-- Bundling preserves the complete measured outcome distribution. -/
theorem ofQAlg_prob {W : Type} [Fintype W] [DecidableEq W] (A : QAlg I S O W)
    (q : ℕ) (x : I → S) (o : O) :
    (ofQAlg A q).preparation.prob x o = A.prob x q o := Preparation.ofQAlg_prob A q x o

/-- An actual native QueryCounts witness supplies an honest capped call with
the same success guarantee. No empty-infimum argument is used. -/
theorem exists_of_queryCounts {f : (I → S) → O} {q : ℕ} {ε : ℝ}
    (hq : q ∈ QueryCounts (id : (I → S) → I → S) f ε) :
    ∃ T : Call I S O, T.cap = q ∧
      ∀ x, 1 - ε ≤ T.preparation.prob x (f x) := by
  obtain ⟨W, hW, hdW, A, hA⟩ := hq
  let _ := hW
  let _ := hdW
  exact ⟨ofQAlg A q, rfl, fun x => by rw [ofQAlg_prob]; exact hA x⟩

/-- Native plurality amplification of a uniform dual extraction: error
`8^(-(k+1))`, physical cap at most `8(k+1)*8192*(1+c)`. -/
theorem exists_amplified_of_hasDual [Nonempty O] {f : (I → S) → O} {c : ℝ}
    (h : HasDual f c) (hc : 0 ≤ c) (k : ℕ) :
    ∃ T : Call I S O,
      (T.cap : ℝ) ≤ (8 * (k + 1) : ℕ) * uniformExtractionConstant * (1 + c) ∧
      ∀ x, (IdealCall.deterministic T f).error x ≤ (1 / 8 : ℝ) ^ (k + 1) := by
  classical
  obtain ⟨K, hK, P, hP⟩ := h.hasDualOn
  let _ := hK
  let _ := Classical.decEq K
  obtain ⟨q, hq, hcap⟩ := exists_algorithm_of_dualPairOn_uniform P hP hc
  obtain ⟨W, hW, hdW, A, hA⟩ := hq
  let _ := hW
  let _ := hdW
  obtain ⟨W', hW', hdW', A', hA'⟩ := amplify_plurality
    (show ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg I S O W),
      ComputesWithErrorOn A q id f (1 / 16) from ⟨W, hW, hdW, A, hA⟩)
    (8 * (k + 1) - 1)
  let _ := hW'
  let _ := hdW'
  have hr : 8 * (k + 1) - 1 + 1 = 8 * (k + 1) := by omega
  have hh : (8 * (k + 1) - 1 + 2) / 2 = 4 * (k + 1) := by omega
  rw [hr, hh] at hA'
  refine ⟨ofQAlg A' (8 * (k + 1) * q), ?_, ?_⟩
  · change ((8 * (k + 1) * q : ℕ) : ℝ) ≤ _
    have hm := mul_le_mul_of_nonneg_left hcap
      (Nat.cast_nonneg (8 * (k + 1)) : (0 : ℝ) ≤ (8 * (k + 1) : ℕ))
    simpa [Nat.cast_mul, mul_assoc] using hm
  · intro x
    rw [IdealCall.deterministic_error, ofQAlg_prob]
    have he : (1 + (1 / 16 : ℝ)) ^ (8 * (k + 1)) / 2 ^ (4 * (k + 1)) ≤
        (1 / 8 : ℝ) ^ (k + 1) := by
      rw [pow_mul, pow_mul, ← div_pow]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    have ha := hA' x
    change 1 - ((1 + (1 / 16 : ℝ)) ^ (8 * (k + 1)) / 2 ^ (4 * (k + 1))) ≤
      A'.prob x (8 * (k + 1) * q) (f x) at ha
    linarith

end Call

end MonoidProduct.Stock.Chan
