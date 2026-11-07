import MonoidProduct.Stock.ColoredExtrema
import QuantumQueryComplexity.Quantum.Plurality

/-!
# Depth-dependent authentic extrema amplification

At depth `k`, eight times `k+1` native quantum maximum-finding runs followed by
one physical verification query give error at most `8^(-(k+1))`. The deterministic
cap is linear in `k+1` and square-root in the physical coordinate count, as
required by the cached-prefix routine.
-/
namespace MonoidProduct.ColoredInversion

open QuantumQueryComplexity
open MonoidProduct.Stock.Optimization
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {I S A : Type} [Fintype I] [DecidableEq I] [LinearOrder I] [Nonempty I]
  [Fintype S] [DecidableEq S] [Inhabited S] [Fintype A] [LinearOrder A] [Nonempty A]

/-- A depth-dependent actual preparation with authentic outputs, exponentially
small error, and a deterministic `O((k+1)√m)` query cap. -/
theorem exists_authenticMaximumAtDepth (value : I → S → A) (k : ℕ) :
    ∃ P : Preparation I S (I × S),
      (∀ x, P.cost x ≤ (8 * (k + 1) : ℕ) *
        (49 * uniformExtractionConstant + 1) * Real.sqrt (Fintype.card I)) ∧
      (∀ x o, 0 < P.prob x o → x o.1 = o.2) ∧
      (∀ x, 1 - (1 / 8 : ℝ) ^ (k + 1) ≤ P.prob x (extremumRecord value x)) := by
  classical
  obtain ⟨q, hq, hcap⟩ := maximumWithIndex_queryCounts value
  obtain ⟨W, hW, hdW, alg, halg⟩ := hq
  letI := hW
  letI := hdW
  obtain ⟨W', hW', hdW', alg', halg'⟩ := amplify_plurality
    (show ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg I S (Lex (A × I)) W), ComputesWithErrorOn A q id
        (maximumWithIndex value) (1 / 16) from ⟨W, hW, hdW, alg, halg⟩)
    (8 * (k + 1) - 1)
  letI := hW'
  letI := hdW'
  have hr : 8 * (k + 1) - 1 + 1 = 8 * (k + 1) := by omega
  have hhalf : (8 * (k + 1) - 1 + 2) / 2 = 4 * (k + 1) := by omega
  rw [hr, hhalf] at halg'
  let T := 8 * (k + 1) * q
  let verified := alg'.postQuery (fun o (_ : Fin 1) => some (ofLex o).2) T
    (extremumVerify (S := S))
  let P : Preparation I S (I × S) := ofQAlg verified (T + 1)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x
    change ((8 * (k + 1) * q + 1 : ℕ) : ℝ) ≤ _
    have hs : 1 ≤ Real.sqrt (Fintype.card I : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
    have hq' : (q : ℝ) ≤ 49 * uniformExtractionConstant * Real.sqrt (Fintype.card I) := by
      norm_num [uniformExtractionConstant] at hcap ⊢
      linarith
    have hm := mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (8 * (k + 1)) (α := ℝ))
    have hn : (1 : ℝ) ≤ (8 * (k + 1) : ℕ) := by norm_cast; omega
    have hlast : 1 ≤ (8 * (k + 1) : ℕ) * Real.sqrt (Fintype.card I) :=
      by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hs)]
    push_cast at hm hlast ⊢
    nlinarith
  · intro x o ho
    change 0 < (ofQAlg verified (T + 1)).prob x o at ho
    rw [ofQAlg_prob] at ho
    obtain ⟨raw, he⟩ := postQuery_exists_of_pos alg'
      (fun o (_ : Fin 1) => some (ofLex o).2) T (extremumVerify (S := S)) x o ho
    rw [extremumVerify_actual] at he
    rw [← he]
  · intro x
    have hcarry := sum_prob_le_postQuery alg'
      (fun o (_ : Fin 1) => some (ofLex o).2) T (extremumVerify (S := S)) x
      {maximumWithIndex value x} {extremumRecord value x} (by
        intro o ho
        have he := Finset.mem_singleton.mp ho
        subst o
        simp only [Finset.mem_singleton, extremumVerify_actual]
        rfl)
    simp only [Finset.sum_singleton] at hcarry
    have herror : (1 + (1 / 16 : ℝ)) ^ (8 * (k + 1)) / 2 ^ (4 * (k + 1)) ≤
        (1 / 8 : ℝ) ^ (k + 1) := by
      rw [pow_mul, pow_mul, ← div_pow]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    have hraw := halg' x
    change 1 - ((1 + (1 / 16 : ℝ)) ^ (8 * (k + 1)) / 2 ^ (4 * (k + 1))) ≤
      alg'.prob x T (maximumWithIndex value x) at hraw
    change 1 - (1 / 8 : ℝ) ^ (k + 1) ≤ (ofQAlg verified (T + 1)).prob x _
    rw [ofQAlg_prob]
    linarith

/-- Select the concrete depth-amplified authentic maximum preparation. -/
noncomputable def authenticMaximumAtDepth (value : I → S → A) (k : ℕ) :
    Preparation I S (I × S) := Classical.choose (exists_authenticMaximumAtDepth value k)

/-- Its deterministic physical-query cap is linear in depth and square-root in size. -/
theorem authenticMaximumAtDepth_cost (value : I → S → A) (k : ℕ) (x : I → S) :
    (authenticMaximumAtDepth value k).cost x ≤ (8 * (k + 1) : ℕ) *
      (49 * uniformExtractionConstant + 1) * Real.sqrt (Fintype.card I) :=
  (Classical.choose_spec (exists_authenticMaximumAtDepth value k)).1 x

/-- Every output remains authentic regardless of the amplification depth. -/
theorem authenticMaximumAtDepth_verified (value : I → S → A) (k : ℕ) (x : I → S)
    (o : I × S) (ho : 0 < (authenticMaximumAtDepth value k).prob x o) : x o.1 = o.2 :=
  (Classical.choose_spec (exists_authenticMaximumAtDepth value k)).2.1 x o ho

/-- The exact extremum error is at most the geometric allowance `8^(-(k+1))`. -/
theorem authenticMaximumAtDepth_correct (value : I → S → A) (k : ℕ) (x : I → S) :
    1 - (1 / 8 : ℝ) ^ (k + 1) ≤
      (authenticMaximumAtDepth value k).prob x (extremumRecord value x) :=
  (Classical.choose_spec (exists_authenticMaximumAtDepth value k)).2.2 x

end MonoidProduct.ColoredInversion
