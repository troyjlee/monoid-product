import MonoidProduct.Stock.ColoredDefs
import MonoidProduct.Stock.OptimizationWitness
import MonoidProduct.Infix.CappedQueryAdaptive
import QuantumQueryComplexity.Quantum.PostQuery

/-!
# Authentic full-value extremum preparations

A native bounded-error maximum finder is followed by a physical query at its
reported index. Thus every output is an authentic input record, even on the
algorithm's error branches. Red-minimum and blue-maximum scores are supplied
separately, with absent-color sentinels.
-/
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.ColoredInversion

open QuantumQueryComplexity
open MonoidProduct.Stock.Optimization
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

variable {I S A : Type} [Fintype I] [DecidableEq I] [LinearOrder I] [Nonempty I]
  [Fintype S] [DecidableEq S] [Inhabited S] [Fintype A] [LinearOrder A] [Nonempty A]

/-- The authentic full record at the canonical maximum-finding index. -/
noncomputable def extremumRecord (value : I → S → A) (x : I → S) : I × S :=
  let i := (ofLex (maximumWithIndex value x)).2
  (i, x i)

/-- The canonical extremum record really occurs at its claimed coordinate. -/
theorem extremumRecord_authentic (value : I → S → A) (x : I → S) :
    x (extremumRecord value x).1 = (extremumRecord value x).2 := rfl

/-- Its score dominates every score in the queried coordinate set. -/
theorem extremumRecord_maximal (value : I → S → A) (x : I → S) (i : I) :
    value i (x i) ≤ value (extremumRecord value x).1 (extremumRecord value x).2 := by
  have h := le_maximumWithIndex value x i
  rw [maximumWithIndex_authentic] at h
  exact h

/-- Ignore the alleged value and replace it with the freshly queried full record. -/
def extremumVerify (o : Lex (A × I)) (ans : Fin 1 → Option S) : I × S :=
  ((ofLex o).2, (ans 0).getD default)

/-- Verification always produces the queried record at the selected physical index. -/
theorem extremumVerify_actual (x : I → S) (o : Lex (A × I)) :
    extremumVerify o (fun _ => Option.map x (some (ofLex o).2)) =
      ((ofLex o).2, x (ofLex o).2) := by simp [extremumVerify]

/-- An actual native-query preparation always returns an authentic record, and
returns the exact canonical maximum record with probability at least `15/16`.
Its cap is an absolute constant times the square root of the coordinate count. -/
theorem exists_authenticMaximum (value : I → S → A) :
    ∃ P : Preparation I S (I × S),
      (∀ x, P.cost x ≤ (49 * uniformExtractionConstant + 1) * Real.sqrt (Fintype.card I)) ∧
      (∀ x o, 0 < P.prob x o → x o.1 = o.2) ∧
      (∀ x, (15 / 16 : ℝ) ≤ P.prob x (extremumRecord value x)) := by
  classical
  obtain ⟨q, hq, hcap⟩ := maximumWithIndex_queryCounts value
  obtain ⟨W, hW, hdW, alg, halg⟩ := hq
  letI := hW
  letI := hdW
  let verified := alg.postQuery (fun o (_ : Fin 1) => some (ofLex o).2) q (extremumVerify (S := S))
  let P : Preparation I S (I × S) := ofQAlg verified (q + 1)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x
    change ((q + 1 : ℕ) : ℝ) ≤ _
    have hs : 1 ≤ Real.sqrt (Fintype.card I : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
    have hC : 0 ≤ uniformExtractionConstant := by norm_num [uniformExtractionConstant]
    push_cast
    nlinarith
  · intro x o ho
    change 0 < (ofQAlg verified (q + 1)).prob x o at ho
    rw [ofQAlg_prob] at ho
    obtain ⟨raw, he⟩ := postQuery_exists_of_pos alg
      (fun o (_ : Fin 1) => some (ofLex o).2) q (extremumVerify (S := S)) x o ho
    rw [extremumVerify_actual] at he
    rw [← he]
  · intro x
    have hcarry := sum_prob_le_postQuery alg
      (fun o (_ : Fin 1) => some (ofLex o).2) q (extremumVerify (S := S)) x
      {maximumWithIndex value x} {extremumRecord value x} (by
        intro o ho
        have he := Finset.mem_singleton.mp ho
        subst o
        simp only [Finset.mem_singleton, extremumVerify_actual]
        rfl)
    simp only [Finset.sum_singleton] at hcarry
    have hraw := halg x
    change 1 - (1 / 16 : ℝ) ≤ alg.prob x q (maximumWithIndex value x) at hraw
    change (15 / 16 : ℝ) ≤ (ofQAlg verified (q + 1)).prob x _
    rw [ofQAlg_prob]
    have hraw' : (15 / 16 : ℝ) ≤ alg.prob x q (maximumWithIndex value x) := by
      convert hraw using 1 <;> norm_num
    exact hraw'.trans hcarry

/-- Select one authentic capped extremum preparation. -/
noncomputable def authenticMaximum (value : I → S → A) : Preparation I S (I × S) :=
  Classical.choose (exists_authenticMaximum value)

/-- The authentic extremum preparation's inputwise physical-query cap. -/
theorem authenticMaximum_cost (value : I → S → A) (x : I → S) :
    (authenticMaximum value).cost x ≤
      (49 * uniformExtractionConstant + 1) * Real.sqrt (Fintype.card I) :=
  (Classical.choose_spec (exists_authenticMaximum value)).1 x

/-- Even an incorrect extremum output is an authentic physical record. -/
theorem authenticMaximum_verified (value : I → S → A) (x : I → S) (o : I × S)
    (ho : 0 < (authenticMaximum value).prob x o) : x o.1 = o.2 :=
  (Classical.choose_spec (exists_authenticMaximum value)).2.1 x o ho

/-- The exact maximum record has probability at least `15/16`. -/
theorem authenticMaximum_correct (value : I → S → A) (x : I → S) :
    (15 / 16 : ℝ) ≤ (authenticMaximum value).prob x (extremumRecord value x) :=
  (Classical.choose_spec (exists_authenticMaximum value)).2.2 x

variable {V : Type} [LinearOrder V]

/-- Maximizing this reversed score minimizes the red value; other colors score
negative infinity in the reversed order. -/
def redMinimumScore : CRecord V → OrderDual (WithTop V)
  | .red a => OrderDual.toDual (a : WithTop V)
  | _ => OrderDual.toDual (⊤ : WithTop V)

/-- Maximizing this score finds the largest blue value; other colors score
negative infinity. -/
def blueMaximumScore : CRecord V → WithBot V
  | .blue b => b
  | _ => ⊥

end MonoidProduct.ColoredInversion
