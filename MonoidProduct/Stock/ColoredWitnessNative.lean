import MonoidProduct.Stock.ColoredWitnessSemantics
import MonoidProduct.Stock.ColoredWitnessDual
import QuantumQueryComplexity.Quantum.UniformHasDual
import QuantumQueryComplexity.Quantum.PostQuery

/-!
# Native bounded-query colored-inversion witness search

The canonical transcript is decoded once to a finite pair of physical indices.
Uniform dual extraction is followed by two actual full-record queries. The
verification wrapper never returns a false witness, even on its error branches,
and preserves the exact canonical answer with probability at least `15/16`.
-/
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option synthInstance.maxSize 2048

namespace MonoidProduct.ColoredInversion

open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

variable {V : Type} [Fintype V] [LinearOrder V] {n : ℕ}

/-- Convert decoded natural coordinates to bounded physical indices, rejecting
out-of-range pairs. This map is defined on every possible transcript output. -/
def witnessBounded (n : ℕ) : Option (ℕ × ℕ) → Option (Fin n × Fin n)
  | none => none
  | some (i, j) => if h : i < n ∧ j < n then some (⟨i, h.1⟩, ⟨j, h.2⟩) else none

/-- The exact canonical witness, with bounded physical output coordinates. -/
noncomputable def witnessCanonical (n : ℕ) (x : CWord n V) : Option (Fin n × Fin n) :=
  witnessBounded n (witnessOutput n x)

/-- Every nonempty canonical output is a genuine chronological red-blue witness. -/
theorem witnessCanonical_some_sound (x : CWord n V) {p : Fin n × Fin n}
    (h : witnessCanonical n x = some p) : IsWitness x p.1 p.2 := by
  cases ho : witnessOutput n x with
  | none => simp [witnessCanonical, ho, witnessBounded] at h
  | some ij =>
    rcases ij with ⟨i, j⟩
    obtain ⟨hi, hj, hw⟩ := witnessOutput_some_sound x ho
    simp only [witnessCanonical, ho, witnessBounded,
      dite_eq_left (show i < n ∧ j < n from ⟨hi, hj⟩), Option.some.injEq] at h
    cases h
    exact hw

/-- The bounded canonical output is empty exactly when the input has no witness. -/
theorem witnessCanonical_none_iff (x : CWord n V) :
    witnessCanonical n x = none ↔ CIP n x = false := by
  rw [← witnessOutput_none_iff x]
  cases ho : witnessOutput n x with
  | none => simp [witnessCanonical, ho, witnessBounded]
  | some ij =>
    rcases ij with ⟨i, j⟩
    obtain ⟨hi, hj, _⟩ := witnessOutput_some_sound x ho
    simp [witnessCanonical, ho, witnessBounded, hi, hj]

/-- One final deterministic projection of the retained transcript gives a finite
canonical output, at exactly the single factor-two postcomposition cost. -/
theorem witnessCanonical_hasDual (n : ℕ) :
    HasDual (witnessCanonical (V := V) n)
      (2 * (witnessTranscriptConstant * Real.sqrt n)) := by
  exact HasDual.postcomp
    (mul_nonneg witnessTranscriptConstant_pos.le (Real.sqrt_nonneg _))
    (witnessTranscript_hasDual (V := V) n)
    (fun t => witnessBounded n (witnessDecode n t))

/-- Uniform extraction yields an attained literal query count for the canonical
finite witness, independently of the value alphabet's cardinality. -/
theorem witnessCanonical_queryCounts (n : ℕ) :
    ∃ q : ℕ,
      q ∈ QueryCounts (id : CWord n V → CWord n V) (witnessCanonical n) (1 / 16) ∧
      (q : ℝ) ≤ uniformExtractionConstant *
        (1 + 2 * (witnessTranscriptConstant * Real.sqrt n)) := by
  obtain ⟨K, hK, P, hP⟩ := (witnessCanonical_hasDual (V := V) n).hasDualOn
  let _ := hK
  let _ := Classical.decEq K
  exact exists_algorithm_of_dualPairOn_uniform P hP
    (mul_nonneg (by norm_num)
      (mul_nonneg witnessTranscriptConstant_pos.le (Real.sqrt_nonneg _)))

/-- The verifier physically queries the two proposed indices, or idles when the
raw answer is empty. Both slots count in the deterministic query budget. -/
def witnessSelect (o : Option (Fin n × Fin n)) (k : Fin 2) : Option (Fin n) :=
  o.map fun p => if k.val = 0 then p.1 else p.2

/-- Retain a proposed pair only when the two freshly queried records have the
right colors, increasing values, and chronological order. -/
def witnessVerify (o : Option (Fin n × Fin n))
    (ans : Fin 2 → Option (CRecord V)) : Option (Fin n × Fin n) :=
  o.bind fun p => if p.1 < p.2 ∧
    witnessRecordsCross ((ans 0).getD .idle) ((ans 1).getD .idle) = true
    then some p else none

/-- On physical query answers, a verified pair is exactly an authentic raw pair. -/
theorem witnessVerify_actual_some_iff (x : CWord n V)
    (o : Option (Fin n × Fin n)) (p : Fin n × Fin n) :
    witnessVerify o (fun k => Option.map x (witnessSelect o k)) = some p ↔
      o = some p ∧ IsWitness x p.1 p.2 := by
  cases o with
  | none => simp [witnessVerify]
  | some q =>
    simp only [witnessVerify, witnessSelect, Option.map_some, Option.bind_some,
      ↓reduceIte, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.one_ne_zero,
      Option.getD_some]
    by_cases h : q.1 < q.2 ∧ witnessRecordsCross (x q.1) (x q.2) = true
    · rw [ite_eq_left h]
      have hw : IsWitness x q.1 q.2 :=
        ⟨h.1, (witnessRecordsCross_eq_true _ _).mp h.2⟩
      simp only [Option.some.injEq]
      constructor
      · intro he; exact ⟨he, he ▸ hw⟩
      · exact And.left
    · rw [ite_eq_right h]
      simp only [reduceCtorEq, Option.some.injEq, false_iff, not_and]
      intro he
      subst p
      intro hw
      exact h ⟨hw.1, (witnessRecordsCross_eq_true _ _).mpr hw.2⟩

/-- Verification fixes the canonical answer, including its negative output. -/
theorem witnessVerify_canonical (x : CWord n V) :
    witnessVerify (witnessCanonical n x)
      (fun k => Option.map x (witnessSelect (witnessCanonical n x) k)) =
        witnessCanonical n x := by
  cases ho : witnessCanonical n x with
  | none => simp [witnessVerify]
  | some p =>
    exact (witnessVerify_actual_some_iff x (some p) p).mpr
      ⟨rfl, witnessCanonical_some_sound x ho⟩

/-- An absolute coefficient for native witness search, including both actual
verification queries and the additive overhead of uniform extraction. -/
noncomputable def witnessQueryConstant : ℝ :=
  uniformExtractionConstant * (1 + 2 * witnessTranscriptConstant) + 2

/-- The native witness coefficient is positive and independent of input length
and of the ordered value alphabet. -/
theorem witnessQueryConstant_pos : 0 < witnessQueryConstant := by
  have hU : 0 < uniformExtractionConstant := by norm_num [uniformExtractionConstant]
  unfold witnessQueryConstant
  nlinarith [witnessTranscriptConstant_pos]

/-- Actual finite-dimensional native witness search with a literal `C√n` query
cap. The exact canonical output has probability at least `15/16`; every pair
in the output support is a true witness. The empty input uses zero queries. -/
theorem exists_verifiedWitnessAlgorithm (n : ℕ) :
    ∃ (q : ℕ) (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Fin n) (CRecord V) (Option (Fin n × Fin n)) W),
      (q : ℝ) ≤ witnessQueryConstant * Real.sqrt n ∧
      (∀ x, (15 / 16 : ℝ) ≤ A.prob x q (witnessCanonical n x)) ∧
      (∀ x p, 0 < A.prob x q (some p) → IsWitness x p.1 p.2) := by
  by_cases hn : n = 0
  · subst n
    refine ⟨0, Unit, inferInstance, inferInstance,
      constAlg (Fin 0) (CRecord V) none, ?_, ?_, ?_⟩
    · simp
    · intro x
      have hc : witnessCanonical 0 x = none :=
        (witnessCanonical_none_iff x).mpr (witness_terminal_negative (by omega) x)
      norm_num [hc, QAlg.prob, constAlg]
    · intro x p
      exact p.1.elim0
  · obtain ⟨q, ⟨W, hW, hdW, A, hA⟩, hcap⟩ :=
      witnessCanonical_queryCounts (V := V) n
    let := hW
    let := hdW
    let B := A.postQuery witnessSelect q (witnessVerify (V := V))
    refine ⟨q + 2, PQWork (Fin n) (CRecord V) W 2, inferInstance, inferInstance,
      B, ?_, ?_, ?_⟩
    · have hs : 1 ≤ Real.sqrt (n : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
      have hU : 0 ≤ uniformExtractionConstant := by norm_num [uniformExtractionConstant]
      have hmul := mul_le_mul_of_nonneg_left hs hU
      push_cast
      unfold witnessQueryConstant
      nlinarith
    · intro x
      have hcarry := sum_prob_le_postQuery A witnessSelect q (witnessVerify (V := V)) x
        {witnessCanonical n x} {witnessCanonical n x} (by
          intro o ho
          have he := Finset.mem_singleton.mp ho
          subst o
          exact Finset.mem_singleton.mpr (witnessVerify_canonical x))
      simp only [Finset.sum_singleton] at hcarry
      have hraw := hA x
      change 1 - (1 / 16 : ℝ) ≤ A.prob x q (witnessCanonical n x) at hraw
      change (15 / 16 : ℝ) ≤ (A.postQuery witnessSelect q (witnessVerify (V := V))).prob x (q + 2) _
      linarith
    · intro x p hp
      obtain ⟨raw, he⟩ := postQuery_exists_of_pos A witnessSelect q
        (witnessVerify (V := V)) x (some p) hp
      exact ((witnessVerify_actual_some_iff x raw p).mp he).2

/-- A retained-history preparation supplied by the native verified algorithm,
with the same literal query cap, canonical success probability, and soundness. -/
theorem exists_witnessPreparation (n : ℕ) :
    ∃ P : Preparation (Fin n) (CRecord V) (Option (Fin n × Fin n)),
      (∀ x, P.cost x ≤ witnessQueryConstant * Real.sqrt n) ∧
      (∀ x, (15 / 16 : ℝ) ≤ P.prob x (witnessCanonical n x)) ∧
      (∀ x p, 0 < P.prob x (some p) → IsWitness x p.1 p.2) := by
  obtain ⟨q, W, hW, hdW, A, hcap, hcorrect, hsound⟩ :=
    exists_verifiedWitnessAlgorithm (V := V) n
  let := hW
  let := hdW
  refine ⟨ofQAlg A q, fun _ => hcap, ?_, ?_⟩
  · intro x
    rw [ofQAlg_prob]
    exact hcorrect x
  · intro x p hp
    rw [ofQAlg_prob] at hp
    exact hsound x p hp

/-- Choose the native verified preparation for colored-inversion witness search. -/
noncomputable def witnessPreparation (n : ℕ) :
    Preparation (Fin n) (CRecord V) (Option (Fin n × Fin n)) :=
  Classical.choose (exists_witnessPreparation (V := V) n)

/-- The selected preparation has an absolute square-root physical-query cap. -/
theorem witnessPreparation_cost (n : ℕ) (x : CWord n V) :
    (witnessPreparation n).cost x ≤ witnessQueryConstant * Real.sqrt n :=
  (Classical.choose_spec (exists_witnessPreparation (V := V) n)).1 x

/-- The selected preparation returns the canonical answer with probability
at least `15/16`, on both positive and negative inputs. -/
theorem witnessPreparation_correct (n : ℕ) (x : CWord n V) :
    (15 / 16 : ℝ) ≤ (witnessPreparation n).prob x (witnessCanonical n x) :=
  (Classical.choose_spec (exists_witnessPreparation (V := V) n)).2.1 x

/-- The selected preparation never returns a false positive pair. -/
theorem witnessPreparation_verified (n : ℕ) (x : CWord n V) (p : Fin n × Fin n)
    (hp : 0 < (witnessPreparation n).prob x (some p)) : IsWitness x p.1 p.2 :=
  (Classical.choose_spec (exists_witnessPreparation (V := V) n)).2.2 x p hp

/-- On a negative input every pair has zero probability, including error branches. -/
theorem witnessPreparation_pair_zero (n : ℕ) (x : CWord n V)
    (hx : CIP n x = false) (p : Fin n × Fin n) :
    (witnessPreparation n).prob x (some p) = 0 := by
  apply le_antisymm _ ((witnessPreparation n).prob_nonneg x (some p))
  apply le_of_not_gt
  intro hp
  have ht := (cip_eq_true x).mpr ⟨p.1, p.2, witnessPreparation_verified n x p hp⟩
  rw [hx] at ht
  contradiction

/-- Negative inputs are answered with `none` with probability exactly one. -/
theorem witnessPreparation_negative (n : ℕ) (x : CWord n V)
    (hx : CIP n x = false) : (witnessPreparation n).prob x none = 1 := by
  have hs := (witnessPreparation n).sum_prob x
  simpa only [Fintype.sum_option, witnessPreparation_pair_zero n x hx,
    Finset.sum_const_zero, zero_add, add_zero] using hs

end MonoidProduct.ColoredInversion
