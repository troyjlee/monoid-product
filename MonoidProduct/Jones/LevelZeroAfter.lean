/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.LevelZeroLaws

/-!
# The level-zero source sampler: after the pivot

* `afterCharge_le`: after an active pivot `i` of the host, the expected preparation cost and
  validity load are at most `2^27 √(d_i + 1)`, `d_i` the outgoing span of `i`.
* `afterPivot_valid_ge`: after an eligible active pivot the label is valid with probability at
  least `1 - 1/6561`; `afterPivot_support`: every label after the pivot `i` is a pair or END
  starting at `i`, or FAIL.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.LevelOne

open Finset QuantumQueryComplexity MonoidProduct.Infix MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.FixedHeight.CarrierThinning
open Continuation SourceDetector EligibleFinding Lifting Transfer DenseHost SamplerPurification
open Volumes
open scoped BigOperators

variable {k N : ℕ}

/-! ### Deterministic reads -/

/-- A relabelled read is a point mass at the relabelled actual letter. -/
private theorem readLetter_relabel_prob {R : Type} [Fintype R] [DecidableEq R] (i : Fin N)
    (f : Option (Fin (k + 1)) → R) (w : Fin N → Option (Fin (k + 1))) (r : R) :
    ((readLetter i).relabel f).prob w r = if f (w i) = r then 1 else 0 := by
  rw [Preparation.relabel_prob]
  simp only [readLetter_prob]
  rw [Finset.sum_eq_single (w i)]
  · simp only [↓reduceIte]
  · intro b _ hb
    simp only [Ne.symm hb, ↓reduceIte, ite_self]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A read followed by a continuation has the law of the continuation at the actual letter. -/
private theorem readLetter_bind_prob {R : Type} [Fintype R] [DecidableEq R] (i : Fin N)
    (Q : Option (Fin (k + 1)) → Preparation (Fin N) (Option (Fin (k + 1))) R)
    (w : Fin N → Option (Fin (k + 1))) (r : R) :
    ((readLetter i).bind Q).prob w r = (Q (w i)).prob w r := by
  rw [Preparation.bind_prob]
  simp only [readLetter_prob, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- A read followed by a continuation costs one query plus the continuation at the actual
letter. -/
private theorem readLetter_bind_cost {R : Type} [Fintype R] [DecidableEq R] (i : Fin N)
    (Q : Option (Fin (k + 1)) → Preparation (Fin N) (Option (Fin (k + 1))) R)
    (w : Fin N → Option (Fin (k + 1))) :
    ((readLetter i).bind Q).cost w = 1 + (Q (w i)).cost w := by
  rw [Preparation.bind_cost, readLetter_cost]
  simp only [readLetter_prob, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- The continuation after the successor search. -/
private noncomputable def afterCont (i : Fin N) (o : Option (Fin N)) :
    Preparation (Fin N) (Option (Fin (k + 1))) (ZLabel N k) :=
  match o with
    | none => (readLetter i).relabel fun a => match a with
      | some a => .last i a
      | none => .fail
    | some j => (readLetter i).bind fun a => (readLetter j).relabel fun b => match a, b with
      | some a, some b => .pair i j a b
      | _, _ => .fail

/-- The label returned after the successor search. -/
private def afterLabel (i : Fin N) (w : Fin N → Option (Fin (k + 1))) :
    Option (Fin N) → ZLabel N k
  | none => match w i with
    | some a => .last i a
    | none => .fail
  | some j => match w i, w j with
    | some a, some b => .pair i j a b
    | _, _ => .fail

/-- The pivot continuation is the successor search followed by `afterCont`. -/
private theorem afterPivot_eq (hi : ℕ) (i : Fin N) :
    afterPivot (k := k) hi i = (succ hi i).bind (afterCont i) := rfl

/-- The continuation is a point mass at `afterLabel`. -/
private theorem afterCont_prob (i : Fin N) (w : Fin N → Option (Fin (k + 1)))
    (o : Option (Fin N)) (r : ZLabel N k) :
    (afterCont i o).prob w r = if afterLabel i w o = r then 1 else 0 := by
  cases o with
  | none =>
    rw [afterCont, readLetter_relabel_prob, afterLabel]
  | some j =>
    rw [afterCont, readLetter_bind_prob, readLetter_relabel_prob, afterLabel]

/-- The continuation costs at most two queries. -/
private theorem afterCont_cost_le (i : Fin N) (w : Fin N → Option (Fin (k + 1)))
    (o : Option (Fin N)) : (afterCont i o).cost w ≤ 2 := by
  cases o with
  | none =>
    change (readLetter i).cost w ≤ 2
    rw [readLetter_cost]
    norm_num
  | some j =>
    rw [afterCont, readLetter_bind_cost]
    change 1 + (readLetter j).cost w ≤ 2
    rw [readLetter_cost]
    norm_num

/-! ### After a pivot -/

/-- The expected preparation cost and validity load after the pivot `i`. -/
noncomputable def afterCharge (hi : ℕ) (E : Finset ℕ) (i : Fin N)
    (w : Fin N → Option (Fin (k + 1))) : ℝ :=
  2 * (afterPivot hi i).cost w + ∑ o, (afterPivot hi i).prob w o * zvload hi E o

/-- After `i`, either there is a next active letter of the host, or every later letter up to
`hi` is the identity. -/
private theorem next_or_last (hi : ℕ) (w : Fin N → Option (Fin (k + 1))) (i : Fin N) :
    (∃ j : Fin N, i < j ∧ j.val ≤ hi ∧ (w j).isSome = true ∧
      ∀ z : Fin N, i < z → z < j → w z = none) ∨
    ∀ z : Fin N, i < z → z.val ≤ hi → w z = none := by
  by_cases h : ∃ z : Fin N, i < z ∧ z.val ≤ hi ∧ (w z).isSome = true
  · left
    obtain ⟨z, hz⟩ := h
    obtain ⟨j, hj, hmin⟩ := (Finset.univ.filter fun z : Fin N =>
      i < z ∧ z.val ≤ hi ∧ (w z).isSome = true).exists_min_image id
        ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
    rw [Finset.mem_filter] at hj
    refine ⟨j, hj.2.1, hj.2.2.1, hj.2.2.2, fun y hiy hyj => ?_⟩
    by_contra hne
    have hyhi : y.val ≤ hi := by
      have := Fin.lt_def.mp hyj
      omega
    have := hmin y (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hiy, hyhi, Option.ne_none_iff_isSome.mp hne⟩)
    exact absurd this (not_le.mpr hyj)
  · right
    intro z hiz hzhi
    by_contra hne
    exact h ⟨z, hiz, hzhi, Option.ne_none_iff_isSome.mp hne⟩

/-- After a NONE successor the load is the END window load. -/
private theorem zvload_afterLabel_none (hi : ℕ) (E : Finset ℕ) {i : Fin N}
    {w : Fin N → Option (Fin (k + 1))} {a : Fin (k + 1)} (hia : w i = some a) :
    zvload hi E (afterLabel i w none) = 16 * Real.sqrt ((hi - i.val + 1 : ℕ) : ℝ) := by
  simp only [afterLabel, hia, zvload]

/-- After a returned successor `j` the load is at most the pair window load. -/
private theorem zvload_afterLabel_some_le (hi : ℕ) (E : Finset ℕ) {i : Fin N}
    {w : Fin N → Option (Fin (k + 1))} {a : Fin (k + 1)} (hia : w i = some a) (j : Fin N) :
    zvload hi E (afterLabel i w (some j)) ≤ 16 * Real.sqrt ((j.val - i.val + 1 : ℕ) : ℝ) := by
  cases hj : w j with
  | none =>
    simp only [afterLabel, hia, hj, zvload]
    positivity
  | some b => simp only [afterLabel, hia, hj, zvload, le_refl]

/-- The charge after the pivot, split along the successor search. -/
private theorem afterCharge_eq (hi : ℕ) (E : Finset ℕ) (i : Fin N)
    (w : Fin N → Option (Fin (k + 1))) :
    afterCharge hi E i w = 2 * (succ hi i).cost w + ∑ o, (succ hi i).prob w o *
      (2 * (afterCont i o).cost w + zvload hi E (afterLabel i w o)) := by
  have h2 : ∑ r, (∑ o, (succ hi i).prob w o * (afterCont i o).prob w r) * zvload hi E r =
      ∑ o, (succ hi i).prob w o * zvload hi E (afterLabel i w o) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [afterCont_prob, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [afterCharge, afterPivot_eq, Preparation.bind_cost]
  simp only [Preparation.bind_prob]
  rw [h2, mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun o _ => ?_
  ring

/-- The charge after an active pivot, bounded by the successor cost and window loads. -/
private theorem afterCharge_le_aux (hi : ℕ) (E : Finset ℕ) {i : Fin N}
    {w : Fin N → Option (Fin (k + 1))} {a : Fin (k + 1)} (hia : w i = some a) :
    afterCharge hi E i w ≤ 2 * (succ hi i).cost w + 4 +
      16 * ((succ hi i).prob w none * Real.sqrt ((hi - i.val + 1 : ℕ) : ℝ) +
        ∑ j, (succ hi i).prob w (some j) * Real.sqrt ((j.val - i.val + 1 : ℕ) : ℝ)) := by
  rw [afterCharge_eq]
  have hsum := (succ hi i).sum_prob w
  rw [Fintype.sum_option] at hsum ⊢
  have h0 : (succ hi i).prob w none *
        (2 * (afterCont i none).cost w + zvload hi E (afterLabel i w none)) ≤
      4 * (succ hi i).prob w none +
        16 * ((succ hi i).prob w none * Real.sqrt ((hi - i.val + 1 : ℕ) : ℝ)) := by
    rw [zvload_afterLabel_none hi E hia]
    have e1 := mul_le_mul_of_nonneg_left (afterCont_cost_le i w none)
      ((succ hi i).prob_nonneg w none)
    linarith
  have h1 : ∀ j, (succ hi i).prob w (some j) *
        (2 * (afterCont i (some j)).cost w + zvload hi E (afterLabel i w (some j))) ≤
      4 * (succ hi i).prob w (some j) +
        16 * ((succ hi i).prob w (some j) * Real.sqrt ((j.val - i.val + 1 : ℕ) : ℝ)) := by
    intro j
    have hp := (succ hi i).prob_nonneg w (some j)
    have e1 := mul_le_mul_of_nonneg_left (afterCont_cost_le i w (some j)) hp
    have e2 := mul_le_mul_of_nonneg_left (zvload_afterLabel_some_le hi E hia j) hp
    linarith
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => h1 j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  linarith

/-- **The charge after an active pivot** is at most `2^27 √(d_i + 1)`, `d_i` its outgoing span
in the host. -/
theorem afterCharge_le {lo hi : ℕ} (E : Finset ℕ) (w : Fin N → Option (Fin (k + 1))) {i : Fin N}
    (hlo : lo ≤ i.val) (hih : i.val ≤ hi) (hN : hi + 1 ≤ N) (hia : (w i).isSome = true) :
    afterCharge hi E i w ≤
      2 ^ 27 * Real.sqrt (((outSpan (intervalEvents w 0 lo hi) hi ⟨i, i⟩ : ℕ) : ℝ) + 1) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hia
  have haux := afterCharge_le_aux hi E ha
  rcases next_or_last hi w i with ⟨j, hij, hjhi, hja, hgap⟩ | hgap
  · rw [outSpan_zero_of_next w hlo hij hjhi hja hgap]
    have hc := succ_cost_of_next hi w i hih hN hij hjhi hja hgap
    have hr := succ_reward_of_next hi w i hih hN hij hjhi hja hgap
    have ht := succ_tail_of_next hi w i hih hN hij hjhi hja hgap
    have hd : Real.sqrt ((j.val - i.val : ℕ) : ℝ) ≤
        Real.sqrt (((j.val - i.val : ℕ) : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have h1 : 1 ≤ Real.sqrt (((j.val - i.val : ℕ) : ℝ) + 1) :=
      Real.one_le_sqrt.mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))
    linarith
  · rw [outSpan_zero_of_last w hgap]
    have hz : ∀ j, (succ hi i).prob w (some j) = 0 := by
      intro j
      by_contra hne
      obtain ⟨h1, h2, h3⟩ := succ_verified hi w i j hne
      rw [hgap j h1 h2] at h3
      exact absurd h3 Bool.false_ne_true
    simp only [hz, zero_mul, Finset.sum_const_zero, add_zero] at haux
    have hc := succ_cost_le hi w i
    have hp := (succ hi i).prob_le_one w none
    have hcast : ((hi - i.val + 1 : ℕ) : ℝ) = ((hi - i.val : ℕ) : ℝ) + 1 := Nat.cast_succ _
    rw [hcast] at haux hc
    have hsq := Real.sqrt_nonneg (((hi - i.val : ℕ) : ℝ) + 1)
    have h1 : 1 ≤ Real.sqrt (((hi - i.val : ℕ) : ℝ) + 1) :=
      Real.one_le_sqrt.mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have := mul_le_of_le_one_left hsq hp
    linarith

/-- **After an eligible active pivot the label is valid** with probability at least
`1 - 1/6561`, and every valid label after the pivot `i` displays `[i, i]`. -/
theorem afterPivot_valid_ge {lo hi : ℕ} (E : Finset ℕ) (w : Fin N → Option (Fin (k + 1)))
    {i : Fin N} (hlo : lo ≤ i.val) (hih : i.val < hi) (hN : hi + 1 ≤ N) (hiE : i.val ∈ E)
    (hia : (w i).isSome = true) :
    1 - 1 / 6561 ≤ ∑ o, if zvalid lo hi E o w = true then (afterPivot hi i).prob w o else 0 := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hia
  have hnn : ∀ o ∈ (Finset.univ : Finset (ZLabel N k)),
      0 ≤ (if zvalid lo hi E o w = true then (afterPivot hi i).prob w o else 0) := by
    intro o _
    split_ifs
    · exact Preparation.prob_nonneg _ _ _
    · exact le_rfl
  have hone : ∀ o', (succ hi i).prob w o' ≤ (afterPivot hi i).prob w (afterLabel i w o') := by
    intro o'
    rw [afterPivot_eq, Preparation.bind_prob]
    have hle := Finset.single_le_sum (f := fun o =>
        (succ hi i).prob w o * (afterCont i o).prob w (afterLabel i w o'))
      (fun o _ => mul_nonneg (Preparation.prob_nonneg _ _ _) (Preparation.prob_nonneg _ _ _))
      (Finset.mem_univ o')
    simpa only [afterCont_prob, ↓reduceIte, mul_one] using hle
  have hsel : ∀ o', zvalid lo hi E (afterLabel i w o') w = true → (succ hi i).prob w o' ≤
      ∑ o, if zvalid lo hi E o w = true then (afterPivot hi i).prob w o else 0 := by
    intro o' hv
    refine (hone o').trans ?_
    have := Finset.single_le_sum hnn (Finset.mem_univ (afterLabel i w o'))
    simpa only [hv, ↓reduceIte] using this
  rcases next_or_last hi w i with ⟨j, hij, hjhi, hja, hgap⟩ | hgap
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hja
    refine (succ_correct hi w i hih.le hN hij hjhi hja hgap).trans (hsel (some j) ?_)
    simp only [afterLabel, ha, hb, zvalid, decide_eq_true_eq]
    exact ⟨⟨hlo, hij, hjhi, hiE⟩, trivial, trivial, hgap⟩
  · have hv : zvalid lo hi E (afterLabel i w none) w = true := by
      simp only [afterLabel, ha, zvalid, decide_eq_true_eq]
      exact ⟨⟨hlo, hih.le, by omega, hiE⟩, trivial, hgap⟩
    have := hsel none hv
    rw [succ_none_of_last hi w i hgap] at this
    linarith

/-- The labels after the pivot `i` display `[i, i]`: pairs and END start at `i`. -/
theorem afterPivot_support (hi : ℕ) (w : Fin N → Option (Fin (k + 1))) (i : Fin N)
    (o : ZLabel N k) (h : (afterPivot hi i).prob w o ≠ 0) :
    (∃ j a b, o = .pair i j a b) ∨ (∃ a, o = .last i a) ∨ o = .fail := by
  rw [afterPivot_eq, Preparation.bind_prob] at h
  obtain ⟨o', _, ho'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [afterCont_prob] at ho'
  have hl : afterLabel i w o' = o := by
    by_contra hne
    simp only [hne, ↓reduceIte, mul_zero, ne_eq, not_true_eq_false] at ho'
  subst hl
  cases o' with
  | none =>
    simp only [afterLabel]
    cases w i <;> simp
  | some j =>
    simp only [afterLabel]
    cases w i <;> cases w j <;> simp

end MonoidProduct.Jones.LevelOne
