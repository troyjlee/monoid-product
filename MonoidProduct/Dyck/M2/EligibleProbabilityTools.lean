import MonoidProduct.Dyck.M2.EligibleLowTotal

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Finite event-mass rules for the actual eligible preparation -/
namespace MonoidProduct.M2
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion
attribute [local instance] Classical.propDecidable

variable {I S O R : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R]

/-- Actual probability of a specified finite output event. -/
noncomputable def prepEventMass (P : Preparation I S O) (x : I → S) (E : O → Prop) : ℝ :=
  ∑ o, if E o then P.prob x o else 0

/-- Event probability is nonnegative and at most one. -/
theorem prepEventMass_bounds (P : Preparation I S O) (x : I → S) (E : O → Prop) :
    0 ≤ prepEventMass P x E ∧ prepEventMass P x E ≤ 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro o _
    split_ifs
    · exact P.prob_nonneg x o
    · exact le_rfl
  · calc
      _ ≤ ∑ o, P.prob x o := by
        apply Finset.sum_le_sum
        intro o _
        split_ifs
        · exact le_rfl
        · exact P.prob_nonneg x o
      _ = 1 := P.sum_prob x

/-- A certified particular output contributes its full probability to an event. -/
theorem prepEventMass_ge_label (P : Preparation I S O) (x : I → S) (E : O → Prop)
    (o : O) (ho : E o) : P.prob x o ≤ prepEventMass P x E := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun a => if E a then P.prob x a else 0)
    (fun a _ => by split_ifs; exact P.prob_nonneg x a; exact le_rfl)
    (Finset.mem_univ o)
  simpa only [prepEventMass, ite_eq_left ho] using h

/-- Finite event probabilities obey the genuine adaptive conditional law. -/
theorem prepEventMass_bind (P : Preparation I S O) (Q : O → Preparation I S R)
    (x : I → S) (E : R → Prop) :
    prepEventMass (P.bind Q) x E = ∑ o, P.prob x o * prepEventMass (Q o) x E := by
  unfold prepEventMass
  simp only [bind_prob, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs
  · simp
  · simp

/-- A bad intermediate event loses only its actual probability; supported
remaining branches contribute their full conditional success bound. -/
theorem prepEventMass_bind_except (P : Preparation I S O) (Q : O → Preparation I S R)
    (x : I → S) (E : R → Prop) (bad : O → Prop) {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hbad : prepEventMass P x bad ≤ ε)
    (hQ : ∀ o, P.prob x o ≠ 0 → ¬bad o → 1 - δ ≤ prepEventMass (Q o) x E) :
    1 - ε - δ ≤ prepEventMass (P.bind Q) x E := by
  have hp (o : O) : P.prob x o * (1 - δ) ≤
      P.prob x o * prepEventMass (Q o) x E + if bad o then P.prob x o else 0 := by
    by_cases hz : P.prob x o = 0
    · simp [hz]
    by_cases hb : bad o
    · rw [ite_eq_left hb]
      have hn := mul_nonneg (P.prob_nonneg x o) (prepEventMass_bounds (Q o) x E).1
      have hd := mul_nonneg (P.prob_nonneg x o) hδ
      nlinarith
    · rw [ite_eq_right hb, add_zero]
      exact mul_le_mul_of_nonneg_left (hQ o hz hb) (P.prob_nonneg x o)
  have hs := Finset.sum_le_sum fun o (_ : o ∈ Finset.univ) => hp o
  rw [← Finset.sum_mul, P.sum_prob, one_mul, Finset.sum_add_distrib, ← prepEventMass_bind] at hs
  change _ ≤ _ + prepEventMass P x bad at hs
  linarith

/-- Enlarging a finite output event cannot decrease its actual probability. -/
theorem prepEventMass_mono (P : Preparation I S O) (x : I → S) {E F : O → Prop}
    (h : ∀ o, E o → F o) : prepEventMass P x E ≤ prepEventMass P x F := by
  unfold prepEventMass
  apply Finset.sum_le_sum
  intro o _
  by_cases he : E o
  · simp only [ite_eq_left he, ite_eq_left (h o he), le_refl]
  · rw [ite_eq_right he]
    split_ifs
    · exact P.prob_nonneg x o
    · exact le_rfl

/-- Relabeling pushes finite output events through the deterministic label map. -/
theorem prepEventMass_relabel (P : Preparation I S O) (f : O → R) (x : I → S) (E : R → Prop) :
    prepEventMass (P.relabel f) x E = prepEventMass P x (fun o => E (f o)) := by
  unfold prepEventMass
  simp only [relabel_prob]
  have hif (r : R) : (if E r then ∑ o, if f o = r then P.prob x o else 0 else 0) =
      ∑ o, if E r then (if f o = r then P.prob x o else 0) else 0 := by
    split_ifs <;> simp
  simp_rw [hif]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  rw [Finset.sum_eq_single (f o)]
  · simp
  · intro r _ hr
    by_cases he : E r <;> simp [he, Ne.symm hr]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- A uniform conditional success bound on a good intermediate event gives
its probability times that bound, with no assumption on other branches. -/
theorem prepEventMass_bind_lower_on (P : Preparation I S O) (Q : O → Preparation I S R)
    (x : I → S) (G : O → Prop) (E : R → Prop) {δ : ℝ} (hδ : 0 ≤ δ)
    (hQ : ∀ o, G o → δ ≤ prepEventMass (Q o) x E) :
    δ * prepEventMass P x G ≤ prepEventMass (P.bind Q) x E := by
  rw [prepEventMass_bind]
  unfold prepEventMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro o _
  by_cases ho : G o
  · rw [ite_eq_left ho]
    have h := mul_le_mul_of_nonneg_left (hQ o ho) (P.prob_nonneg x o)
    simpa only [prepEventMass, mul_comm] using h
  · rw [ite_eq_right ho, mul_zero]
    exact mul_nonneg (P.prob_nonneg x o)
      (Finset.sum_nonneg fun r _ => by split_ifs; exact (Q o).prob_nonneg x r; exact le_rfl)

end MonoidProduct.M2
