import MonoidProduct.Dyck.M2.EligibleProbabilityTools

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # A concrete finite first-NO stopping procedure

Each stage is an actual finite preparation. The only way to reach the next
stage is a YES at this stage, so the identities retain the true conditional
law rather than assuming a favorable execution path.
-/
namespace MonoidProduct.M2
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

/-- A finite sequence of fresh stage calls, stopping on its first NO.
The final index `t` denotes exhaustion of all `t` stages. -/
noncomputable def firstNoPreparation : (t : ℕ) →
    (Fin t → Preparation I S (Option Unit)) → Preparation I S (Fin (t + 1))
  | 0, _ => pure 0
  | t + 1, P => (P 0).bind fun o => match o with
    | none => pure 0
    | some _ => (firstNoPreparation t (fun i => P i.succ)).relabel Fin.succ

/-- The first stopping label has exactly the first stage's NO probability. -/
theorem firstNoPreparation_prob_zero {t : ℕ}
    (P : Fin (t + 1) → Preparation I S (Option Unit)) (x : I → S) :
    (firstNoPreparation (t + 1) P).prob x 0 = (P 0).prob x none := by
  rw [firstNoPreparation, bind_prob, Fintype.sum_option]
  simp [pure_prob, relabel_prob]

/-- A later stopping label retains the probability of reaching the fresh tail. -/
theorem firstNoPreparation_prob_succ {t : ℕ}
    (P : Fin (t + 1) → Preparation I S (Option Unit)) (x : I → S) (i : Fin (t + 1)) :
    (firstNoPreparation (t + 1) P).prob x i.succ =
      (P 0).prob x (some ()) *
        (firstNoPreparation t (fun j => P j.succ)).prob x i := by
  rw [firstNoPreparation, bind_prob, Fintype.sum_option]
  simp [pure_prob, relabel_prob, Fin.succ_inj, Fin.succ_ne_zero, Ne.symm]

/-- Expected query work obeys the actual stopped recurrence, even after earlier errors. -/
theorem firstNoPreparation_cost_succ {t : ℕ}
    (P : Fin (t + 1) → Preparation I S (Option Unit)) (x : I → S) :
    (firstNoPreparation (t + 1) P).cost x = (P 0).cost x +
      (P 0).prob x (some ()) * (firstNoPreparation t (fun j => P j.succ)).cost x := by
  rw [firstNoPreparation, bind_cost, Fintype.sum_option]
  simp [Preparation.pure, relabel]

/-- Stopping only decreases the sum of the individual stage costs. -/
theorem firstNoPreparation_cost_le (t : ℕ)
    (P : Fin t → Preparation I S (Option Unit)) (x : I → S) :
    (firstNoPreparation t P).cost x ≤ ∑ i, (P i).cost x := by
  induction t with
  | zero => simp [firstNoPreparation, Preparation.pure]
  | succ t ih =>
    rw [firstNoPreparation_cost_succ, Fin.sum_univ_succ]
    have hn := (firstNoPreparation t (fun j => P j.succ)).cost_nonneg x
    have hp := mul_le_mul_of_nonneg_right ((P 0).prob_le_one x (some ())) hn
    simp only [one_mul] at hp
    linarith [ih (fun j => P j.succ)]

/-- The probability of exhausting every stage is the exact product of their YES probabilities. -/
theorem firstNoPreparation_exhausted (t : ℕ)
    (P : Fin t → Preparation I S (Option Unit)) (x : I → S) :
    (firstNoPreparation t P).prob x (Fin.last t) =
      ∏ i, (P i).prob x (some ()) := by
  induction t with
  | zero => simp [firstNoPreparation, pure_prob]
  | succ t ih =>
    rw [show Fin.last (t + 1) = (Fin.last t).succ from rfl,
      firstNoPreparation_prob_succ, Fin.prod_univ_succ, ih]

/-- If every fresh stage has YES probability at most `q`, failure to stop
through all stages has the geometric probability bound `q^t`. -/
theorem firstNoPreparation_exhausted_le (t : ℕ)
    (P : Fin t → Preparation I S (Option Unit)) (x : I → S)
    {q : ℝ} (hq : 0 ≤ q) (hP : ∀ i, (P i).prob x (some ()) ≤ q) :
    (firstNoPreparation t P).prob x (Fin.last t) ≤ q ^ t := by
  rw [firstNoPreparation_exhausted]
  calc
    _ ≤ ∏ _i : Fin t, q := Finset.prod_le_prod₀
      (fun i _ => (P i).prob_nonneg x (some ())) (fun i _ => hP i)
    _ = _ := by simp

/-- A particular nonterminal stopping probability is at most that stage's NO
probability. Earlier tests cannot increase the fresh stage's probability. -/
theorem firstNoPreparation_stop_le (t : ℕ)
    (P : Fin t → Preparation I S (Option Unit)) (x : I → S) (i : Fin t) :
    (firstNoPreparation t P).prob x i.castSucc ≤ (P i).prob x none := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (firstNoPreparation_prob_zero P x).le
    · rw [show j.succ.castSucc = j.castSucc.succ from rfl,
        firstNoPreparation_prob_succ]
      have hp := mul_le_mul_of_nonneg_right ((P 0).prob_le_one x (some ()))
        ((firstNoPreparation t (fun k => P k.succ)).prob_nonneg x j.castSucc)
      simp only [one_mul] at hp
      exact hp.trans (ih (fun k => P k.succ) j)

/-- The actual early-stop event obeys the finite union bound over the requested stages. -/
theorem firstNoPreparation_early_le (t r : ℕ) (hr : r ≤ t)
    (P : Fin t → Preparation I S (Option Unit)) (x : I → S) :
    prepEventMass (firstNoPreparation t P) x (fun i => i.val < r) ≤
      ∑ i : Fin t, if i.val < r then (P i).prob x none else 0 := by
  unfold prepEventMass
  rw [Fin.sum_univ_castSucc]
  have ht : ¬ (Fin.last t).val < r := by simpa using (not_lt.mpr hr)
  rw [ite_eq_right ht, add_zero]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i.val < r
  · simp only [Fin.val_castSucc, ite_eq_left hi]
    exact firstNoPreparation_stop_le t P x i
  · simp only [Fin.val_castSucc, ite_eq_right hi, le_refl]

/-- Every input has probability one of either an actual stop or exhaustion. -/
theorem firstNoPreparation_stopped_mass (t : ℕ)
    (P : Fin t → Preparation I S (Option Unit)) (x : I → S) :
    (∑ i : Fin t, (firstNoPreparation t P).prob x i.castSucc) =
      1 - (firstNoPreparation t P).prob x (Fin.last t) := by
  have h := (firstNoPreparation t P).sum_prob x
  rw [Fin.sum_univ_castSucc] at h
  linarith

/-- Discarding early stops loses only their union-bound mass. -/
theorem firstNoPreparation_middle_ge (t r : ℕ) (hr : r ≤ t)
    (P : Fin t → Preparation I S (Option Unit)) (x : I → S) :
    1 - (firstNoPreparation t P).prob x (Fin.last t) -
        (∑ i : Fin t, if i.val < r then (P i).prob x none else 0) ≤
      prepEventMass (firstNoPreparation t P) x (fun i => r ≤ i.val ∧ i.val < t) := by
  have he := firstNoPreparation_early_le t r hr P x
  have hs := firstNoPreparation_stopped_mass t P x
  have hadd : prepEventMass (firstNoPreparation t P) x (fun i => i.val < r) +
      prepEventMass (firstNoPreparation t P) x (fun i => r ≤ i.val ∧ i.val < t) =
      ∑ i : Fin t, (firstNoPreparation t P).prob x i.castSucc := by
    unfold prepEventMass
    rw [← Finset.sum_add_distrib, Fin.sum_univ_castSucc]
    have ht : ¬ (Fin.last t).val < r := by simpa using (not_lt.mpr hr)
    simp only [ht, Fin.val_last, Nat.not_lt.mpr hr, ite_false,
      lt_self_iff_false, and_false, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < r
    · simp [Fin.val_castSucc, hi, Nat.not_le_of_lt hi]
    · simp [Fin.val_castSucc, hi, le_of_not_gt hi, i.isLt]
  linarith

/-- Any fixed suffix of fresh late-stage tests gives geometric exhaustion,
regardless of the earlier stages or their erroneous answers. -/
theorem firstNoPreparation_exhausted_suffix_le (r s : ℕ)
    (P : Fin (r + s) → Preparation I S (Option Unit)) (x : I → S)
    {q : ℝ} (hq : 0 ≤ q)
    (hP : ∀ i : Fin s, (P (Fin.natAdd r i)).prob x (some ()) ≤ q) :
    (firstNoPreparation (r + s) P).prob x (Fin.last (r + s)) ≤ q ^ s := by
  rw [firstNoPreparation_exhausted, Fin.prod_univ_add]
  have hpre : (∏ i : Fin r, (P (Fin.castAdd s i)).prob x (some ())) ≤ 1 := by
    calc
      _ ≤ ∏ _i : Fin r, (1 : ℝ) := Finset.prod_le_prod₀
        (fun i _ => (P (Fin.castAdd s i)).prob_nonneg x (some ()))
        (fun i _ => (P (Fin.castAdd s i)).prob_le_one x (some ()))
      _ = _ := by simp
  have htail : (∏ i : Fin s, (P (Fin.natAdd r i)).prob x (some ())) ≤ q ^ s := by
    calc
      _ ≤ ∏ _i : Fin s, q := Finset.prod_le_prod₀
        (fun i _ => (P (Fin.natAdd r i)).prob_nonneg x (some ())) (fun i _ => hP i)
      _ = _ := by simp
  have hn : 0 ≤ ∏ i : Fin s, (P (Fin.natAdd r i)).prob x (some ()) :=
    Finset.prod_nonneg (fun i _ => (P (Fin.natAdd r i)).prob_nonneg x (some ()))
  exact (mul_le_mul_of_nonneg_right hpre hn).trans (by simpa using htail)

end MonoidProduct.M2
