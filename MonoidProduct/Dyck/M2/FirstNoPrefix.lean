import MonoidProduct.Dyck.M2.FirstNoPreparation

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact prefix stopping laws for the finite scale estimator -/
namespace MonoidProduct.M2
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

/-- The probability of surviving zero stages is one. -/
theorem firstNoPreparation_survive_zero (N : ℕ)
    (P : Fin N → Preparation I S (Option Unit)) (x : I → S) :
    prepEventMass (firstNoPreparation N P) x (fun i => 0 ≤ i.val) = 1 := by
  simp only [prepEventMass, Nat.zero_le, ite_true]
  exact (firstNoPreparation N P).sum_prob x

/-- Survival through one more stage factors the true fresh-tail probability. -/
theorem firstNoPreparation_survive_succ {N : ℕ}
    (P : Fin (N + 1) → Preparation I S (Option Unit)) (x : I → S) (t : ℕ) :
    prepEventMass (firstNoPreparation (N + 1) P) x (fun i => t + 1 ≤ i.val) =
      (P 0).prob x (some ()) *
        prepEventMass (firstNoPreparation N (fun j => P j.succ)) x (fun i => t ≤ i.val) := by
  unfold prepEventMass
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, show ¬ t + 1 ≤ 0 by omega, ite_false, zero_add]
  simp only [Fin.val_succ, Nat.add_le_add_iff_right, firstNoPreparation_prob_succ]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- Survival through any tested prefix is the exact product of its YES probabilities. -/
theorem firstNoPreparation_survive (t N : ℕ) (ht : t ≤ N)
    (P : Fin N → Preparation I S (Option Unit)) (x : I → S) :
    prepEventMass (firstNoPreparation N P) x (fun i => t ≤ i.val) =
      ∏ i : Fin t, (P (i.castLE ht)).prob x (some ()) := by
  induction t generalizing N with
  | zero => rw [firstNoPreparation_survive_zero]; simp
  | succ t ih =>
    cases N with
    | zero => omega
    | succ N =>
      rw [firstNoPreparation_survive_succ,
        ih N (by omega) (fun j => P j.succ), Fin.prod_univ_succ]
      rfl

/-- Late-stage geometric stopping works at an internal prefix, not just at the final cap. -/
theorem firstNoPreparation_survive_suffix_le (r s N : ℕ) (ht : r + s ≤ N)
    (P : Fin N → Preparation I S (Option Unit)) (x : I → S)
    {q : ℝ} (hq : 0 ≤ q)
    (hP : ∀ i : Fin s, (P ((Fin.natAdd r i).castLE ht)).prob x (some ()) ≤ q) :
    prepEventMass (firstNoPreparation N P) x (fun i => r + s ≤ i.val) ≤ q ^ s := by
  rw [firstNoPreparation_survive _ _ ht, Fin.prod_univ_add]
  have hpre : (∏ i : Fin r, (P ((Fin.castAdd s i).castLE ht)).prob x (some ())) ≤ 1 := by
    calc
      _ ≤ ∏ _i : Fin r, (1 : ℝ) := Finset.prod_le_prod₀
        (fun i _ => (P ((Fin.castAdd s i).castLE ht)).prob_nonneg x (some ()))
        (fun i _ => (P ((Fin.castAdd s i).castLE ht)).prob_le_one x (some ()))
      _ = _ := by simp
  have htail : (∏ i : Fin s, (P ((Fin.natAdd r i).castLE ht)).prob x (some ())) ≤ q ^ s := by
    calc
      _ ≤ ∏ _i : Fin s, q := Finset.prod_le_prod₀
        (fun i _ => (P ((Fin.natAdd r i).castLE ht)).prob_nonneg x (some ()))
        (fun i _ => hP i)
      _ = _ := by simp
  have hn : 0 ≤ ∏ i : Fin s, (P ((Fin.natAdd r i).castLE ht)).prob x (some ()) :=
    Finset.prod_nonneg (fun i _ => (P ((Fin.natAdd r i).castLE ht)).prob_nonneg x (some ()))
  exact (mul_le_mul_of_nonneg_right hpre hn).trans (by simpa using htail)

/-- The good internal stopping range loses only the early union bound and the
actual probability of surviving beyond its upper endpoint. -/
theorem firstNoPreparation_range_ge (r t N : ℕ) (hr : r ≤ t) (ht : t ≤ N)
    (P : Fin N → Preparation I S (Option Unit)) (x : I → S) :
    1 - (∑ i : Fin N, if i.val < r then (P i).prob x none else 0) -
        prepEventMass (firstNoPreparation N P) x (fun i => t ≤ i.val) ≤
      prepEventMass (firstNoPreparation N P) x (fun i => r ≤ i.val ∧ i.val < t) := by
  have he := firstNoPreparation_early_le N r (hr.trans ht) P x
  have hsum := (firstNoPreparation N P).sum_prob x
  have hpart : prepEventMass (firstNoPreparation N P) x (fun i => i.val < r) +
      prepEventMass (firstNoPreparation N P) x (fun i => r ≤ i.val ∧ i.val < t) +
      prepEventMass (firstNoPreparation N P) x (fun i => t ≤ i.val) = 1 := by
    rw [← hsum]
    unfold prepEventMass
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hir : i.val < r
    · have hit : ¬ t ≤ i.val := by omega
      simp [hir, hit, Nat.not_le_of_lt hir]
    · by_cases hit : i.val < t
      · simp [hir, hit, le_of_not_gt hir, Nat.not_le_of_lt hit]
      · simp [hir, hit, le_of_not_gt hit]
  linarith

end MonoidProduct.M2
