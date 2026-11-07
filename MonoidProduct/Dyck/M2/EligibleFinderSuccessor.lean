import MonoidProduct.Dyck.M2.EligibleFinderAmplification
import MonoidProduct.Dyck.M2.EligibleFinderGeometry

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Depth-amplified actual physical successor checks for the eligible finder -/
namespace MonoidProduct.M2
open MonoidProduct.Infix MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

/-- Run independent verified geometric successor searches and retain the earliest result. -/
noncomputable def finderSuccessor {n : ℕ} (t : ℕ) (i : Fin n) :
    Preparation (Fin n) LazyLetter (Option (Fin n)) := minimumRepeat (physicalSuccessor i) (t + 1)

/-- Amplification never introduces unauthenticated or backward endpoints. -/
theorem finderSuccessor_verified {n : ℕ} (t : ℕ) (i j : Fin n) (x : M2Word n)
    (hp : 0 < (finderSuccessor t i).prob x (some j)) : i < j ∧ x j ≠ none :=
  physicalSuccessor_verified i j x (minimumRepeat_verified _ _ _ _ hp).ne'

/-- Every returned active endpoint is no earlier than the actual physical successor. -/
theorem physicalSuccessor_minimum {n : ℕ} (i j : Fin n) (x : M2Word n)
    (hp : 0 < (physicalSuccessor i).prob x (some j)) : nextCoordinate x i ≤ j.val := by
  obtain ⟨hij, hj⟩ := physicalSuccessor_verified i j x hp.ne'
  exact Nat.find_min' (exists_next x i) ⟨hij, Or.inr ⟨j.isLt, by simpa using hj⟩⟩

/-- Actual successor error decays exponentially with the public repetition depth. -/
theorem finderSuccessor_correct {n : ℕ} (t : ℕ) (i j : Fin n) (x : M2Word n)
    (hj : nextCoordinate x i = j.val) :
    1 - (1 / 6561 : ℝ) ^ (t + 1) ≤ (finderSuccessor t i).prob x (some j) := by
  have hf := minimumRepeat_failure (physicalSuccessor i) (t + 1) x j
    (fun a ha => by
      change j.val ≤ a.val
      rw [← hj]
      exact physicalSuccessor_minimum i a x ha)
  have hc := physicalSuccessor_correct i j x hj
  have hpow := pow_le_pow_left₀
    (sub_nonneg.mpr ((physicalSuccessor i).prob_le_one x (some j)))
    (show 1 - (physicalSuccessor i).prob x (some j) ≤ 1 / 6561 by linarith) (t + 1)
  change 1 - (finderSuccessor t i).prob x (some j) = _ at hf
  linarith

/-- The public right sentinel remains an exact no-return event after amplification. -/
theorem finderSuccessor_empty {n : ℕ} (t : ℕ) (i : Fin n) (x : M2Word n)
    (hi : nextCoordinate x i = n) : (finderSuccessor t i).prob x none = 1 := by
  have hz (j : Fin n) : (finderSuccessor t i).prob x (some j) = 0 := by
    by_contra h
    have hp := minimumRepeat_verified (physicalSuccessor i) (t + 1) x j
      (lt_of_le_of_ne ((finderSuccessor t i).prob_nonneg x (some j)) (Ne.symm h))
    have hn := physicalSuccessor_minimum i j x hp
    rw [hi] at hn
    omega
  have hs := (finderSuccessor t i).sum_prob x
  simpa only [Fintype.sum_option, hz, Finset.sum_const_zero, add_zero] using hs

/-- On every input, repeated geometric search costs only its public repetition count
 times the square root of the true successor/sentinel distance. -/
theorem finderSuccessor_cost {n : ℕ} (t : ℕ) (i : Fin n) (x : M2Word n) :
    (finderSuccessor t i).cost x ≤
      (t + 1 : ℕ) * (56623116 * Real.sqrt (successorDistance x i : ℝ)) := by
  unfold finderSuccessor
  rw [minimumRepeat_cost]
  exact mul_le_mul_of_nonneg_left (physicalSuccessor_cost i x) (Nat.cast_nonneg _)

/-- Amplification also controls every returned-pair verifier charge, including erroneous nonminimum endpoints. -/
theorem finderSuccessor_pairReward {n : ℕ} (t : ℕ) (i : Fin n) (x : M2Word n) :
    SuccessorWindows.pairReward (i.val + 1) (finderSuccessor t i) x ≤
      (t + 1 : ℕ) * (20 * Real.sqrt (successorDistance x i : ℝ)) := by
  let f : Option (Fin n) → ℝ := fun o =>
    o.elim 0 (fun j => Real.sqrt (((j.val - (i.val + 1) + 2 : ℕ) : ℝ)))
  have hf := minimumRepeat_reward (physicalSuccessor i) (t + 1) x f
    (fun o => by cases o <;> simp [f, Real.sqrt_nonneg]) rfl
  have he (P : Preparation (Fin n) LazyLetter (Option (Fin n))) :
      prepExpectation P x f = SuccessorWindows.pairReward (i.val + 1) P x := by
    simp [prepExpectation, f, Fintype.sum_option, SuccessorWindows.pairReward]
  rw [he, he] at hf
  exact hf.trans (mul_le_mul_of_nonneg_left (physicalSuccessor_pairReward i x) (Nat.cast_nonneg _))

/-- A depth-amplified successor of any authenticated eligible pivot satisfies the
host-volume bound, even after arbitrary erroneous earlier branches. -/
theorem finderSuccessor_window_budget {n : ℕ} (t : ℕ) (x : M2Word n)
    (J : Window) (S : Finset ℕ) (hhi : J.hi ≤ n) (hJ : J.lo ≤ J.hi) (i : Fin J.length)
    (hi : J.lo + i.val ∈ S) (ha : x (windowEmb J hhi i) ≠ none) :
    (finderSuccessor t i).cost (physicalWindowWord (extendWord x) J) +
      SuccessorWindows.pairReward (i.val + 1) (finderSuccessor t i)
        (physicalWindowWord (extendWord x) J) ≤
    (t + 1 : ℕ) * (56623136 * Real.sqrt
      ((min J.length (localVolume x (hostWindow n) S) : ℕ) : ℝ)) := by
  have hc := finderSuccessor_cost t i (physicalWindowWord (extendWord x) J)
  have hr := finderSuccessor_pairReward t i (physicalWindowWord (extendWord x) J)
  have hd := eligibleFinder_pivot_distance x J S hhi hJ i hi ha
  have hs := Real.sqrt_le_sqrt (show (successorDistance (physicalWindowWord (extendWord x) J) i : ℝ) ≤
      (min J.length (localVolume x (hostWindow n) S) : ℝ) by exact_mod_cast hd)
  simp only [Nat.cast_min] at *
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (t + 1))]

end MonoidProduct.M2
