/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Infix.SuccessorWindows
import MonoidProduct.Infix.CappedQueryVerifiedSearch
import MonoidProduct.Infix.SeparatorValidity

/-!
# Query tools of the level-zero sampler

* An all-coordinates test on any injective list of `m` coordinates has an exact dual of cost
  `16 √m` (`hasDual_allOn`), from the one-change scan of the first violating coordinate.
* One physical query reads a letter (`readLetter`).
* The geometric successor search (`SuccessorWindows.successor`) returns NONE, when a marked
  successor exists, with probability so small that it pays the root length of the whole remaining
  window (`successor_none_tail`): each window containing the successor fails with probability at
  most `1/6561`, and the window roots grow by `√2`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.LevelOne

open Finset QuantumQueryComplexity MonoidProduct.Infix MonoidProduct.Infix.CappedQueryStopped
open scoped BigOperators

variable {N : ℕ}

section Tools

variable {S : Type} [Fintype S] [DecidableEq S]

/-- **An all-coordinates test** on an injective list of `m` coordinates has an exact dual of
cost `16 √m`. -/
theorem hasDual_allOn {m : ℕ} (e : Fin m → Fin N) (he : Function.Injective e)
    (p : Fin m → S → Bool) :
    HasDual (fun x : Fin N → S => decide (∀ j, p j (x (e j)) = true)) (16 * Real.sqrt m) := by
  have h := (HasDual.postcomp (by positivity : 0 ≤ 8 * Real.sqrt (m : ℝ))
    (SuccessorSearch.hasDual_firstMarked (fun j a => !(p j a))) Option.isNone).pullback he
  rw [show (2 : ℝ) * (8 * Real.sqrt (m : ℝ)) = 16 * Real.sqrt (m : ℝ) by ring] at h
  apply h.ofEq
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [pullbackFun, Option.isNone_iff_eq_none, SuccessorSearch.firstMarked_none]

/-- One physical query reads the letter at `i`. -/
noncomputable def readLetter [Inhabited S] (i : Fin N) : Preparation (Fin N) S S :=
  (Preparation.ofQAlg (readAllAlg (ι := Fin 1) (σ := S) (fun r => (r 0).getD default)) 1).pullback
    (fun _ => i)

/-- The read letter is the actual letter, with certainty. -/
theorem readLetter_prob [Inhabited S] (i : Fin N) (x : Fin N → S) (a : S) :
    (readLetter i).prob x a = if x i = a then 1 else 0 := by
  have hcorrect : (readLetter i).prob x (x i) = 1 := by
    rw [readLetter, Preparation.pullback_prob, Preparation.ofQAlg_prob]
    have h := readAllAlg_prob (ι := Fin 1) (σ := S)
      (fun r => (r 0).getD default) (fun _ => x i)
    simpa only [Fintype.card_fin, Option.getD_some, Function.comp_def] using h
  by_cases ha : x i = a
  · subst ha
    simpa using hcorrect
  · simp only [ha, ↓reduceIte]
    have hs := Finset.sum_erase_add (s := Finset.univ)
      (f := fun b => (readLetter i).prob x b) (Finset.mem_univ (x i))
    rw [hcorrect, (readLetter i).sum_prob x] at hs
    have hle := Finset.single_le_sum
      (fun b (_ : b ∈ Finset.univ.erase (x i)) => (readLetter i).prob_nonneg x b)
      (show a ∈ Finset.univ.erase (x i) by simp [Ne.symm ha])
    have hnon := (readLetter i).prob_nonneg x a
    linarith

/-- Reading a letter costs one query. -/
theorem readLetter_cost [Inhabited S] (i : Fin N) (x : Fin N → S) :
    (readLetter i).cost x = 1 := by
  simp [readLetter, Preparation.pullback, Preparation.ofQAlg]

/-- **The NONE tail of the geometric successor search**: when a marked successor `i` exists,
the probability of NONE times the root length of the whole remaining window is at most twice
the root distance to `i`. -/
theorem successor_none_tail {n : ℕ} (p : Fin n → S → Bool) (start : ℕ) (hs : start ≤ n)
    (x : Fin n → S) (i : Fin n) (hstart : start ≤ (i : ℕ)) (hi : p i (x i) = true)
    (hfirst : ∀ j : Fin n, start ≤ (j : ℕ) → j < i → p j (x j) = false) :
    (SuccessorWindows.successor p start hs).prob x none *
        Real.sqrt ((n - start + 1 : ℕ) : ℝ) ≤
      2 * Real.sqrt (((i : ℕ) - start + 1 : ℕ) : ℝ) := by
  set j₀ := Nat.clog 2 ((i : ℕ) - start + 1)
  have hj : j₀ + 1 ≤ SuccessorWindows.count n start := by
    have hdist : (i : ℕ) - start + 1 ≤ n - start := by have := i.isLt; omega
    have h := Nat.clog_mono_right 2 hdist
    unfold SuccessorWindows.count
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
  set q : ℝ := 1 / 6561 with hq
  have hsmall (t : ℕ) (ht : j₀ ≤ t) :
      (SuccessorWindows.window p start hs t).prob x none ≤ q :=
    SuccessorWindows.window_failure p start hs t x i hstart
      (SuccessorWindows.successor_in_window start hs i hstart t ht) hi hfirst
  have hstep (j d : ℕ) : (SuccessorWindows.run p start hs j (d + 1)).prob x none =
      (SuccessorWindows.window p start hs j).prob x none *
        (SuccessorWindows.run p start hs (j + 1) d).prob x none := by
    rw [SuccessorWindows.run, Preparation.orElse_prob]
    simp
  have htail :
      ∀ d j, j₀ ≤ j → (SuccessorWindows.run p start hs j d).prob x none ≤ q ^ d := by
    intro d
    induction d with
    | zero => intro j _; simp [SuccessorWindows.run, Preparation.never_prob]
    | succ d ih =>
      intro j hj
      rw [hstep, pow_succ']
      exact mul_le_mul (hsmall j hj) (ih (j + 1) (by omega))
        ((SuccessorWindows.run p start hs (j + 1) d).prob_nonneg x none) (by norm_num [hq])
  have hhead : ∀ u j d, (SuccessorWindows.run p start hs j (u + d)).prob x none ≤
      (SuccessorWindows.run p start hs (j + u) d).prob x none := by
    intro u
    induction u with
    | zero => intro j d; simp
    | succ u ih =>
      intro j d
      rw [show u + 1 + d = (u + d) + 1 by omega, hstep, show j + (u + 1) = j + 1 + u by omega]
      have h1 := (SuccessorWindows.window p start hs j).prob_le_one x none
      have h2 := (SuccessorWindows.run p start hs (j + 1) (u + d)).prob_nonneg x none
      have h3 := ih (j + 1) d
      nlinarith
  set P := (SuccessorWindows.successor p start hs).prob x none with hPdef
  have hP : P ≤ q ^ (d + 1) := by
    have h1 := hhead j₀ 0 (d + 1)
    have h2 := htail (d + 1) (0 + j₀) (by omega)
    rw [hPdef, SuccessorWindows.successor, hd, show j₀ + 1 + d = j₀ + (d + 1) by omega]
    exact h1.trans h2
  have hP0 : 0 ≤ P := (SuccessorWindows.successor p start hs).prob_nonneg x none
  have hN : n - start + 1 ≤ 2 ^ (d + 1) * (2 * ((i : ℕ) - start + 1)) := by
    have h1 : n - start ≤ 2 ^ Nat.clog 2 (n - start) := Nat.le_pow_clog (by norm_num) _
    have h2 : 1 ≤ 2 ^ Nat.clog 2 (n - start) := Nat.one_le_two_pow
    have h3 : 2 ^ j₀ ≤ 2 * ((i : ℕ) - start + 1) :=
      SuccessorWindows.pow_clog_le_twice (by omega)
    have h4 : 2 ^ (Nat.clog 2 (n - start) + 1) = 2 ^ (d + 1) * 2 ^ j₀ := by
      unfold SuccessorWindows.count at hd
      rw [hd, ← pow_add]
      ring_nf
    rw [pow_succ] at h4
    have h5 := Nat.mul_le_mul_left (2 ^ (d + 1)) h3
    omega
  set A : ℝ := ((n - start + 1 : ℕ) : ℝ) with hA
  set D : ℝ := (((i : ℕ) - start + 1 : ℕ) : ℝ) with hD
  have hAD : A ≤ 2 ^ (d + 1) * (2 * D) := by
    rw [hA, hD]
    exact_mod_cast hN
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hA0 : 0 ≤ A := Nat.cast_nonneg _
  have hP2 : P ^ 2 ≤ (q ^ (d + 1)) ^ 2 := pow_le_pow_left₀ hP0 hP 2
  have hqpow : (q ^ 2 * 2) ^ (d + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num [hq])
  have hkey : P ^ 2 * A ≤ 2 * D := by
    calc P ^ 2 * A ≤ (q ^ (d + 1)) ^ 2 * (2 ^ (d + 1) * (2 * D)) :=
          mul_le_mul hP2 hAD hA0 (by positivity)
      _ = (q ^ 2 * 2) ^ (d + 1) * (2 * D) := by rw [mul_pow, pow_right_comm q 2 (d + 1)]; ring
      _ ≤ 1 * (2 * D) := mul_le_mul_of_nonneg_right hqpow (by positivity)
      _ = 2 * D := one_mul _
  have hsq : (P * Real.sqrt A) ^ 2 ≤ (2 * Real.sqrt D) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hD0]
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq

end Tools

end MonoidProduct.Jones.LevelOne
