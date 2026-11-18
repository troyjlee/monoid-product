/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.CrossingReconstruction
import MonoidProduct.Jones.QuotientExactValidity
import MonoidProduct.Tropical.Block.RootWords
import QuantumQueryComplexity.Quantum.UniformExtraction
import QuantumQueryComplexity.Quantum.Amplify

/-!
# Dual families and verified preparation families

The rank ladder of `jt:jones` passes between total dual solutions (the form in which `jt:transfer`
produces its predicates, and the form of the square-root families `RootFamilyOn`) and verified
preparation families (the form used by the quotient finders).

* `PredFamily.ofHasDual`: total duals of cost `A √n` for a Boolean property of words give a
  verified predicate family: adversary tightness (`exists_algorithm_of_dualPairOn_uniform`, error
  `1/16`) and majority amplification over `4 (depth + 1)` runs (error `(1/16)^(depth+1)`).  Its
  coefficient is `4 U (1 + A)` with `U = uniformExtractionConstant`.
* `rootFamilyOn_of_outputFamily`: a verified family for the products of the words over a fixed
  alphabet gives a square-root dual family on that alphabet, with coefficient `80 C`
  (`hasDual_of_accuratePreparation` at depth one, success `63/64`).
-/

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.QuotientSearch

open QuantumQueryComplexity MonoidProduct.Infix.CappedQueryStopped

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The majority of `4 (depth + 1)` runs at error `1/16` has error `(1/16)^(depth+1)`. -/
private theorem amplification_error (depth : ℕ) :
    (2 : ℝ) ^ (4 * (depth + 1)) * (1 / 16 : ℝ) ^ ((4 * (depth + 1) + 1) / 2) =
      (1 / 16 : ℝ) ^ (depth + 1) := by
  have h : (4 * (depth + 1) + 1) / 2 = 2 * (depth + 1) := by omega
  rw [h, pow_mul, pow_mul, ← mul_pow]
  norm_num

/-- An accurate preparation of the predicate at every length and depth, with the root cost:
the deterministic answer on the empty word, and otherwise adversary tightness followed by the
majority of `4 (depth + 1)` runs. -/
private theorem exists_predTrial {pred : (n : ℕ) → (Fin n → S) → Bool} {A : ℝ}
    (hA : 0 ≤ A) (h : ∀ n : ℕ, HasDual (pred n) (A * Real.sqrt n)) (n depth : ℕ) :
    ∃ P : Preparation (Fin n) S Bool,
      (∀ x, P.cost x ≤ 4 * uniformExtractionConstant * (1 + A) * (depth + 1) *
        Real.sqrt (n : ℝ)) ∧
      ∀ x, 1 - (1 / 8 : ℝ) ^ (depth + 1) ≤ P.prob x (pred n x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Preparation.pure (pred 0 Fin.elim0), fun _ => ?_, fun x => ?_⟩
    · change (0 : ℝ) ≤ _
      simp
    · rw [Preparation.pure_prob, Subsingleton.elim x Fin.elim0]
      simp only [↓reduceIte, sub_le_self_iff]
      positivity
  · classical
    obtain ⟨K, hK, D, hD⟩ := (h n).hasDualOn
    let := hK
    obtain ⟨q, hq, hcost⟩ := exists_algorithm_of_dualPairOn_uniform D hD
      (mul_nonneg hA (Real.sqrt_nonneg _))
    obtain ⟨W, hW, hdW, B, hB⟩ := amplify (by norm_num : (0 : ℝ) ≤ 1 / 16)
      (by norm_num : (1 / 16 : ℝ) ≤ 1) hq (4 * (depth + 1))
    let := hW
    let := hdW
    rw [amplification_error] at hB
    refine ⟨Preparation.ofQAlg B (4 * (depth + 1) * q), fun _ => ?_, fun x => ?_⟩
    · change ((4 * (depth + 1) * q : ℕ) : ℝ) ≤ _
      have hs : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
      have hU : (0 : ℝ) ≤ uniformExtractionConstant := by
        norm_num [uniformExtractionConstant]
      push_cast
      calc 4 * ((depth : ℝ) + 1) * q
          ≤ 4 * ((depth : ℝ) + 1) * (uniformExtractionConstant * (1 + A * Real.sqrt n)) := by
            gcongr
        _ ≤ 4 * ((depth : ℝ) + 1) * (uniformExtractionConstant * ((1 + A) * Real.sqrt n)) := by
            gcongr
            nlinarith
        _ = _ := by ring
    · rw [Preparation.ofQAlg_prob]
      have h8 : (1 / 16 : ℝ) ^ (depth + 1) ≤ (1 / 8 : ℝ) ^ (depth + 1) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      exact le_trans (by linarith) (hB x)

/-- **Root-cost duals give a verified predicate family.** -/
noncomputable def PredFamily.ofHasDual {pred : (n : ℕ) → (Fin n → S) → Bool} {A : ℝ}
    (hA : 0 ≤ A) (h : ∀ n : ℕ, HasDual (pred n) (A * Real.sqrt n)) : PredFamily pred where
  coefficient := 4 * uniformExtractionConstant * (1 + A)
  nonneg := by
    have hU : (0 : ℝ) ≤ uniformExtractionConstant := by norm_num [uniformExtractionConstant]
    positivity
  trial n depth := (exists_predTrial hA h n depth).choose
  cost n depth := (exists_predTrial hA h n depth).choose_spec.1
  correct n depth := (exists_predTrial hA h n depth).choose_spec.2

/-- The coefficient of `PredFamily.ofHasDual`. -/
theorem PredFamily.ofHasDual_coefficient {pred : (n : ℕ) → (Fin n → S) → Bool} {A : ℝ}
    (hA : 0 ≤ A) (h : ∀ n : ℕ, HasDual (pred n) (A * Real.sqrt n)) :
    (PredFamily.ofHasDual hA h).coefficient = 4 * uniformExtractionConstant * (1 + A) :=
  rfl

/-- **A verified product family is a square-root dual family** on its alphabet. -/
theorem rootFamilyOn_of_outputFamily {M : Type} [Monoid M] [Fintype M] [DecidableEq M]
    (ι : S → M) (F : OutputFamily M fun _ x => wordProd ι x) :
    BlockTriangular.RootFamilyOn ι (80 * F.coefficient) := by
  intro m
  have hc : 80 * F.coefficient * Real.sqrt m =
      40 * (F.coefficient * (((1 : ℕ) : ℝ) + 1) * Real.sqrt m) := by
    push_cast
    ring
  rw [hc]
  exact hasDual_of_accuratePreparation (F.trial m 1) _
    (fun x => le_trans (by norm_num) (F.correct m 1 x)) (fun x => F.cost m 1 x)

end MonoidProduct.Jones.QuotientSearch
