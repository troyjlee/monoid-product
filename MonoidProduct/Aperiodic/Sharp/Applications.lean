import MonoidProduct.Aperiodic.Sharp.Recurrence
import MonoidProduct.Aperiodic.Semigroup
import QuantumQueryComplexity.Quantum.OneHotTransport
import QuantumQueryComplexity.Quantum.UniformHasDual
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Operational bounds with a real cube root

Rounding the cube root up to a power of two costs at most a factor of two
in the exponent of `solve`. Both oracle models then share one coefficient.
The extraction overhead is absorbed for positive length, while reading the
whole word supplies the exact cap, including length zero.
-/

namespace MonoidProduct.Sharp
open BlockTriangular QuantumQueryComplexity

variable {K N n : ℕ}

/-- Approximate a positive scale from above by a power of two, within a factor of two. -/
theorem round_up {x : ℝ} (hx : 1 ≤ x) :
    ∃ e : ℕ, x ≤ (2 : ℝ)^e ∧ (2 : ℝ)^e ≤ 2 * x := by
  have hex : ∃ e : ℕ, x ≤ (2 : ℝ)^e := by
    obtain ⟨e, he⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
    exact ⟨e, he.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  generalize he : Nat.find hex = e
  cases e with
  | zero => rw [pow_zero]; linarith
  | succ e =>
    have hlt : (2 : ℝ)^e < x := lt_of_not_ge (Nat.find_min hex (by omega : e < Nat.find hex))
    rw [pow_succ']
    gcongr

private theorem one_le_root (hN : 0 < N) : 1 ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
  Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)

/-- The diagonal square-root family for the exact real cube root of the carrier size. -/
theorem solve_real (H : IdealEstimate K)
    {M : Type} [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M] :
    DiagonalRootFamily M
      (2 ^ (200 * ((K : ℝ) + 80) * (Fintype.card M : ℝ) ^ (1 / 3 : ℝ))) := by
  obtain ⟨e, he, he'⟩ := round_up (one_le_root (Fintype.card_pos (α := M)))
  have hN : Fintype.card M ≤ (2^e)^3 := by
    have h := pow_le_pow_left₀ (by positivity) he 3
    rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.rpow_inv_natCast_pow (by positivity) (by norm_num)] at h
    exact_mod_cast h
  refine (solve H hN).mono ?_
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  calc
    _ ≤ 100 * ((K : ℝ) + 80) * (2 * (Fintype.card M : ℝ) ^ (1 / 3 : ℝ)) := by gcongr
    _ = _ := by ring

/-- A single absolute coefficient for both extraction procedures, given the ideal estimate. -/
noncomputable def exponentConst (K : ℕ) : ℝ := 200 * ((K : ℝ) + 80) + 15

/-- The operational upper bound for carrier size `N` and length `n`. -/
noncomputable def upper (K N n : ℕ) : ℝ :=
  min (n : ℝ) ((2 : ℝ) ^ (exponentConst K * (N : ℝ) ^ (1 / 3 : ℝ)) * Real.sqrt n)

private theorem absorb (hN : 0 < N) {q : ℕ} (hcap : q ≤ n)
    (hq : (q : ℝ) ≤ 2 * (uniformExtractionConstant *
      (1 + 2 ^ (200 * ((K : ℝ) + 80) * (N : ℝ) ^ (1 / 3 : ℝ)) * Real.sqrt n))) :
    (q : ℝ) ≤ upper K N n := by
  refine le_min (by exact_mod_cast hcap) ?_
  by_cases hn : n = 0
  · simp [hn, show q = 0 by omega]
  let r := (N : ℝ) ^ (1 / 3 : ℝ)
  let a := 200 * ((K : ℝ) + 80) * r
  have hr : 1 ≤ r := one_le_root hN
  have ha : 1 ≤ (2 : ℝ) ^ a * Real.sqrt n := by
    apply one_le_mul_of_one_le_of_one_le
    · exact Real.one_le_rpow (by norm_num) (by unfold a; positivity)
    · exact Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  refine hq.trans ?_
  calc
    _ ≤ 2 * (uniformExtractionConstant * (2 ^ a * Real.sqrt n + 2 ^ a * Real.sqrt n)) := by
      have : 0 ≤ uniformExtractionConstant := by norm_num [uniformExtractionConstant]
      gcongr
    _ = (2 : ℝ) ^ (15 + a) * Real.sqrt n := by
      rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (15 : ℝ) = 32768 by norm_num]
      norm_num [uniformExtractionConstant]
      ring
    _ ≤ (2 : ℝ) ^ (exponentConst K * r) * Real.sqrt n := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      unfold exponentConst a
      linarith

private theorem extract {σ O : Type} [Fintype σ] [DecidableEq σ] [DecidableEq O]
    [Nonempty O] {f : (Fin n → σ) → O} (hN : 0 < N)
    (h : HasDual f (2 ^ (200 * ((K : ℝ) + 80) * (N : ℝ) ^ (1 / 3 : ℝ)) * Real.sqrt n)) :
    (qQuery f (1 / 3) : ℝ) ≤ upper K N n ∧
    (oneHotQQuery f (1 / 3) : ℝ) ≤ upper K N n := by
  have he : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hn := qQueryOn_third_le_of_hasDualOn_uniform h.hasDualOn (by positivity)
  have ho := oneHotQQueryOn_le_two_mul_of_qQueryOn_le (id_det f) he hn
  constructor
  · refine absorb hN ?_ (hn.trans (le_mul_of_one_le_left ?_ (by norm_num)))
    · simpa only [Fintype.card_fin] using qQueryOn_le_card (id_det f) he
    · unfold uniformExtractionConstant
      positivity
  · refine absorb hN ?_ ho
    simpa only [Fintype.card_fin] using oneHotQQuery_le_card f he

section Monoid
variable {M : Type} [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M]

/-- The square-root dual bound holds for every finite alphabet and letter map. -/
theorem hasDual_wordProd (H : IdealEstimate K) {σ : Type} [Fintype σ] [DecidableEq σ]
    (letter : σ → M) (n : ℕ) :
    HasDual (fun w : Fin n → σ => wordProd letter w)
      (2 ^ (200 * ((K : ℝ) + 80) * (Fintype.card M : ℝ) ^ (1 / 3 : ℝ)) * Real.sqrt n) :=
  solve_real H σ letter n

/-- Product of a word over an aperiodic monoid in the native oracle model. -/
theorem qQuery_bound (H : IdealEstimate K) :
    (qQuery (fun w : Fin n → M => wordProd id w) (1 / 3) : ℝ) ≤ upper K (Fintype.card M) n :=
  (extract Fintype.card_pos (hasDual_wordProd H (id : M → M) n)).1

/-- Product of a word over an aperiodic monoid in the one-hot XOR oracle model. -/
theorem oneHotQQuery_bound (H : IdealEstimate K) :
    (oneHotQQuery (fun w : Fin n → M => wordProd id w) (1 / 3) : ℝ) ≤
      upper K (Fintype.card M) n :=
  (extract Fintype.card_pos (hasDual_wordProd H (id : M → M) n)).2

end Monoid

section Semigroup
variable {S : Type} [Semigroup S] [Fintype S] [DecidableEq S] [IsAperiodicSemigroup S]

/-- Adjoining a unit increases the carrier size by one and preserves all product level sets. -/
theorem hasDual_semigroupProd (H : IdealEstimate K) {σ : Type} [Fintype σ] [DecidableEq σ]
    (letter : σ → S) (n : ℕ) :
    HasDual (fun w : Fin (n + 1) → σ => semigroupProd n fun i => letter (w i))
      (2 ^ (200 * ((K : ℝ) + 80) * ((Fintype.card S + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) *
        Real.sqrt (n + 1 : ℕ)) := by
  have h := hasDual_wordProd H (fun c => (letter c : WithOne S)) (n + 1)
  rw [card_withOne] at h
  refine h.ofKer fun u v => ?_
  rw [wordProd, wordProd, ← coe_semigroupProd, ← coe_semigroupProd]
  exact WithOne.coe_inj

variable [Nonempty S]

/-- Nonempty words over an aperiodic semigroup in the native oracle model. -/
theorem semigroup_qQuery_bound (H : IdealEstimate K) :
    (qQuery (fun w : Fin (n + 1) → S => semigroupProd n w) (1 / 3) : ℝ) ≤
      upper K (Fintype.card S + 1) (n + 1) :=
  (extract (Nat.succ_pos _) (hasDual_semigroupProd H (id : S → S) n)).1

/-- Nonempty words over an aperiodic semigroup in the one-hot XOR oracle model. -/
theorem semigroup_oneHotQQuery_bound (H : IdealEstimate K) :
    (oneHotQQuery (fun w : Fin (n + 1) → S => semigroupProd n w) (1 / 3) : ℝ) ≤
      upper K (Fintype.card S + 1) (n + 1) :=
  (extract (Nat.succ_pos _) (hasDual_semigroupProd H (id : S → S) n)).2

end Semigroup

end MonoidProduct.Sharp
