import MonoidProduct.Dyck.FixedHeight.EventSemanticsQueries
import MonoidProduct.Infix.LowPreparation
import QuantumQueryComplexity.Quantum.Plurality

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Amplified physical M₂ block products for level-two event search

Each invocation is a native finite preparation on the original lazy input
coordinates. Amplification is linear in the requested depth, and empty blocks
are evaluated without queries. No M₃ oracle is used.
-/
namespace MonoidProduct.FixedHeight
open QuantumQueryComplexity MonoidProduct.Infix.CappedQueryStopped

/-- An absolute native-query coefficient for amplified nonempty M₂ blocks. -/
noncomputable def eventTwoBlockConstant : ℝ := 8 * 8192 * (1 + 144 * M2.lazySqrtConstant)

/-- The amplified block coefficient is positive. -/
theorem eventTwoBlockConstant_pos : 0 < eventTwoBlockConstant := by
  unfold eventTwoBlockConstant
  positivity [M2.lazySqrtConstant_pos]

/-- Depth-dependent physical block-product preparation, with exponentially small
error and a root-width cap that also holds on every erroneous history. -/
theorem exists_eventTwoBlock {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n) (depth : ℕ) :
    ∃ P : Preparation (Fin n) M2.LazyLetter (DyckNF 2),
      (∀ x, P.cost x ≤ eventTwoBlockConstant * (depth + 1) * Real.sqrt (J.length : ℝ)) ∧
      ∀ x, 1 - (1 / 8 : ℝ) ^ (depth + 1) ≤
        P.prob x (physicalProduct 2 (M2.extendWord x) J) := by
  classical
  by_cases hlen : J.length = 0
  · refine ⟨Preparation.pure 1, ?_, ?_⟩
    · intro x
      change 0 ≤ _
      simp [hlen]
    · intro x
      have hJ : J.hi ≤ J.lo := by
        dsimp [M2.Window.length] at hlen
        omega
      rw [physicalProduct_empty _ _ _ hJ, Preparation.pure_prob, if_pos rfl]
      have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (depth+1)
      linarith
  · have hs : 1 ≤ Real.sqrt (J.length : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hlen))
    have hd := physicalProduct_two_hasDual J hhi
    obtain ⟨K, hK, D, hD⟩ := hd.hasDualOn
    letI := hK
    obtain ⟨q, hq, hcap⟩ := exists_algorithm_of_dualPairOn_uniform D hD hd.nonneg
    obtain ⟨W, hW, hdW, A, hA⟩ := amplify_plurality hq (8 * (depth + 1) - 1)
    letI := hW
    letI := hdW
    have hr : 8 * (depth + 1) - 1 + 1 = 8 * (depth + 1) := by omega
    have hh : (8 * (depth + 1) - 1 + 2) / 2 = 4 * (depth + 1) := by omega
    rw [hr, hh] at hA
    refine ⟨Preparation.ofQAlg A (8 * (depth+1) * q), ?_, ?_⟩
    · intro x
      change ((8 * (depth+1) * q : ℕ) : ℝ) ≤ _
      have hq' : (q:ℝ) ≤ 8192 * (1 + 144 * M2.lazySqrtConstant) *
          Real.sqrt (J.length : ℝ) := by
        unfold uniformExtractionConstant at hcap
        nlinarith [M2.lazySqrtConstant_pos]
      have hm := mul_le_mul_of_nonneg_left hq' (show (0:ℝ) ≤ 8*(depth+1) by positivity)
      push_cast
      dsimp [eventTwoBlockConstant]
      nlinarith
    · intro x
      rw [Preparation.ofQAlg_prob]
      have herr : (1 + (1 / 16 : ℝ)) ^ (8 * (depth + 1)) / 2 ^ (4 * (depth + 1)) ≤
          (1 / 8 : ℝ) ^ (depth + 1) := by
        rw [pow_mul, pow_mul, ← div_pow]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) _
      exact (sub_le_sub_left herr 1).trans (hA x)

/-- A chosen actual amplified M₂ physical block-product preparation. -/
noncomputable def eventTwoBlock {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n) (depth : ℕ) :
    Preparation (Fin n) M2.LazyLetter (DyckNF 2) :=
  (exists_eventTwoBlock J hhi depth).choose

/-- All-input root-width cost, linear in amplification depth. -/
theorem eventTwoBlock_cost {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n) (depth : ℕ)
    (x : Word n) : (eventTwoBlock J hhi depth).cost x ≤
      eventTwoBlockConstant * (depth+1) * Real.sqrt (J.length : ℝ) :=
  (exists_eventTwoBlock J hhi depth).choose_spec.1 x

/-- Exact full-product output is obtained with depth-dependent geometric error. -/
theorem eventTwoBlock_correct {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n) (depth : ℕ)
    (x : Word n) : 1 - (1/8:ℝ)^(depth+1) ≤
      (eventTwoBlock J hhi depth).prob x (physicalProduct 2 (M2.extendWord x) J) :=
  (exists_eventTwoBlock J hhi depth).choose_spec.2 x

end MonoidProduct.FixedHeight
