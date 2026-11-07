import MonoidProduct.Dyck.FixedHeight.GeneralEventSearchBlock
import MonoidProduct.Dyck.FixedHeight.GeneralFinalValidityHull

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Populating amplified native physical block products from exact lower duals -/
namespace MonoidProduct.FixedHeight
open QuantumQueryComplexity MonoidProduct.Infix.CappedQueryStopped
open GeneralTerminal

/-- Exact lower-product duals give actual amplified physical preparations, with
coefficient linear in the inherited lower-product coefficient. -/
theorem exists_generalEventBlock {q n : ℕ} (D : LowerProductDual q)
    (J : M2.Window) (hhi : J.hi ≤ n) (depth : ℕ) :
    ∃ P : Preparation (Fin n) M2.LazyLetter (DyckNF q),
      (∀ x, P.cost x ≤ (8*8192*(1+D.coefficient))*(depth+1)*Real.sqrt (J.length:ℝ)) ∧
      ∀ x, 1-(1/8:ℝ)^(depth+1) ≤ P.prob x (physicalProduct q (M2.extendWord x) J) := by
  classical
  by_cases hlen : J.length = 0
  · refine ⟨Preparation.pure 1, ?_, ?_⟩
    · intro x; change (0:ℝ) ≤ _; simp [hlen]
    · intro x
      have hJ : J.hi ≤ J.lo := by dsimp [M2.Window.length] at hlen; omega
      rw [physicalProduct_empty _ _ _ hJ, Preparation.pure_prob, if_pos rfl]
      have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (depth+1)
      linarith
  · have hs : 1 ≤ Real.sqrt (J.length:ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hlen)
    have hd := D.dual J hhi
    obtain ⟨K, hK, V, hV⟩ := hd.hasDualOn
    letI := hK
    obtain ⟨r, hr, hcap⟩ := exists_algorithm_of_dualPairOn_uniform V hV hd.nonneg
    obtain ⟨W, hW, hdW, A, hA⟩ := amplify_plurality hr (8*(depth+1)-1)
    letI := hW
    letI := hdW
    have hcount : 8*(depth+1)-1+1 = 8*(depth+1) := by omega
    have hhalf : (8*(depth+1)-1+2)/2 = 4*(depth+1) := by omega
    rw [hcount, hhalf] at hA
    refine ⟨Preparation.ofQAlg A (8*(depth+1)*r), ?_, ?_⟩
    · intro x
      change ((8*(depth+1)*r:ℕ):ℝ) ≤ _
      have hr' : (r:ℝ) ≤ 8192*(1+D.coefficient)*Real.sqrt (J.length:ℝ) := by
        unfold uniformExtractionConstant at hcap
        nlinarith [D.nonneg]
      have hm := mul_le_mul_of_nonneg_left hr' (show (0:ℝ) ≤ 8*(depth+1) by positivity)
      push_cast
      nlinarith
    · intro x
      rw [Preparation.ofQAlg_prob]
      have herr : (1+(1/16:ℝ))^(8*(depth+1))/2^(4*(depth+1)) ≤ (1/8:ℝ)^(depth+1) := by
        rw [pow_mul, pow_mul, ← div_pow]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) _
      exact (sub_le_sub_left herr 1).trans (hA x)

/-- A supplied exact lower product dual populates every native physical block
in the finder interface. No further oracle or correctness hypothesis is added. -/
noncomputable def NativeBlockFamily.ofDual {q : ℕ} (D : LowerProductDual q) : NativeBlockFamily q where
  coefficient := 8*8192*(1+D.coefficient)
  nonneg := by positivity [D.nonneg]
  block := fun J hhi depth => (exists_generalEventBlock D J hhi depth).choose
  cost := fun J hhi depth x => (exists_generalEventBlock D J hhi depth).choose_spec.1 x
  correct := fun J hhi depth x => (exists_generalEventBlock D J hhi depth).choose_spec.2 x

end MonoidProduct.FixedHeight
