import MonoidProduct.Tropical.WidthThreeFull
import MonoidProduct.Stock.ChanNativeCalls

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

/-! # Finite exact scalar alphabets for tropical optimization

A finite family of actual tropical-valued subproblems has a common finite
output alphabet, without rounding or numerical search. The bottom incumbent is
included even when the physical input type is empty. Native extraction retains
the original full-record oracle and the exact numerical value on success.
-/
namespace MonoidProduct.Tropical.WidthFourScalar
open QuantumQueryComplexity MonoidProduct.Stock.Chan

variable {I S P : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype P]

/-- The finite union of all actual scalar outputs, together with bottom.
Its size depends on the public alphabet, but no query bound depends on its size. -/
noncomputable def scalarAlphabet (f : P → (I → S) → Trop) : Finset Trop :=
  insert ⊥ (Finset.univ.image fun z : P × (I → S) => f z.1 z.2)

/-- Exact tropical values with a finite output certificate. Numerical order is
inherited from `Trop`; this is not an index order or a rounded value. -/
abbrev ScalarValue (f : P → (I → S) → Trop) := {v // v ∈ scalarAlphabet f}

/-- Bottom is always available as a no-path incumbent. -/
theorem bot_mem_scalarAlphabet (f : P → (I → S) → Trop) : ⊥ ∈ scalarAlphabet f := by
  classical
  simp [scalarAlphabet]

/-- Every actual member of the finite problem family has an exact encoding. -/
theorem mem_scalarAlphabet (f : P → (I → S) → Trop) (p : P) (x : I → S) :
    f p x ∈ scalarAlphabet f := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (p, x)))

/-- A known bottom value makes native extraction valid even for empty input
alphabets or empty parameter families. -/
instance scalarValue_nonempty (f : P → (I → S) → Trop) : Nonempty (ScalarValue f) :=
  ⟨⟨⊥, bot_mem_scalarAlphabet f⟩⟩

/-- Encode an actual value in the common finite scalar alphabet. -/
noncomputable def encodedScalar (f : P → (I → S) → Trop) (p : P)
    (x : I → S) : ScalarValue f := ⟨f p x, mem_scalarAlphabet f p x⟩

/-- Encoding is injective on actual numerical values, so it introduces no
output mask and no dual-cost overhead. -/
theorem encodedScalar_hasDual (f : P → (I → S) → Trop) (p : P) {C : ℝ}
    (h : HasDual (f p) C) : HasDual (encodedScalar f p) C := by
  classical
  exact h.ofKer fun _ _ => ⟨Subtype.ext, fun h => congrArg Subtype.val h⟩

/-- An actual scalar dual gives an amplified native call in the common finite
alphabet. Success means equality with the original tropical value, including
bottom. The physical cap is linear in amplification depth and dual cost. -/
theorem exists_scalar_call (f : P → (I → S) → Trop) (p : P) {C : ℝ}
    (h : HasDual (f p) C) (hC : 0 ≤ C) (k : ℕ) :
    ∃ T : Call I S (ScalarValue f),
      (T.cap : ℝ) ≤ (8 * (k + 1) : ℕ) * uniformExtractionConstant * (1 + C) ∧
      ∀ x, (IdealCall.deterministic T (encodedScalar f p)).error x ≤
        (1 / 8 : ℝ) ^ (k + 1) := by
  classical
  exact Call.exists_amplified_of_hasDual (encodedScalar_hasDual f p h) hC k

end MonoidProduct.Tropical.WidthFourScalar
