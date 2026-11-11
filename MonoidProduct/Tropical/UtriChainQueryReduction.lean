import MonoidProduct.Tropical.UtriChain
import MonoidProduct.Tropical.LocalQueryFamily
import QuantumQueryComplexity.Quantum.TreeSearch

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Tropical.LocalQuery.UtriChainQuery
open QuantumQueryComplexity
open scoped BigOperators

/-- Combining all state chains costs their sum, followed by just one
output-mask factor of two to recover the actual full matrix. -/
theorem of_pure_bound {S : Type} [Fintype S] [DecidableEq S]
    {k : ℕ} {L : S → TMat k} (hL : ∀ a, IsUtri (L a))
    (n : ℕ) {P B : ℝ} (hP : 0 ≤ P) (hB : 1 ≤ B)
    (hpure : ∀ {d : ℕ} (l : S → TMat d), (∀ a, IsPure (l a)) →
      HasDual (linProd l n) (P * B ^ d * Real.sqrt n)) :
    HasDual (linProd L n) (2 * P * (2 * B) ^ k * Real.sqrt n) := by
  classical
  let f := fun x : Fin n → S => fun A : Finset (Fin k) =>
    linProd (UtriChain.letter L A) n x
  have hf : ∀ A : Finset (Fin k),
      HasDual (fun x => f x A) (P * B ^ k * Real.sqrt n) := by
    intro A
    apply (hpure (UtriChain.letter L A) (UtriChain.isPure L A)).mono
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB
      (by simpa using A.card_le_univ)) hP
  have hj := hasDual_family f (fun _ => P * B ^ k * Real.sqrt n) hf
  have hj' : HasDual f (P * (2 * B) ^ k * Real.sqrt n) := by
    convert hj using 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_pow]
    ring
  have hc : 0 ≤ P * (2 * B) ^ k * Real.sqrt n := by positivity
  have hh := hj'.postcomp_of_determined (g := linProd L n) hc
    (fun x y h => UtriChain.determines hL x y (fun A => congrFun h A))
  convert hh using 1; ring

end MonoidProduct.Tropical.LocalQuery.UtriChainQuery
