import MonoidProduct.Aperiodic.Sharp.SeparateChunks

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Separation by known ideal factors

A bound `E` for the remaining product on each transcript gives a linear
overhead in `E` times the sum of the quotient and projection coefficients.
Splitting into `⌈64 E²⌉` pieces makes the recursive term contract. The proof
uses strong induction on the word length, so no prior square-root bound or
finiteness of a supremum is required.
-/

namespace MonoidProduct.Sharp
open BlockTriangular QuantumQueryComplexity

namespace Separate

private theorem sizes {m n : ℕ} {E : ℝ} (he : 1 ≤ E)
    (hm : 64 * E ^ 2 ≤ m) (hn : m ≤ n) :
    ∃ b : ℕ, b < n ∧ n ≤ m * b ∧ 4 * E * Real.sqrt b ≤ Real.sqrt n := by
  have hp : 4 ≤ m := by
    have : (4 : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  let b := n / m + 1
  have h1 : n ≤ m * b := by
    have := Nat.mod_lt n (show 0 < m by omega)
    have := Nat.mod_add_div n m
    rw [show b = n / m + 1 from rfl, Nat.mul_succ]
    omega
  have h2 : m * b ≤ 2 * n := by
    rw [show b = n / m + 1 from rfl, Nat.mul_succ, Nat.mul_comm m]
    have := Nat.div_mul_le_self n m
    omega
  refine ⟨b, ?_, h1, ?_⟩
  · have := Nat.mul_le_mul_right b hp
    omega
  · apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have h2' : (m : ℝ) * b ≤ 2 * (n : ℝ) := by exact_mod_cast h2
    nlinarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) b)]

private theorem pay_split {m b n : ℕ} {E W : ℝ}
    (he : 1 ≤ E) (hw : 0 ≤ W) (hm : (m : ℝ) ≤ 65 * E ^ 2)
    (hs : 4 * E * Real.sqrt b ≤ Real.sqrt n) :
    2 * (m * (8 * W * Real.sqrt b) + E * (1000 * E * W * Real.sqrt b)) ≤
      1000 * E * W * Real.sqrt n := by
  calc
    _ ≤ 2 * ((65 * E ^ 2) * (8 * W * Real.sqrt b) + E * (1000 * E * W * Real.sqrt b)) := by
      gcongr
    _ = 760 * E * W * (4 * E * Real.sqrt b) := by ring
    _ ≤ _ := by
      have hE : 0 ≤ E := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (760 : ℝ) ≤ 1000) hE) hw)
        hs (by positivity) (by positivity)

private theorem pay_read {m n : ℕ} {E W : ℝ}
    (he : 1 ≤ E) (hw : 1 ≤ W) (hm : (m : ℝ) ≤ 65 * E ^ 2) (hn : n < m) :
    2 * (n : ℝ) ≤ 1000 * E * W * Real.sqrt n := by
  have he0 : 0 ≤ E := by linarith
  have hs : Real.sqrt n ≤ 9 * E := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    have hn' : (n : ℝ) < m := by exact_mod_cast hn
    nlinarith
  calc
    2 * (n : ℝ) = 2 * Real.sqrt n * Real.sqrt n := by
      rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      nlinarith

end Separate

/-- **Separation by ideal factors.** Given the quotient and projection families and
the cost bound on compatible piece products, compute the entire product with
coefficient `1000 E (A + D)`. The quotient hypothesis is vacuous for the whole ideal. -/
theorem separate {M T : Type} [Monoid M] [Monoid T] [Fintype M] [DecidableEq M]
    [DecidableEq T] {I : Finset M} {φ : M →* T} {A D E : ℝ}
    (hne : I.Nonempty) (hideal : ∀ p {a : M}, a ∈ I → ∀ q, p * a * q ∈ I)
    (hA : 1 ≤ A) (hD : 1 ≤ D) (hE : 1 ≤ E)
    (hT : DiagonalRootFamily T A)
    (hQ : ∀ J : ReesIdeal M, J.carrier = I → DiagonalRootFamily (ReesQuot J) D)
    (hcost : SeparatedCost I φ E) :
    DiagonalRootFamily M (1000 * E * (A + D)) := by
  intro S _ _ l n
  set m := ⌈64 * E ^ 2⌉₊
  have hm : 64 * E ^ 2 ≤ m := Nat.le_ceil _
  have hu : (m : ℝ) ≤ 65 * E ^ 2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 64 * E ^ 2 by positivity)
    change (m : ℝ) < _ at h
    nlinarith
  have hw : 1 ≤ A + D := by linarith
  have hw0 : 0 ≤ A + D := by linarith
  have he0 : 0 ≤ E := by linarith
  change HasDual (wordProd (n := n) l) _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n m with hn | hn
    · have hf := hasDual_two_mul_card (wordProd (n := n) l)
      rw [Fintype.card_fin] at hf
      exact hf.mono (Separate.pay_read hE hw hu hn)
    · obtain ⟨b, hb, hc, hs⟩ := Separate.sizes hE hm hn
      exact (Separate.split_cost hne hideal hD hT hQ hcost l hc
        (C := 1000 * E * (A + D)) (by positivity)
        (fun k hk => ih k (lt_of_le_of_lt hk hb))).mono (Separate.pay_split hE hw0 hu hs)

end MonoidProduct.Sharp
