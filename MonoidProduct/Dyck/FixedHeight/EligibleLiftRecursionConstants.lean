import MonoidProduct.Dyck.FixedHeight.EligibleLiftRecursion

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Explicit coefficients for any eligible-lift decay exponent -/
namespace MonoidProduct.FixedHeight

/-- Any positive exponent below one and any nonnegative local cost admit public
induction coefficients. No input-independent success lower bound enters them. -/
noncomputable def EligibleLiftParameters.ofBudget (b M : ℕ) (N P ε C : ℝ)
    (hM : 4 ≤ M) (hN : 0 ≤ N) (hP : 0 ≤ P) (hε : 0 < ε) (hε1 : ε < 1)
    (hC : 0 ≤ C) : EligibleLiftParameters := by
  let d := countEnvelopeGain ε M
  have hd : 0 < d := countEnvelopeGain_pos hε M (by omega)
  let B := C / d + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let K := (1 + d) * B
  have hK : 0 ≤ K := mul_nonneg (by linarith) hB
  let A := K / (1 - ε) + K
  have he : 0 < 1 - ε := by linarith
  have hAterm : K ≤ A := by
    have hh := div_nonneg hK he.le
    dsimp only [A]
    linarith
  have hAmult : K ≤ A * (1 - ε) := by
    have hdiv : K / (1 - ε) * (1 - ε) = K := div_mul_cancel₀ K he.ne'
    have hp := mul_nonneg hK he.le
    dsimp only [A]
    nlinarith
  have hpay : C ≤ B * d := by
    have hdiv : C / d * d = C := div_mul_cancel₀ C hd.ne'
    dsimp only [B]
    nlinarith
  exact {
    b := b, M := M, N := N, P := P, ε := ε, A := A, B := B, C := C
    cutoff := hM
    negative_nonneg := hN
    positive_nonneg := hP
    exponent_pos := hε
    exponent_lt_one := hε1
    subtrahend_nonneg := hB
    preparation_nonneg := hC
    terminal_budget := hAterm
    positive_budget := hAmult
    progress_budget := hpay
  }

/-- The coefficient factory keeps the requested exponent unchanged. -/
@[simp] theorem EligibleLiftParameters.ofBudget_exponent (b M : ℕ) (N P ε C : ℝ)
    (hM : 4 ≤ M) (hN : 0 ≤ N) (hP : 0 ≤ P) (hε : 0 < ε) (hε1 : ε < 1) (hC : 0 ≤ C) :
    (EligibleLiftParameters.ofBudget b M N P ε C hM hN hP hε hε1 hC).ε = ε := rfl

/-- The coefficient factory keeps both public scale prefactors and the local cost. -/
@[simp] theorem EligibleLiftParameters.ofBudget_scales (b M : ℕ) (N P ε C : ℝ)
    (hM : 4 ≤ M) (hN : 0 ≤ N) (hP : 0 ≤ P) (hε : 0 < ε) (hε1 : ε < 1) (hC : 0 ≤ C) :
    let Q := EligibleLiftParameters.ofBudget b M N P ε C hM hN hP hε hε1 hC
    Q.b = b ∧ Q.M = M ∧ Q.N = N ∧ Q.P = P ∧ Q.C = C := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end MonoidProduct.FixedHeight
