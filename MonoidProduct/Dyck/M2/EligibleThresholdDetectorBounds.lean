import MonoidProduct.Dyck.M2.EligibleThresholdDetectorSchedule
import MonoidProduct.Dyck.M2.EligiblePromiseDetectorCaps

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Input-sensitive expected cost and error tails of the actual threshold procedure -/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- Every finite schedule with arithmetic-geometric individual caps has a
uniform deterministic cap, including off-promise executions. -/
theorem eligibleThresholdCircuit_geometric_cap {n : ℕ} (D : ℕ → EligibleBooleanCircuit n)
    (N : ℕ) (A q : ℝ) (hA : 0 ≤ A) (hq : 0 ≤ q) (hq1 : q < 1)
    (hcap : ∀ h, h < N → (D h).queries ≤ A * ((h : ℝ) + 1) * q ^ h) :
    ((eligibleThresholdCircuit D N).q : ℝ) ≤ A / (1 - q) ^ 2 := by
  rw [eligibleThresholdCircuit_cap, Nat.cast_sum]
  calc
    _ ≤ ∑ h ∈ Finset.range N, A * ((h : ℝ) + 1) * q ^ h :=
      Finset.sum_le_sum fun h hh => hcap h (Finset.mem_range.mp hh)
    _ = A * ∑ h ∈ Finset.range N, ((h : ℝ) + 1) * q ^ h := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      ring
    _ ≤ _ := by
      have ht := mul_le_mul_of_nonneg_left
        (threshold_arithmetic_geometric_sum_le q hq hq1 N) hA
      simpa only [div_eq_mul_inv, one_mul] using ht

/-- A useful threshold controls the full expected cost. False negatives are
charged to the entire remaining finite cap, without assuming independence
between a reach event and a useful test. -/
theorem eligibleThresholdPreparation_geometric_cost {n : ℕ}
    (D : ℕ → EligibleBooleanCircuit n) (N j : ℕ) (hj : j < N)
    (A q δ : ℝ) (hA : 0 ≤ A) (hq : 0 ≤ q) (hq1 : q < 1) (hδ : 0 ≤ δ)
    (hcap : ∀ h, h < N → (D h).queries ≤ A * ((h : ℝ) + 1) * q ^ h)
    (x : M2Word n) (hfalse : (D j).preparation.prob x false ≤ δ) :
    (eligibleThresholdPreparation D N).cost x ≤
      A * (((j : ℝ) + 1) * q ^ j + δ) / (1 - q) ^ 2 := by
  have hs : (∑ h ∈ Finset.range j, ((D h).queries : ℝ)) ≤ A / (1 - q) ^ 2 := by
    have ht := eligibleThresholdCircuit_geometric_cap D j A q hA hq hq1
      (fun h hh => hcap h (hh.trans hj))
    simpa only [eligibleThresholdCircuit_cap, Nat.cast_sum] using ht
  have hl : (∑ h ∈ Finset.Ico j N, ((D h).queries : ℝ)) ≤
      A * (((j : ℝ) + 1) * q ^ j) / (1 - q) ^ 2 := by
    calc
      _ ≤ ∑ h ∈ Finset.Ico j N, A * ((h : ℝ) + 1) * q ^ h :=
        Finset.sum_le_sum fun h hh => hcap h (Finset.mem_Ico.mp hh).2
      _ = A * ∑ h ∈ Finset.range (N - j), ((j + h : ℕ) + 1 : ℝ) * q ^ (j + h) := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        ring
      _ ≤ _ := by
        have ht := mul_le_mul_of_nonneg_left
          (threshold_arithmetic_geometric_tail_le q hq hq1 j (N - j)) hA
        convert ht using 1 <;> ring
  have ht := eligibleThresholdPreparation_cost_at D N j hj x
  have hm := mul_le_mul hfalse hs (by positivity) hδ
  calc
    _ ≤ (∑ h ∈ Finset.Ico j N, ((D h).queries : ℝ)) +
        (D j).preparation.prob x false * (∑ h ∈ Finset.range j, ((D h).queries : ℝ)) := ht
    _ ≤ A * (((j : ℝ) + 1) * q ^ j) / (1 - q) ^ 2 + δ * (A / (1 - q) ^ 2) :=
      add_le_add hl hm
    _ = _ := by ring

/-- The polynomial target at dyadic thresholds is dominated by a summable
geometric error budget; exponent at least one is sufficient. -/
theorem eligibleTargetError_dyadic_le (e a h : ℕ) (ha : 0 < a) :
    eligibleTargetError e a (2 ^ h) ≤ (1 / 2 : ℝ) ^ e * (1 / 2 : ℝ) ^ h := by
  have hbase : 1 ≤ ((2 ^ h : ℕ) : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (2 ^ h)]
  have hp : ((2 ^ h : ℕ) : ℝ) + 1 ≤ (((2 ^ h : ℕ) : ℝ) + 1) ^ a := by
    have := pow_le_pow_right₀ hbase (show 1 ≤ a by omega)
    simpa only [pow_one] using this
  have hden : (2 : ℝ) ^ h ≤ (((2 ^ h : ℕ) : ℝ) + 1) ^ a := by
    push_cast at hp ⊢
    linarith
  unfold eligibleTargetError
  calc
    _ ≤ (1 / 2 : ℝ) ^ e / (2 : ℝ) ^ h :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by simp [div_eq_mul_inv, inv_pow]

/-- The sum of all negative false-positive budgets is at most twice the
public base error, independently of schedule length. -/
theorem eligibleTargetError_sum (e a N : ℕ) (ha : 0 < a) :
    (∑ h ∈ Finset.range N, eligibleTargetError e a (2 ^ h)) ≤ 2 * (1 / 2 : ℝ) ^ e := by
  have hs := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hsum : (∑ h ∈ Finset.range N, (1 / 2 : ℝ) ^ h) ≤ 2 := by
    have ht := hs.summable.sum_le_tsum (Finset.range N) (fun h _ => by positivity)
    rw [hs.tsum_eq] at ht
    norm_num at ht
    exact ht
  calc
    _ ≤ ∑ h ∈ Finset.range N, (1 / 2 : ℝ) ^ e * (1 / 2 : ℝ) ^ h :=
      Finset.sum_le_sum fun h _ => eligibleTargetError_dyadic_le e a h ha
    _ = (1 / 2 : ℝ) ^ e * ∑ h ∈ Finset.range N, (1 / 2 : ℝ) ^ h := by rw [Finset.mul_sum]
    _ ≤ _ := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) e]

end MonoidProduct.M2
