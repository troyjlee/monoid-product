import MonoidProduct.Tropical.PaidCentralDiscovery
import MonoidProduct.Tropical.PaidPrimaryAverage
import MonoidProduct.Tropical.NeighborORRecursion

set_option linter.style.header false

/-! # Width-independent accounting for actual seeded neighbor charges
The profiles use the original retained host, primary index and gated auxiliary
programs, with the smaller-width coefficient left explicit. This arithmetic
layer does not itself construct rich preparation or recursive correctness.
-/
namespace MonoidProduct.DyadicNode.ParametricRecursionBudget
open Tropical PaidAuxiliaryCalls PaidAuxiliaryHistory PaidCentralDiscovery
open scoped BigOperators
variable {L N lo m : ℕ} {X : Type} {S : X → DyadicNode L → Prop}
  {h : ∀ x, 0 < hullCount (S x)}

/-- The complete three-block primary allowance, using actual retained host
indices and only within-host neighbors. The coefficient includes payload calls. -/
noncomputable def primaryCost (C : ℝ) (G : RetainedHost S h lo m)
    (hm : 16 < m) (hN : m ≤ N) (r : PublicCellSeeds.Seed N) (x : X) : ℝ :=
  14672 * C * PaidPrimaryAverage.withinHostLoad (physicalFamily (S x) (h x))
    (G.host x).left (G.host x).right (index G hm hN r x)

/-- Actual primary seed geometry gives the three-neighbor expected allowance.
No expected-charge premise is used. -/
theorem expected_primary (C : ℝ) (hC : 0 ≤ C) (G : RetainedHost S h lo m)
    (hm : 16 < m) (hN : m ≤ N) (x : X) :
    (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r * primaryCost C G hm hN r x) ≤
      24 * 14672 * C * (G.host x).pot / (m : ℝ) := by
  have hm' : 16 < (G.cuts x).cut (G.host x).right - (G.cuts x).cut (G.host x).left := by
    rw [G.length_eq x]; exact hm
  have hN' : (G.cuts x).cut (G.host x).right - (G.cuts x).cut (G.host x).left ≤ N := by
    rw [G.length_eq x]; exact hN
  have he := Tropical.PaidPrimaryAverage.public_withinHostLoad (G.cuts x)
    (G.host x).ordered (G.host x).bounded hm' hN'
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 14672) hC)
  have hc (r : PublicCellSeeds.Seed N) : PaidCentralDiscovery.cell G hm hN r x =
      PublicCellSeeds.central r _ hm' hN' := central_cast (G.length_eq x).symm hm hm' hN hN' r
  simpa only [primaryCost, index, hc, G.length_eq x, mul_assoc,
    NeighborAuxiliaryLedger.Host.pot] using he

/-- The two actual gated auxiliary calls use fresh public seeds after the
retained primary descriptor; absent or suppressed children contribute zero. -/
noncomputable def auxiliaryCost (C : ℝ) (G : RetainedHost S h lo m)
    (hm : 16 < m) (hN : m ≤ N) (r t : PublicCellSeeds.Seed N) (x : X) : ℝ :=
  let i := index G hm hN r
  let d := PaidPrimaryHistory.descriptor (S x) (h x) (i x)
  profile (PaidSmallAuxiliary.left G hN i (index_mem G hm hN r)
    (pivot (lo := lo) hm hN r) d) C t ⟨x, rfl⟩ +
  profile (PaidSmallAuxiliary.right G hN i (index_mem G hm hN r)
    (pivot (lo := lo) hm hN r) d) C t ⟨x, rfl⟩

/-- Conditional on every primary seed and descriptor, the actual gated
auxiliary profiles have their proved moment bound with any nonnegative C. -/
theorem expected_auxiliary (C : ℝ) (hC : 0 ≤ C) (G : RetainedHost S h lo m)
    (hm : 16 < m) (hN : m ≤ N) (r : PublicCellSeeds.Seed N) (x : X) :
    (∑ t : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ t * auxiliaryCost C G hm hN r t x) ≤
      4 * 14336 * C * (G.host x).pot / (m : ℝ) :=
  PaidSmallAuxiliary.expected_profile_le G hN (index G hm hN r) (index_mem G hm hN r)
    (pivot hm hN r) _ C hC ⟨x, rfl⟩

/-- Averaging both literal public seed tables gives the full preparation
allowance at a universal coefficient times C, with no hidden-block-count term. -/
theorem expected_preparation (C : ℝ) (hC : 0 ≤ C) (G : RetainedHost S h lo m)
    (hm : 16 < m) (hN : m ≤ N) (x : X) :
    (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
      ∑ t : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ t *
        (primaryCost C G hm hN r x + auxiliaryCost C G hm hN r t x)) ≤
      409472 * C * (G.host x).pot / (m : ℝ) := by
  have he := expected_primary C hC G hm hN x
  calc
    _ = (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r * primaryCost C G hm hN r x) +
        ∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
          ∑ t : PublicCellSeeds.Seed N,
            PublicCellSeeds.weight _ t * auxiliaryCost C G hm hN r t x := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        PublicCellSeeds.weight_sum, one_mul]
      simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ 24 * 14672 * C * (G.host x).pot / (m : ℝ) +
        ∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
          (4 * 14336 * C * (G.host x).pot / (m : ℝ)) := by
      exact add_le_add he (Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (expected_auxiliary C hC G hm hN r x)
          (PublicCellSeeds.weight_nonneg _ r))
    _ = _ := by rw [← Finset.sum_mul, PublicCellSeeds.weight_sum]; ring

/-- Reciprocal-budget coefficient paying ten times the proved preparation allowance. -/
def coefficient (C : ℝ) : ℝ := 4094720 * C

/-- Nonnegative smaller costs give a nonnegative recursive budget coefficient. -/
theorem coefficient_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ coefficient C :=
  mul_nonneg (by norm_num) hC

/-- The two-seed allowance is at most one tenth of this potential payment.
Attaching the allowance to actual rich preparation is a separate theorem. -/
theorem preparation_paid (C : ℝ) (hC : 0 ≤ C) (G : RetainedHost S h lo m)
    (hm : 16 < m) (hN : m ≤ N) (x : X) :
    (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
      ∑ t : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ t *
        (primaryCost C G hm hN r x + auxiliaryCost C G hm hN r t x)) ≤
      coefficient C * (G.host x).pot / (m : ℝ) / 10 :=
  (expected_preparation C hC G hm hN x).trans_eq (by unfold coefficient; ring)

/-- The universal reciprocal budget dominates the selected short-host
allowance when the actual physical potential has its geometric upper bound. -/
theorem short_cost_le_budget {C M P : ℝ} (hC : 0 ≤ C) (hM : 0 < M)
    (hP : P ≤ M * Real.sqrt M) :
    469504 * C * Real.sqrt M ≤ ReciprocalWeightBudget.budget (coefficient C) M P := by
  have hp : P / M ≤ Real.sqrt M := (div_le_iff₀ hM).mpr (by nlinarith)
  have ht := mul_le_mul_of_nonneg_left hp (coefficient_nonneg hC)
  have hs := mul_nonneg hC (Real.sqrt_nonneg M)
  unfold coefficient at ht
  unfold ReciprocalWeightBudget.budget coefficient
  nlinarith

/-- Nonnegative potential gives a universal root-length envelope independent
of matrix width and the hidden number of blocks. -/
theorem budget_le_root {C M P : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hP : 0 ≤ P) :
    ReciprocalWeightBudget.budget (coefficient C) M P ≤ 40947200000 * C * Real.sqrt M := by
  have hp := mul_nonneg (coefficient_nonneg hC) (div_nonneg hP hM)
  unfold coefficient at hp
  unfold ReciprocalWeightBudget.budget coefficient
  nlinarith

end MonoidProduct.DyadicNode.ParametricRecursionBudget
